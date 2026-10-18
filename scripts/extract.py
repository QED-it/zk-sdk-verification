#!/usr/bin/env python3
"""
scripts/extract.py: Run the source under verification through
Charon + Aeneas, and regenerate the translation-gap inventory.

    scripts/extract.py --scope NAME [OUT_ROOT] [options]

PIPELINE
--------
  repos.lock                        vendor/ must be at its pins (fetch-repos.sh --locked:
          |                         patches/pre/ re-applied, nothing re-fetched)
          v
  scopes/<Scope>.toml               the source of truth for WHAT is translated
          |
          v  (parsed once, into per-target argument files)
  Charon (rustc driver)  ->  OUT/<target>.llbc       low-level borrow calculus
          |
          v
  Aeneas -backend lean   ->  OUT/<target>/*.lean     pure functional model
          |                  OUT/<target>/*External_Template.lean
          |                                          <- the trusted surface
          v
  patches/post/<Scope>/<target>/*.patch              applied with `git apply` to
          |                                          OUT/<target>/, in sorted order;
          |                                          one that fails aborts the run
          v
  scripts/gap_report.py  ->  GAPS.md + summary.tsv

SCOPES
------
A scope is one named extraction. One run extracts one scope.

The scope IS the namespace: OUT above means OUT_ROOT/<NAME>/, and every artifact
of the run lands under it - llbcs, logs, per-target Lean, the handover TSVs, the
report. Target names, and therefore every artifact path, are only unique within
a scope.

Aeneas always writes to OUT/<target>/. Its generated files are then copied into
libs/<Scope>/Model/<Target>/, leaving hand-written files there untouched. That
in-repo path is derived from the scope and target names, not declared; `Model/`
keeps the generated tree apart from the scope's hand-written layers.

Aeneas takes its Lean module prefix from the llbc basename, so it emits
`import Pedersen.Types`; under scope namespacing the module is
`ZkSdk.Model.Pedersen.Types`. sync_dest rewrites those sibling imports on copy.

gap_report.py is imported so that verdicts and the blocker set
are defined once (avoiding code duplication and limiting possible inconsistencies).
The `gap_report.py` script stays runnable on its own against a finished OUT_DIR.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
import tomllib
from pathlib import Path

import gap_report

# Where --scope looks. One file per extraction, each must be self-contained
SCOPE_DIR = "scopes"

# Where generated Lean is copied: LIB_DIR/<Scope>/MODEL_DIR/<Target>/. Scope and target
# are Lean module components, so the module path is <Scope>.Model.<Target>.<Stem>.
LIB_DIR = "libs"
MODEL_DIR = "Model"

# Scope and target names both become Lean module components.
MODULE_NAME = re.compile(r"[A-Z][A-Za-z0-9]*")

# Pre-extraction patches: PRE_PATCH_DIR/<repo>/*.patch, applied to the checkout by
# fetch-repos.sh. Post-extraction: POST_PATCH_DIR/<Scope>/<Target>/*.patch, applied to the
# generated Lean before it is scanned and synced; mirrors the target's dest. Each
# names what it fixes on a `Gap:` line - for a post-patch, the function as Aeneas prints it.
PRE_PATCH_DIR = "patches/pre"
POST_PATCH_DIR = "patches/post"
GAP_LINE = re.compile(r"^Gap: (.+)$", re.MULTILINE)


# --- environment ----------------------------------------------------------


def build_env() -> dict:
    """PATH for the pinned nightly and Lean, plus the opam switch Aeneas needs."""
    env = dict(os.environ)
    # A fresh `-C metadata` per target: incremental data is never reused, only piled up.
    env["CARGO_INCREMENTAL"] = "0"
    # Shims first, as in setup-toolchain.sh: Charon shells out to a bare `cargo`, and a
    # Homebrew one is stable and ignores the RUSTUP_TOOLCHAIN Charon set.
    parts = [str(Path.home() / ".cargo/bin"), str(Path.home() / ".elan/bin")]
    if sys.platform == "darwin" and shutil.which("brew"):
        # Absent from a non-login shell's PATH; appended so it cannot shadow the shims.
        try:
            prefix = subprocess.run(
                ["brew", "--prefix"],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            ).stdout.strip()
            if prefix:
                parts.append(str(Path(prefix) / "bin"))
        except (OSError, subprocess.SubprocessError):
            pass
    env["PATH"] = os.pathsep.join(parts + [env.get("PATH", "")])
    env.update(opam_env("zk-sdk-verification", env))

    # Always enable OCaml exception backtraces.
    # Preserve any other OCAMLRUNPARAM settings, but force backtraces on.
    params = [
        p
        for p in env.get("OCAMLRUNPARAM", "").split(",")
        if p and p.split("=", 1)[0] != "b"
    ]
    params.append("b=1")
    env["OCAMLRUNPARAM"] = ",".join(params)

    return env


def opam_env(switch: str, env: dict) -> dict:
    """Parse `opam env` output rather than eval'ing it. An absent switch is not fatal."""
    try:
        r = subprocess.run(
            ["opam", "env", f"--switch={switch}", "--shell=sh", "--set-switch"],
            capture_output=True,
            text=True,
            timeout=30,
            env=env,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return {}
    if r.returncode != 0:
        return {}
    out = {}
    for line in r.stdout.splitlines():
        m = re.match(r"([A-Za-z_][A-Za-z0-9_]*)='(.*)'; export \1;\s*$", line)
        if m:
            out[m.group(1)] = m.group(2).replace("'\\''", "'")
    return out


# --- scope selection ------------------------------------------------------


def scope_files(root: Path):
    """Every scope file, sorted. The set --scope chooses from."""
    d = root / SCOPE_DIR
    return sorted(d.glob("*.toml")) if d.is_dir() else []


def scope_path(ref: str, root: Path) -> Path:
    """`--scope ZkSdk` -> scopes/ZkSdk.toml.

    A file name or path is also accepted.
    """
    cands = (
        [Path(ref), root / ref]
        if ref.endswith(".toml")
        else [root / SCOPE_DIR / f"{ref}.toml"]
    )
    for c in cands:
        if c.is_file():
            # The scope name is a Lean module component: libs/<Scope>/...
            if not MODULE_NAME.fullmatch(c.stem):
                sys.exit(
                    f"{c.name}: Unsupported scope name. It becomes a Lean module "
                    f"prefix under {LIB_DIR}/ - use [A-Z][A-Za-z0-9]*"
                )
            return c.resolve()
    sys.exit(f"no such scope {ref!r}. Available: {scope_names(root)}")


def scope_names(root: Path) -> str:
    """Comma-separated scope names, for error messages and --help."""
    return ", ".join(p.stem for p in scope_files(root)) or f"none in {SCOPE_DIR}/"


def rel(p: Path, root: Path) -> str:
    """Repo-relative path for printing; absolute if it lies outside the repo."""
    return str(p.relative_to(root)) if root in p.parents else str(p)


def list_scopes(root: Path) -> int:
    """Print the available scopes."""
    files = scope_files(root)
    if not files:
        print(f"no scope files in {root / SCOPE_DIR}", file=sys.stderr)
        return 1
    print(f"==> scopes in {SCOPE_DIR}/")
    for f in files:
        data = tomllib.loads(f.read_text())
        ts = data.get("target", [])
        run = len([t for t in ts if t.get("status") == "extracting"])
        print(
            f"    {f.stem:<20} [{run:>2} extracting/{len(ts):<2}] "
            f"{data.get('description', '')}"
        )
    return 0


# --- one scope file -------------------------------------------------------


def lock_names(root: Path) -> set:
    """Repo names pinned in repos.lock (`name url sha` lines, `#` comments)."""
    lines = (root / "repos.lock").read_text().splitlines()
    return {ln.split()[0] for ln in lines if ln.strip() and not ln.startswith("#")}


def parse_scope(scope: Path, out: Path, root: Path):
    """One scope file -> per-target argument files, targets.tsv, proves.tsv, scope.tsv."""
    data = tomllib.loads(scope.read_text())
    defaults = data.get("defaults", {})
    claims = data.get("claims_theorems", True)
    if not isinstance(claims, bool):
        sys.exit(f"{scope.name}: `claims_theorems` must be a boolean")
    (out / "args").mkdir(parents=True, exist_ok=True)
    targets, proves, seen = [], [], set()
    pinned = lock_names(root)

    for t in data.get("target", []):
        name = t.get("name", "")
        if not name:
            sys.exit(
                f"{scope.name}: target in crate {t.get('crate', '?')!r} has no name"
            )
        # Aeneas camel-cases the llbc basename; this set survives that unchanged.
        if not MODULE_NAME.fullmatch(name):
            sys.exit(
                f"{scope.name} [{name}]: Unsupported name format. `name` becomes a Lean module "
                f"component under {LIB_DIR}/{scope.stem}/ - use [A-Z][A-Za-z0-9]*"
            )
        if name in seen:
            sys.exit(f"{scope.name}: duplicate target name {name!r}")
        seen.add(name)
        for k in ("repo", "crate"):
            if k not in t:
                sys.exit(f"{scope.name} [{name}]: missing key {k!r}")
        # Extraction reads vendor/<repo>/, so an unpinned one is unpinned source.
        if t["repo"] not in pinned:
            sys.exit(f"{scope.name} [{name}]: repo {t['repo']!r} is not in repos.lock")

        args = []
        for p in t.get("start_from", []):
            # Charon comma-splits this flag's value itself.
            if "," in p:
                sys.exit(f"{scope.name} [{name}]: {p!r} must not contain ','")
            args += ["--start-from", p]
        for key in ("opaque", "exclude", "include"):
            for p in t.get(key, defaults.get(key, [])) + t.get(key + "_extra", []):
                args += ["--" + key, p]
        (out / "args" / f"{name}.txt").write_text("".join(a + "\n" for a in args))

        if "dest" in t:
            sys.exit(
                f"{scope.name} [{name}]: `dest` is no longer a scope field - the "
                f"destination is {LIB_DIR}/{scope.stem}/{MODEL_DIR}/{name}"
            )

        targets.append(
            {
                "status": t.get("status", ""),
                "repo": t["repo"],
                "crate": t["crate"],
                "name": name,
                # Derived, not declared: scope and target name are both module
                # components, so this path and the module path cannot disagree.
                "dest": f"{LIB_DIR}/{scope.stem}/{MODEL_DIR}/{name}",
            }
        )
        for pr in t.get("proves", []):
            proves.append(
                {
                    "name": name,
                    "theorem": pr.get("theorem", "?"),
                    "item": pr.get("item", ""),
                }
            )

    check_patch_dirs(root, scope.stem, seen)
    gap_report.write_tsv(out, "targets.tsv", targets)
    gap_report.write_tsv(out, "proves.tsv", proves)
    # Which scope produced this output dir.
    gap_report.write_tsv(
        out,
        "scope.tsv",
        [
            {
                "name": scope.stem,
                "path": rel(scope, root),
                "description": data.get("description", ""),
                # False: the scope pins no theorem, so an unset `proves` is not a gap.
                "claims_theorems": str(claims).lower(),
            }
        ],
    )
    return targets


# --- post-extraction patches ----------------------------------------------


def patch_gap(p: Path, root: Path) -> str:
    """What a patch fixes, from its `Gap:` line."""
    m = GAP_LINE.search(p.read_text())
    if not m:
        sys.exit(f"{rel(p, root)}: no `Gap:` line naming what it fixes")
    return m[1].strip()


def pre_patch_rows(root: Path, repos) -> list[dict]:
    """patches.tsv rows for the pre-patches fetch-repos.sh applied to `repos`."""
    return [
        {"side": "pre", "name": r, "patch": p.name, "gap": patch_gap(p, root)}
        for r in repos
        for p in sorted((root / PRE_PATCH_DIR / r).glob("*.patch"))
    ]


def check_patch_dirs(root: Path, scope: str, names: set):
    """A misfiled patch would never apply, and never complain. Runs under --dry-run."""
    base, repos = root / PRE_PATCH_DIR, lock_names(root)
    for p in base.rglob("*.patch"):
        if p.parent.parent != base or p.parent.name not in repos:
            sys.exit(f"{rel(p, root)}: expected {PRE_PATCH_DIR}/<repo in repos.lock>/*.patch")
        patch_gap(p, root)
    base = root / POST_PATCH_DIR
    scopes = {p.stem for p in scope_files(root)}
    for p in base.rglob("*.patch"):
        s, t = p.parent.parent, p.parent  # <Scope>/<Target>/*.patch
        if s.parent != base or s.name not in scopes:
            sys.exit(f"{rel(p, root)}: expected {POST_PATCH_DIR}/<scope>/<target>/*.patch")
        if s.name == scope and t.name not in names:
            sys.exit(f"{rel(p, root)}: no target {t.name!r} in {scope}")
        patch_gap(p, root)


def apply_post_patches(root: Path, scope: str, name: str, dest: Path) -> list[dict]:
    """Apply one target's patches, in sorted order, to the generated Lean in `dest`.
    Returns one patches.tsv row per patch applied.

    One that does not apply is our own breakage, not a translation gap: the run stops
    rather than scan or sync an unpatched model. No Lean: nothing to patch.
    """
    applied = []
    if not any(dest.glob("*.lean")):
        return applied
    # `git apply`, not patch(1): one behavior on every platform (GNU and macOS patch
    # disagree over hunk context), all-or-nothing, and no .orig/.rej. Inside a work tree
    # it drops paths outside the cwd - silently, exit 0 - and OUT_ROOT is often one
    # (`extractions/`), so --directory hands the prefix back.
    pfx = subprocess.run(
        ["git", "-C", str(dest), "rev-parse", "--show-prefix"],  # empty outside a work tree
        capture_output=True,
        text=True,
        check=False,
    ).stdout.strip()
    for p in sorted((root / POST_PATCH_DIR / scope / name).glob("*.patch")):
        r = subprocess.run(
            ["git", "apply", "-p1", *(["--directory", pfx] if pfx else []), str(p)],
            cwd=dest,
            capture_output=True,
            text=True,
            check=False,
        )
        if r.returncode:
            sys.exit(f"{rel(p, root)} does not apply in {dest}:\n{r.stdout}{r.stderr}")
        applied.append(
            {"side": "post", "name": name, "patch": p.name, "gap": patch_gap(p, root)}
        )
    return applied


# --- running the tools ----------------------------------------------------

# Charon needs more than the default 8MB stack. Set through a shell: CPython's
# setrlimit cannot raise RLIMIT_STACK on macOS, the `ulimit` builtin can.
STACK_KB = 65520  # macOS's hard cap; Linux's is unlimited


def run_tool(cmd, log: Path, env: dict, cwd: Path | None = None):
    """Run one tool; a negative code means killed by signal."""
    t0 = time.time()
    shell = ["/bin/sh", "-c", f'ulimit -s {STACK_KB} 2>/dev/null; exec "$@"', "sh"]
    try:
        with log.open("wb") as fh:
            # stdin from /dev/null: cargo otherwise eats the driver's input.
            p = subprocess.run(
                shell + cmd,
                cwd=cwd,
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=fh,
                stderr=subprocess.STDOUT,
                check=False,
            )
        rc = p.returncode
    except OSError as e:
        # Missing vendor dir or unexecutable binary: one target fails, not the run.
        log.write_text(f"extract.py: could not run {cmd[0]}: {e}\n")
        rc = 127
    return rc, int(time.time() - t0)


def extract_one(name, repo, crate, root, out, charon, aeneas, env):
    """Extract one target into OUT. Returns (run.tsv row, console note)."""
    llbc = out / f"{name}.llbc"
    dest = out / name
    # Clear both: a stale Lean dir from a previous run would look like success.
    llbc.unlink(missing_ok=True)
    shutil.rmtree(dest, ignore_errors=True)

    args = [a for a in (out / "args" / f"{name}.txt").read_text().split("\n") if a]

    # `-- --locked`: the crate graph must resolve exactly as the committed Cargo.lock.
    # `--sysroot=default`: skip Charon's full-MIR sysroot; std is opaque in every scope.
    crc, csec = run_tool(
        [str(charon), "cargo", "--preset=aeneas", "--sysroot=default"]
        + args
        + ["--dest-file", str(llbc), "--", "--locked"],
        out / f"charon-{name}.log",
        env,
        cwd=root / "vendor" / repo / crate,
    )

    arc, asec = "-", 0
    if llbc.exists():
        dest.mkdir(parents=True, exist_ok=True)
        # -split-files also emits *External_Template.lean: the trusted surface.
        aeneas_cmd = [
            str(aeneas),
            "-backend", "lean",
            "-split-files",
            "-no-progress-bar",
            "-print-error-emitters",
            "-print-error-diagnostics",
        ]

        # Debugging aids, documented in --help.
        if env.get("AENEAS_SEQUENTIAL") == "1":
            aeneas_cmd.append("-sequential")
        if env.get("AENEAS_LOG"):
            aeneas_cmd += ["-log", env["AENEAS_LOG"]]

        aeneas_cmd += [
            str(llbc),
            "-dest", str(dest),
        ]

        arc, asec = run_tool(
            aeneas_cmd,
            out / f"aeneas-{name}.log",
            env,
        )

    # The verdict comes from gap_report so it is computed in exactly one place.
    rcs = f"charon {gap_report.describe_rc(crc)}, aeneas {gap_report.describe_rc(arc)}"
    note = "" if crc == 0 and arc == 0 else f"  [{rcs}]"
    return run_row(name, crc, csec, arc, asec), note


def run_row(name, charon_rc, charon_secs=0, aeneas_rc="-", aeneas_secs=0):
    """One run.tsv row, built against the schema gap_report defines."""
    return {
        "name": name,
        "charon_rc": charon_rc,
        "charon_secs": charon_secs,
        "aeneas_rc": aeneas_rc,
        "aeneas_secs": aeneas_secs,
    }


# Generated files cross-import their siblings as <Prefix>.<Stem>, where <Prefix>
# is the camel-cased llbc basename - a single component. Under scope namespacing
# the real module is <Scope>.Model.<Target>.<Stem>, so the prefix is rewritten on copy.
GEN_IMPORT = re.compile(
    r"^import\s+\S+\.(Types|Funs|TypesExternal|FunsExternal)\s*$", re.MULTILINE
)


# Aeneas silences its own list of linters; `nameCheck` also fires on generated names, e.g.
# the `__N` defs of serde's anonymous consts.
LINTER_OFF = "set_option linter.style.longLine false\n"
EXTRA_LINTER_OFF = "set_option linter.style.nameCheck false\n"


def sync_dest(staging: Path, dest: Path, module: str):
    """Copy the generated files into libs/, leaving hand-written ones alone.

    NOTE: this edits generated code. Aeneas cannot know the module path its output
    will live at, so its sibling imports are rewritten to `module` here; `Types.lean` and
    `Funs.lean` also get `EXTRA_LINTER_OFF` after Aeneas's own linter options.
    """
    copied = [n for n in gap_report.GENERATED if (staging / n).exists()]
    dest.mkdir(parents=True, exist_ok=True)
    for n in copied:
        txt = GEN_IMPORT.sub(rf"import {module}.\1", (staging / n).read_text())
        if n in ("Types.lean", "Funs.lean"):
            if LINTER_OFF not in txt:
                # Fails loudly if Aeneas stops emitting the `longLine` option.
                sys.exit(f"{staging / n}: no `{LINTER_OFF.strip()}` to follow")
            txt = txt.replace(LINTER_OFF, LINTER_OFF + EXTRA_LINTER_OFF, 1)
        (dest / n).write_text(txt)
    return copied


def remove_generated(dest: Path):
    """Delete the generated files a previous sync left in dest; hand-written ones stay."""
    removed = [n for n in gap_report.GENERATED if (dest / n).exists()]
    for n in removed:
        os.remove(dest / n)
    return removed


def blockers(records: dict):
    """Targets whose verdict means no usable model."""
    return [n for n, r in records.items() if r["verdict"] in gap_report.HARD_BLOCKERS]


# --------------------------------------------------------------------------


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    default_out = Path(os.environ.get("TMPDIR", "/tmp")) / "zk-sdk-extract"

    ap = argparse.ArgumentParser(
        description="Run Charon + Aeneas over the targets in one "
        f"{SCOPE_DIR}/ scope file.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="debugging (environment variables):\n"
        "  AENEAS_SEQUENTIAL=1   run Aeneas with -sequential: an ordered log, but it\n"
        "                        stops at the first crash, hiding later errors\n"
        "  AENEAS_LOG=L1,L2      run Aeneas with -log L1,L2: trace loggers, no spaces\n"
        "                        (e.g. Translate,Interp)",
    )
    ap.add_argument(
        "out_dir",
        nargs="?",
        default=str(default_out),
        help="output ROOT; this run writes to OUT_DIR/<scope>/ "
        "(default: a temp dir; llbcs are large)",
    )
    ap.add_argument(
        "--scope",
        metavar="NAME",
        default=os.environ.get("EXTRACT_SCOPE", ""),
        help=f"which extraction to run: a file stem in {SCOPE_DIR}/, "
        f"or a path to a scope file. Required.",
    )
    ap.add_argument(
        "--list-scopes", action="store_true", help="print the available scopes and exit"
    )
    ap.add_argument(
        "--only",
        default=os.environ.get("EXTRACT_ONLY", ""),
        help="comma-separated target names within the scope; "
        "others recorded as 'not run'",
    )
    ap.add_argument(
        "--strict",
        action="store_true",
        default=os.environ.get("EXTRACT_STRICT") == "1",
        help=f"exit non-zero on any verdict in {sorted(gap_report.HARD_BLOCKERS)}",
    )
    ap.add_argument(
        "--no-sync",
        action="store_true",
        help=f"do not copy generated files into {LIB_DIR}/<scope>/{MODEL_DIR}/<target>/",
    )
    ap.add_argument(
        "--publish",
        dest="publish",
        action="store_true",
        default=None,
        help="copy GAPS.md to docs/gaps/ even after a partial run",
    )
    ap.add_argument(
        "--no-publish",
        dest="publish",
        action="store_false",
        help="never copy GAPS.md to docs/gaps/",
    )
    ap.add_argument(
        "--local",
        action="store_true",
        help="extract vendor/ as it is, local edits included: skip fetch-repos.sh (no pin "
        "check, no reset, patches/pre/ not re-applied), e.g. to try a pre-patch before "
        "writing it; not published",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="validate the scope and write args, then stop " "(no toolchain needed)",
    )
    args = ap.parse_args()
    if args.local and args.publish:
        ap.error("--local runs are not published: drop --publish")

    if args.list_scopes:
        return list_scopes(root)
    if not args.scope:
        print(f"--scope is required. Available: {scope_names(root)}", file=sys.stderr)
        return 2

    scope = scope_path(args.scope, root)

    # The scope is the namespace: everything this run writes lives under `out`,
    # except a target's in-repo `dest` and docs/gaps/<scope>.md.
    out = Path(args.out_dir).resolve() / scope.stem
    out.mkdir(parents=True, exist_ok=True)

    targets = parse_scope(scope, out, root)

    only = {n.strip() for n in args.only.split(",") if n.strip()}
    unknown = only - {t["name"] for t in targets}
    if unknown:
        print(
            f"--only: no such target(s) in {scope.stem}: " + ", ".join(sorted(unknown)),
            file=sys.stderr,
        )
        return 2

    print(f"==> scope {scope.stem} ({rel(scope, root)})")
    print(f"==> output {out}")
    for t in targets:
        arrow = f" -> {t['dest']}"
        mark = "" if not only or t["name"] in only else "  (filtered out)"
        print(f"    [{t['status']:<12}] {t['name']} ({t['crate']}){arrow}{mark}")
    print()

    if args.dry_run:
        print(
            f"==> dry run: {rel(scope, root)} valid, {len(targets)} target(s), "
            f"args in {out / 'args'}"
        )
        return 0

    # --locked: re-apply patches/pre/, but a checkout off its pin stops the run. A
    # re-fetch here would swap the source mid-run and wipe the binaries checked below.
    repos = sorted({t["repo"] for t in targets} | {"charon", "aeneas"})
    fetch = root / "scripts/fetch-repos.sh"
    if not args.local and subprocess.run([str(fetch), "--locked", *repos], check=False).returncode:
        return 1

    charon = root / "vendor/charon/bin/charon"
    aeneas = root / "vendor/aeneas/bin/aeneas"
    for p in (charon, aeneas):
        if not p.exists():
            print(f"missing {p}: run scripts/setup-toolchain.sh first", file=sys.stderr)
            return 1

    env = build_env()

    rows, records, ran, filtered = [], {}, 0, 0
    # fetch-repos.sh applied them; --local skipped it, so nothing says they are in vendor/.
    patched = [] if args.local else pre_patch_rows(root, repos)

    for t in targets:
        status, repo, crate = t["status"], t["repo"], t["crate"]
        name, dest = t["name"], t["dest"]
        # `blocked` and `out-of-scope` are states, not omissions; they stay in the report.
        if status != "extracting":
            rows.append(run_row(name, gap_report.Verdict.skipped(status)))
            print(f"==> skip ({status}): {name}")
            continue
        if only and name not in only:
            rows.append(run_row(name, gap_report.Verdict.NOT_RUN))
            print(f"==> not run (--only): {name}")
            filtered += 1
            continue

        print(f"==> extract: {name}")
        row, note = extract_one(name, repo, crate, root, out, charon, aeneas, env)
        rows.append(row)
        ran += 1
        applied = apply_post_patches(root, scope.stem, name, out / name)
        patched += applied
        if applied:
            note += "  post: " + ", ".join(r["patch"] for r in applied)

        # Count this target now, so the run reports as it goes.
        rec = gap_report.scan_target(out, t, row, applied)
        records[name] = rec
        print(f"    {gap_report.format_target(rec)}{note}")

        # Replace the target's model in libs/ with this run's; a failed extraction leaves none.
        usable = rec["verdict"] not in gap_report.HARD_BLOCKERS
        if not args.no_sync:
            removed = remove_generated(root / dest)
            if usable:
                # One derivation: the module path is the dest path below LIB_DIR.
                module = dest[len(LIB_DIR) + 1 :].replace("/", ".")
                copied = sync_dest(out / name, root / dest, module)
                print(f"    synced to {dest}: {', '.join(copied)}")
            elif removed:
                # The fills stay and import the model, so `lake build` fails with a bad import.
                print(f"    removed old model from {dest}: {', '.join(removed)}")
        if not usable:
            print(f"    not synced to {dest}: {rec['verdict']}")

    gap_report.write_tsv(out, "run.tsv", rows)
    gap_report.write_tsv(out, "patches.tsv", patched)

    print()
    # Records already scanned above; skipped and not-run targets are filled in there.
    gap_report.main(out, records)
    print(f"==> models in {out}/<target>/")
    print(f"==> report  {out}/GAPS.md   (summary: {out}/summary.tsv)")

    # Only a complete run of this scope, on the pinned source, may overwrite its committed
    # inventory: --local may have extracted vendor/ edits that no patch carries yet.
    complete = filtered == 0 and ran > 0 and not args.local
    do_publish = complete if args.publish is None else args.publish
    if do_publish:
        gap_report.publish(out, root, scope.stem)
    elif args.publish is None:
        why = f"partial run ({filtered} filtered out)" if filtered else "nothing ran"
        why = "--local run" if args.local else why
        print(f"==> not published: {why}. Use --publish to override.")

    if args.strict:
        bad = blockers(records)
        if bad:
            print(
                f"!! --strict: {len(bad)} target(s) in {scope.stem} produced "
                f"no usable model: " + ", ".join(bad),
                file=sys.stderr,
            )
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
