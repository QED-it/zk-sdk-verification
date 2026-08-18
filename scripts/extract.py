#!/usr/bin/env python3
"""
scripts/extract.py: Run the source under verification through
Charon + Aeneas, and regenerate the translation-gap inventory.

    scripts/extract.py --scope NAME [OUT_ROOT] [options]

PIPELINE
--------
  verification/scopes/<NAME>.toml   the source of truth for WHAT is translated
          |
          v  (parsed once, into per-target argument files)
  Charon (rustc driver)  ->  OUT/<target>.llbc       low-level borrow calculus
          |
          v
  Aeneas -backend lean   ->  OUT/<target>/*.lean     pure functional model
          |                  OUT/<target>/*External_Template.lean
          |                                          <- the trusted surface
          v
  scripts/gap_report.py  ->  GAPS.md + summary.tsv

SCOPES
------
A scope is one named extraction. One run extracts one scope.

The scope IS the namespace: OUT above means OUT_ROOT/<NAME>/, and every artifact
of the run lands under it - llbcs, logs, per-target Lean, the handover TSVs, the
report. Target names, and therefore every artifact path, are only unique within
a scope.

Aeneas always writes to OUT/<target>/. A target with `dest` in the scope file
then gets its generated files copied into that in-repo directory, leaving any
hand-written files there untouched.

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

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from verification.tooling import extraction

# Where --scope looks. One file per extraction, each must be self-contained
SCOPE_DIR = "verification/scopes"


# --- environment ----------------------------------------------------------


def build_env() -> dict:
    """PATH for the pinned nightly and Lean, plus the opam switch Aeneas needs."""
    env = dict(os.environ)
    parts = [str(Path.home() / ".cargo/bin"), str(Path.home() / ".elan/bin")]
    if sys.platform == "darwin" and shutil.which("brew"):
        # Homebrew's bin is absent from a non-login shell's PATH.
        try:
            prefix = subprocess.run(
                ["brew", "--prefix"],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            ).stdout.strip()
            if prefix:
                parts.insert(0, str(Path(prefix) / "bin"))
        except (OSError, subprocess.SubprocessError):
            pass
    env["PATH"] = os.pathsep.join(parts + [env.get("PATH", "")])
    env.update(opam_env("ct-verification", env))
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
    """`--scope zksdk` -> verification/scopes/zksdk.toml.

    A file name or path is also accepted.
    """
    cands = (
        [Path(ref), root / ref]
        if ref.endswith(".toml")
        else [root / SCOPE_DIR / f"{ref}.toml"]
    )
    for c in cands:
        if c.is_file():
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


def parse_scope(scope: Path, out: Path, root: Path):
    """One scope file -> per-target argument files, targets.tsv, proves.tsv, scope.tsv."""
    data = tomllib.loads(scope.read_text())
    defaults = data.get("defaults", {})
    (out / "args").mkdir(parents=True, exist_ok=True)
    # Destinations claimed by the OTHER scope files, resolved once up front.
    claims = dest_claims(scope, root)
    targets, proves, seen, dests = [], [], set(), {}

    for t in data.get("target", []):
        name = t.get("name", "")
        if not name:
            sys.exit(
                f"{scope.name}: target in crate {t.get('crate', '?')!r} has no name"
            )
        # Aeneas camel-cases the llbc basename; this set survives that unchanged.
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", name):
            sys.exit(
                f"{scope.name} [{name}]: Unsupported name format. `name` becomes a Lean module "
                f"prefix in the generated imports - use [A-Z][A-Za-z0-9]*"
            )
        if name in seen:
            sys.exit(f"{scope.name}: duplicate target name {name!r}")
        seen.add(name)
        for k in ("repo", "crate"):
            if k not in t:
                sys.exit(f"{scope.name} [{name}]: missing key {k!r}")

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

        dest = check_dest(t.get("dest", ""), name, scope, root, claims, dests)
        if dest:
            dests[dest] = name

        targets.append(
            {
                "status": t.get("status", ""),
                "repo": t["repo"],
                "crate": t["crate"],
                "name": name,
                "dest": dest,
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
            }
        ],
    )
    return targets


def dest_claims(scope: Path, root: Path) -> dict:
    """dest -> "<file> [<target>]" for every scope file except this one.

    `dest` is the one output path a scope does not namespace: it is in-repo by
    design. Two scopes writing the same directory would make the committed model
    depend on which ran last, so the claim is checked across all scope files.

    Keyed on the canonical form, so that two spellings of one directory collide.
    """
    claims = {}
    for f in scope_files(root):
        if f.resolve() == scope:
            continue
        try:
            data = tomllib.loads(f.read_text())
        except tomllib.TOMLDecodeError as e:
            # An unparseable file must not block this run;
            print(f"warning: {rel(f, root)}: cannot check dest ({e})", file=sys.stderr)
            continue
        for t in data.get("target", []):
            d = t.get("dest", "")
            if d:
                who = t.get("name") or t.get("crate", "?").replace("/", "-")
                key = os.path.relpath((root / d).resolve(), root)
                claims.setdefault(key, f"{f.name} [{who}]")
    return claims


def check_dest(
    dest: str, name: str, scope: Path, root: Path, claims: dict, dests: dict
) -> str:
    """Validate a `dest`, and return it repo-relative and normalized.

    Three ways this fails:
      - outside the repo: a scope file should not be able to write anywhere
      - claimed by another scope file: last run wins, invisibly
      - claimed twice in this file: same, within one run
    """
    if not dest:
        return ""
    if Path(dest).name != name:
        sys.exit(
            f"{scope.name} [{name}]: dest {dest!r} basename must equal the "
            f"target name - Aeneas derives the Lean module prefix from the "
            f"llbc filename, so the generated imports would be wrong"
        )
    p = (root / dest).resolve()
    if root not in p.parents and p != root:
        sys.exit(f"{scope.name} [{name}]: dest {dest!r} is outside the repo")
    # One spelling per directory, from here on: './x', 'x/' and 'x' must collide.
    dest = os.path.relpath(p, root)
    if dest in claims:
        sys.exit(
            f"{scope.name} [{name}]: dest {dest!r} is also claimed by "
            f"{claims[dest]}"
        )
    if dest in dests:
        sys.exit(
            f"{scope.name} [{name}]: dest {dest!r} is already used by "
            f"target {dests[dest]!r} in this scope"
        )
    return dest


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


def extract_one(name, source_root, crate, out, charon, aeneas, env, post_patches):
    """Extract one target into OUT. Returns (run.tsv row, console note)."""
    llbc = out / f"{name}.llbc"
    dest = out / name
    # Clear both: a stale Lean dir from a previous run would look like success.
    llbc.unlink(missing_ok=True)
    shutil.rmtree(dest, ignore_errors=True)

    args = [a for a in (out / "args" / f"{name}.txt").read_text().split("\n") if a]

    # `-- --locked`: the crate graph must resolve exactly as the committed Cargo.lock.
    crc, csec = run_tool(
        [str(charon), "cargo", "--preset=aeneas"]
        + args
        + ["--dest-file", str(llbc), "--", "--locked"],
        out / f"charon-{name}.log",
        env,
        cwd=source_root / crate,
    )

    arc, asec = "-", 0
    if llbc.exists():
        dest.mkdir(parents=True, exist_ok=True)
        # -split-files also emits *External_Template.lean: the trusted surface.
        arc, asec = run_tool(
            [
                str(aeneas),
                "-backend",
                "lean",
                "-split-files",
                str(llbc),
                "-dest",
                str(dest),
            ],
            out / f"aeneas-{name}.log",
            env,
        )
        if arc == 0:
            extraction.apply_post_patches(dest, post_patches)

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
# is the camel-cased llbc basename.
GEN_IMPORT = re.compile(
    r"^import\s+(\S+)\.(Types|Funs|TypesExternal|FunsExternal)\s*$", re.MULTILINE
)


def sync_dest(staging: Path, dest: Path):
    """Copy the generated files into an in-repo dest, leaving hand-written ones alone.

    Raises ValueError on a mismatch: one target's sync fails, not the run.
    """
    copied = [n for n in gap_report.GENERATED if (staging / n).exists()]

    # Validate everything before copying anything.
    for n in copied:
        for prefix, stem in GEN_IMPORT.findall((staging / n).read_text()):
            if prefix != dest.name:
                raise ValueError(
                    f"{n}: imports {prefix}.{stem}, expected {dest.name}.{stem}. "
                    f"Aeneas took its module prefix from {staging.name}.llbc; the "
                    f"target name must equal the dest basename."
                )

    dest.mkdir(parents=True, exist_ok=True)
    for n in copied:
        shutil.copy2(staging / n, dest / n)
    return copied


# --- publication ----------------------------------------------------------


def publish(out: Path, root: Path, scope_name: str):
    """Copy this scope's inventory to docs/gaps/<scope>.md"""
    docs = root / "docs" / "gaps"
    docs.mkdir(parents=True, exist_ok=True)
    dst = docs / f"{scope_name}.md"
    shutil.copy2(out / "GAPS.md", dst)
    print(f"==> published {dst}")


def blockers(records: dict):
    """Targets whose verdict means no usable model."""
    return [n for n, r in records.items() if r["verdict"] in gap_report.HARD_BLOCKERS]


# --------------------------------------------------------------------------


def main() -> int:
    root = REPO_ROOT
    default_out = Path(os.environ.get("TMPDIR", "/tmp")) / "ct-extract"

    ap = argparse.ArgumentParser(
        description="Run Charon + Aeneas over the targets in one "
        f"{SCOPE_DIR}/ scope file."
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
        help="do not copy generated files into targets' `dest`",
    )
    ap.add_argument(
        "--check",
        action="store_true",
        help="regenerate and fail if a target's committed generated files differ; never sync",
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
        "--dry-run",
        action="store_true",
        help="validate the scope and write args, then stop " "(no toolchain needed)",
    )
    args = ap.parse_args()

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
    try:
        extraction_patches = extraction.load_patches(root)
    except (OSError, ValueError) as e:
        print(f"invalid extraction patch manifest: {e}", file=sys.stderr)
        return 2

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
        arrow = f" -> {t['dest']}" if t["dest"] else ""
        mark = "" if not only or t["name"] in only else "  (filtered out)"
        print(f"    [{t['status']:<12}] {t['name']} ({t['crate']}){arrow}{mark}")
    print()

    if args.dry_run:
        print(
            f"==> dry run: {rel(scope, root)} valid, {len(targets)} target(s), "
            f"args in {out / 'args'}"
        )
        return 0

    charon = root / "vendor/charon/bin/charon"
    aeneas = root / "vendor/aeneas/bin/aeneas"
    for p in (charon, aeneas):
        if not p.exists():
            print(f"missing {p}: run scripts/setup-toolchain.sh first", file=sys.stderr)
            return 1

    env = build_env()
    fetch = root / "scripts/fetch-repos.sh"
    if subprocess.run([str(fetch)], env=env, check=False).returncode:
        print(f"{rel(fetch, root)} failed: see its output above", file=sys.stderr)
        return 1

    revisions = extraction.pinned_revisions(root / "repos.lock")
    selected = [
        t
        for t in targets
        if t["status"] == "extracting" and (not only or t["name"] in only)
    ]
    source_roots, source_provenance = {}, {}
    try:
        for repo in sorted({t["repo"] for t in selected}):
            if repo not in revisions:
                raise RuntimeError(f"{repo}: no active pin in repos.lock")
            target_names = {t["name"] for t in selected if t["repo"] == repo}
            pre = [
                p
                for p in extraction_patches
                if p.repo == repo
                and p.stage == "pre-extraction"
                and p.scope == scope.stem
                and target_names.intersection(p.targets)
            ]
            derived, applied = extraction.prepare_derived_tree(
                root, out, repo, revisions[repo], pre
            )
            source_roots[repo] = derived
            source_provenance[repo] = {
                "revision": revisions[repo],
                "derived_tree": str(derived),
                "patches": applied,
            }
    except (OSError, RuntimeError) as e:
        print(f"could not prepare immutable extraction source: {e}", file=sys.stderr)
        return 1

    rows, records, ran, filtered, unsynced, drifted = [], {}, 0, 0, [], []
    target_provenance = {}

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
        post = [
            p
            for p in extraction_patches
            if p.applies_to(scope.stem, name, "post-extraction")
        ]
        try:
            row, note = extract_one(
                name, source_roots[repo], crate, out, charon, aeneas, env, post
            )
        except RuntimeError as e:
            print(f"    post-extraction patch failed: {e}", file=sys.stderr)
            row, note = run_row(name, 0, 0, 1, 0), "  [post-patch failure]"
        rows.append(row)
        ran += 1

        # Count this target now, so the run reports as it goes.
        rec = gap_report.scan_target(out, t, row)
        records[name] = rec
        print(f"    {gap_report.format_target(rec)}{note}")
        target_provenance[name] = {
            "args": [
                a
                for a in (out / "args" / f"{name}.txt").read_text().splitlines()
                if a
            ],
            "post_patches": [
                {"id": p.id, "sha256": extraction.sha256(p.path)} for p in post
            ],
            "generated": extraction.generated_hashes(out / name),
            "verdict": str(rec["verdict"]),
        }

        # Only sync a usable extraction: a failed one must not wipe the model.
        usable = rec["verdict"] not in gap_report.HARD_BLOCKERS
        if dest and usable and args.check:
            changed = extraction.compare_generated(
                out / name, root / dest, gap_report.GENERATED
            )
            if changed:
                drifted.append(name)
                print(f"    generated drift in {dest}: {', '.join(changed)}", file=sys.stderr)
            else:
                print(f"    committed generated files match {dest}")
        elif dest and usable and not args.no_sync:
            try:
                copied = sync_dest(out / name, root / dest)
                print(f"    synced to {dest}: {', '.join(copied)}")
            except ValueError as e:
                unsynced.append(name)
                print(f"    not synced to {dest}: {e}", file=sys.stderr)
        elif dest and not usable:
            print(f"    not synced to {dest}: {rec['verdict']}")

    gap_report.write_tsv(out, "run.tsv", rows)
    extraction.write_provenance(
        out / "run-manifest.json",
        {
            "schema_version": 1,
            "scope": scope.stem,
            "scope_sha256": extraction.sha256(scope),
            "sources": source_provenance,
            "tool_revisions": {
                name: revisions.get(name, "") for name in ("charon", "aeneas")
            },
            "targets": target_provenance,
        },
    )

    print()
    # Records already scanned above; skipped and not-run targets are filled in there.
    gap_report.main(out, records)
    print(f"==> models in {out}/<target>/")
    print(f"==> report  {out}/GAPS.md   (summary: {out}/summary.tsv)")

    # Only a complete run of this scope may overwrite its committed inventory.
    complete = filtered == 0 and ran > 0
    do_publish = complete if args.publish is None else args.publish
    if do_publish:
        publish(out, root, scope.stem)
    elif args.publish is None:
        why = f"partial run ({filtered} filtered out)" if filtered else "nothing ran"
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
    # A sync that failed left that dest holding an older model: not a success.
    if unsynced:
        print(f"!! sync failed: {', '.join(unsynced)}", file=sys.stderr)
        return 1
    if drifted:
        print(f"!! generated model drift: {', '.join(drifted)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
