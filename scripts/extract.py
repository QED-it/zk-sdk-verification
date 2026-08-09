#!/usr/bin/env python3
"""
scripts/extract.py - M0 Step 2: run the source under verification through
Charon + Aeneas, and regenerate the translation-gap inventory.

    scripts/extract.py [OUT_DIR] [options]

Replaces scripts/extract-full.sh. Same pipeline, same outputs, same run.tsv
column layout - scripts/gap-report.py consumes this unchanged.

WHAT THIS IS FOR
----------------
M0 Step 2 asks for one artifact: an enumeration of every place the Rust falls
outside Aeneas's supported safe-Rust subset, each gap classified as
"axiomatized" or "hand-modeled", frozen with the Solana team before A1/B1 begin
(docs/m0.md, Step 2 + Step 7).

This script produces the raw material for that classification. It does not
classify - that is a human judgement. What it must do is make the raw material
honest:

  1. run every in-scope target,
  2. say, per target, whether it produced Lean at all,
  3. record what actually happened, including crashes,
  4. leave the report to scripts/gap-report.py.

PIPELINE SHAPE
--------------
  verification/scope.toml   the source of truth for WHAT is translated
          |
          v  (parsed once, into per-target argument files)
  Charon (rustc driver)  ->  <target>.llbc          low-level borrow calculus
          |
          v
  Aeneas -backend lean   ->  <target>/*.lean        pure functional model
          |                  <target>/*External_Template.lean
          |                                          <- the trusted surface
          v
  scripts/gap-report.py  ->  GAPS.md + summary.tsv

"""

import argparse
import csv
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
import tomllib
from pathlib import Path

# Verdicts that mean "no usable model came out of this target". Must stay in
# sync with the verdict logic in scripts/gap-report.py - that file is the
# definition, this is the consumer. (If you rename gap-report.py to
# gap_report.py it becomes importable and this can be `from gap_report import
# HARD_BLOCKERS` instead, which removes the duplication entirely.)
HARD_BLOCKERS = {"no-llbc", "no-lean", "stub"}

# Charon's traversal recurses deeply on token-2022's program crate; the default
# 8MB stack overflows. 64MB covers everything currently in scope. It is NOT
# enough for the three per-extension process_instruction dispatchers - upstream
# Charon bug, excluded in scope.toml and specified directly instead.
STACK_KB = 65520


# --------------------------------------------------------------------------
# Environment
# --------------------------------------------------------------------------

def build_env(root: Path) -> dict:
    """Assemble the environment the tools need.

    Charon is a rustc driver, so it needs the pinned nightly on PATH. Aeneas is
    an OCaml binary whose runtime deps come from the dedicated opam switch.
    Lean/lake is not used here but stays on PATH so a follow-up `lake build` in
    the same shell works.
    """
    env = dict(os.environ)
    parts = [str(Path.home() / ".cargo/bin"), str(Path.home() / ".elan/bin")]

    # macOS: Homebrew's bin is absent from a non-login shell's PATH, and the
    # extraction needs brew-provided tools. Guarded so Linux is unaffected.
    if sys.platform == "darwin" and shutil.which("brew"):
        try:
            prefix = subprocess.run(["brew", "--prefix"], capture_output=True,
                                    text=True, timeout=30).stdout.strip()
            if prefix:
                parts.insert(0, str(Path(prefix) / "bin"))
        except (OSError, subprocess.SubprocessError):
            pass

    env["PATH"] = os.pathsep.join(parts + [env.get("PATH", "")])
    env.update(opam_env("ct-verification"))
    return env


def opam_env(switch: str) -> dict:
    """Read the pinned opam switch's environment.

    The bash version did `eval "$(opam env ...)"`, which is exactly the kind of
    thing not to port literally. `--shell=sh` forces a predictable output format
    regardless of the user's shell, and the result is parsed rather than
    executed.

    Failure is not fatal: the switch is only needed for the local-dev path. In
    CI, Aeneas is built statically via nix and carries no opam dependency.
    """
    try:
        r = subprocess.run(
            ["opam", "env", f"--switch={switch}", "--shell=sh", "--set-switch"],
            capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return {}
    if r.returncode != 0:
        return {}

    out = {}
    for line in r.stdout.splitlines():
        m = re.match(r"([A-Za-z_][A-Za-z0-9_]*)='(.*)'; export \1;\s*$", line)
        if m:
            # opam escapes a literal quote as '\'' inside its single-quoted value.
            out[m.group(1)] = m.group(2).replace("'\\''", "'")
    return out


def raise_stack_limit() -> str:
    """Raise RLIMIT_STACK so Charon's deep recursion does not segfault.

    Set in this process; children inherit it. Reported rather than silently
    swallowed, because if it fails the symptom is a target dying by SIGSEGV with
    an empty log, which looks like a Charon bug rather than a sandbox limit.
    """
    want = STACK_KB * 1024
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if hard != resource.RLIM_INFINITY:
        want = min(want, hard)
    if soft == resource.RLIM_INFINITY or soft >= want:
        return f"stack limit already {soft // 1024}KB"
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (want, hard))
        return f"stack limit raised to {want // 1024}KB"
    except (ValueError, OSError) as e:
        return f"WARNING: could not raise stack limit ({e}); Charon may segfault"


# --------------------------------------------------------------------------
# scope.toml
# --------------------------------------------------------------------------

def parse_scope(scope: Path, out: Path):
    """scope.toml -> per-target argument files, targets.tsv, proves.tsv.

    Done once, in one place, with validation. scope.toml's override semantics
    (`opaque` replaces [defaults].opaque, `opaque_extra` always appends) are
    easy to get subtly wrong, and a mistake there surfaces as a mysterious
    200-error Aeneas log two hours later rather than as an error here.

    Arguments are written one per line rather than space-joined. That removes
    the "patterns must not contain spaces" rule the bash version imposed, makes
    the exact Charon invocation for any target inspectable afterwards
    (`cat OUT/args/<name>.txt`), and is what gap-report.py reads back to split
    the trusted surface into "boundary we chose" versus "toolchain limitation".
    """
    data = tomllib.loads(scope.read_text())
    defaults = data.get("defaults", {})
    (out / "args").mkdir(parents=True, exist_ok=True)

    targets, proves, seen = [], [], set()

    for t in data.get("target", []):
        # Every artifact path derives from `name`, so a duplicate silently
        # overwrites the first target's llbc, Lean and logs. Eleven targets
        # already share the crate `zk-sdk`, which is the default when `name` is
        # omitted, so this is easy to hit as scope.toml grows.
        name = t.get("name") or t["crate"].replace("/", "-")
        if name in seen:
            sys.exit(f"scope.toml: duplicate target name {name!r}")
        seen.add(name)

        args = []

        # --start-from: EXACTLY the roots of the translation. Everything
        # reachable from these is translated; everything else stays external.
        # This is what bounds each llbc.
        for p in t.get("start_from", []):
            if "," in p:
                sys.exit(f"scope.toml [{name}]: Charon comma-splits --start-from; "
                         f"{p!r} must not contain ','")
            args += ["--start-from", p]

        # opaque  - translate the signature, not the body; the item becomes an
        #           axiom in *External_Template.lean, i.e. trusted surface.
        # exclude - do not translate at all. Only safe when nothing transparent
        #           references the item.
        # include - force back to transparent under a wider opaque pattern.
        #           Required for ADTs the translated code CONSTRUCTS: opaque
        #           construction crashes Aeneas for the whole target
        #           (docs/issues/aeneas-opaque-adt-construction-crash.md).
        for key in ("opaque", "exclude", "include"):
            for p in t.get(key, defaults.get(key, [])) + t.get(key + "_extra", []):
                args += ["--" + key, p]

        (out / "args" / f"{name}.txt").write_text("".join(a + "\n" for a in args))
        targets.append((t.get("status", ""), t["repo"], t["crate"], name))

        # `proves` maps theorem ids (docs/full-proposal.md A1-B3) to source
        # items, so the report can answer "which theorems does this run
        # unblock" - the question the freeze gate asks. Targets carrying only a
        # `track` label show up as unmapped, deliberately visible: that mapping
        # has to be pinned before the freeze too.
        for pr in t.get("proves", []):
            proves.append((name, pr.get("theorem", "?"), pr.get("item", "")))

    write_tsv(out / "targets.tsv", targets)
    write_tsv(out / "proves.tsv", proves)
    return targets


def write_tsv(path: Path, rows):
    path.write_text("".join("\t".join(map(str, r)) + "\n" for r in rows))


# --------------------------------------------------------------------------
# Running the tools
# --------------------------------------------------------------------------

def run_tool(cmd, log: Path, env: dict, cwd: Path = None):
    """Run one tool, capture its output, return (returncode, seconds).

    stdin is /dev/null: cargo reads stdin under some conditions, and a
    subprocess that consumes the driver's input is a classic and very
    hard-to-diagnose failure.

    The return code is returned, not discarded. On POSIX a negative value means
    the process was killed by that signal - which is how a Charon stack overflow
    presents, and it is invisible if you only look for a non-zero exit.
    """
    t0 = time.time()
    try:
        with log.open("wb") as fh:
            p = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                               stdout=fh, stderr=subprocess.STDOUT)
        rc = p.returncode
    except OSError as e:
        # The tool could not be launched at all - missing vendor crate directory,
        # binary not executable, and so on. That is a failure of ONE target, not
        # of the run: the remaining fourteen still have useful information. Write
        # the reason into the log so the report attributes it correctly, and use
        # 127 (the shell's "command not found") as the recorded code.
        log.write_text(f"extract.py: could not run {cmd[0]}: {e}\n")
        rc = 127
    return rc, int(time.time() - t0)


def describe_rc(rc: int) -> str:
    if rc < 0:
        try:
            nm = signal.Signals(-rc).name
        except ValueError:
            nm = "unknown"
        extra = " - likely stack overflow" if -rc in (signal.SIGSEGV, signal.SIGBUS) else ""
        return f"killed by {nm}{extra}"
    return f"exit {rc}"


def extract_one(name, repo, crate, root, out, charon, aeneas, env):
    """Extract a single target. Returns the run.tsv row."""
    llbc = out / f"{name}.llbc"
    dest = out / name

    # Clear BOTH before the run. If only the llbc were cleared, a failed Charon
    # re-run would leave the previous run's Lean in place and the target would
    # look healthy on every downstream check.
    llbc.unlink(missing_ok=True)
    shutil.rmtree(dest, ignore_errors=True)

    args = ["--preset=aeneas"] + (out / "args" / f"{name}.txt").read_text().split("\n")
    args = [a for a in args if a]

    # Charon runs inside the crate so cargo resolves the same graph the build
    # would. `-- --locked` forwards to cargo: the graph must resolve exactly as
    # the committed Cargo.lock, or the extraction is not reproducible and the
    # pinned zk-sdk lineage guarantee is void.
    crc, csec = run_tool(
        [str(charon), "cargo"] + args + ["--dest-file", str(llbc), "--", "--locked"],
        out / f"charon-{name}.log", env, cwd=root / "vendor" / repo / crate)

    arc, asec = "-", 0
    if llbc.exists():
        dest.mkdir(parents=True, exist_ok=True)
        # -split-files makes Aeneas emit Types/Funs separately AND, crucially,
        # *External_Template.lean for every opaque or unresolvable item. Those
        # templates ARE the trusted surface: every `axiom` in them is something
        # the development assumes rather than proves, and each needs a Step 2
        # classification before the freeze.
        arc, asec = run_tool(
            [str(aeneas), "-backend", "lean", "-split-files", str(llbc),
             "-dest", str(dest)],
            out / f"aeneas-{name}.log", env)

    # Console verdict. Charon errors are non-fatal by design - it reports and
    # continues, still emitting an llbc - so a zero exit does not mean no
    # errors, and a non-zero exit does not mean no output. The filesystem is the
    # ground truth for what came out; the exit code says how it ended.
    n_lean = len(list(dest.glob("*.lean"))) if dest.is_dir() else 0
    if not llbc.exists():
        print(f"    FAIL charon ({describe_rc(crc)}): no llbc emitted")
    elif n_lean == 0:
        print(f"    FAIL aeneas ({describe_rc(arc)}): llbc present, no Lean emitted")
    else:
        note = "" if crc == 0 and arc == 0 else f"  [charon {describe_rc(crc)}, aeneas {describe_rc(arc)}]"
        print(f"    ok: {n_lean} Lean file(s){note}")

    return (name, crc, csec, arc, asec)


# --------------------------------------------------------------------------
# Publication
# --------------------------------------------------------------------------

def publish(out: Path, root: Path):
    """Copy the inventory to its canonical home in docs/.

    GAPS.md is committed so CI can diff it (docs/m0.md Step 6). The diagram is
    copied next to the OUT_DIR copy as well, so the relative image link resolves
    in both places.

    Gated by the caller: publishing a partial run would overwrite the committed
    full inventory with one where most targets read "not-run". Git would show
    the diff, but it is an easy accidental commit.
    """
    docs = root / "docs"
    docs.mkdir(exist_ok=True)
    shutil.copy2(out / "GAPS.md", docs / "GAPS.md")
    diagram = docs / "charon_aeneas_gap_resolution_chain.png"
    if diagram.exists():
        shutil.copy2(diagram, out / diagram.name)
    print(f"==> published {docs / 'GAPS.md'}")


def blockers(out: Path):
    """Targets whose verdict means no usable model. Read as data, not grepped."""
    path = out / "summary.tsv"
    if not path.exists():
        return []
    with path.open() as fh:
        rows = list(csv.DictReader(fh, delimiter="\t"))
    return [r["name"] for r in rows if r.get("verdict") in HARD_BLOCKERS]


# --------------------------------------------------------------------------

def main() -> int:
    root = Path(__file__).resolve().parent.parent
    default_out = Path(os.environ.get("TMPDIR", "/tmp")) / "ct-extract-full"

    ap = argparse.ArgumentParser(
        description="Run Charon + Aeneas over the targets in verification/scope.toml.",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out_dir", nargs="?", default=str(default_out),
                    help="output directory (default: a temp dir; llbcs are large "
                         "and regenerable, so they do not live in the repo)")
    ap.add_argument("--only", default=os.environ.get("EXTRACT_ONLY", ""),
                    help="comma-separated target names; others are recorded as "
                         "'not run' rather than silently missing")
    ap.add_argument("--strict", action="store_true",
                    default=os.environ.get("EXTRACT_STRICT") == "1",
                    help=f"exit non-zero if any target's verdict is in "
                         f"{sorted(HARD_BLOCKERS)} (for CI, once the expected set is green)")
    ap.add_argument("--publish", dest="publish", action="store_true", default=None,
                    help="force copying GAPS.md to docs/ even after a partial run")
    ap.add_argument("--no-publish", dest="publish", action="store_false",
                    help="never copy GAPS.md to docs/")
    ap.add_argument("--dry-run", action="store_true",
                    help="parse and validate scope.toml, write args/targets/proves, "
                         "then stop without running any tool")
    args = ap.parse_args()

    charon = root / "vendor/charon/bin/charon"
    aeneas = root / "vendor/aeneas/bin/aeneas"
    scope = root / "verification/scope.toml"
    report = root / "scripts/gap-report.py"

    # Fail early with an actionable message. A missing binary otherwise surfaces
    # fifteen targets later as fifteen identical empty logs.
    for p, msg in ((charon, "run scripts/setup-toolchain.sh first"),
                   (aeneas, "run scripts/setup-toolchain.sh first"),
                   (scope, f"missing {scope}"),
                   (report, f"missing {report}")):
        if not p.exists():
            print(msg, file=sys.stderr)
            return 1

    out = Path(args.out_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)

    targets = parse_scope(scope, out)
    print("==> targets in scope.toml:")
    for status, _, crate, name in targets:
        print(f"    [{status:<12}] {name} ({crate})")
    print()

    if args.dry_run:
        print(f"==> dry run: scope.toml valid, {len(targets)} target(s), "
              f"args written to {out / 'args'}")
        return 0

    env = build_env(root)
    print(f"==> {raise_stack_limit()}")

    # Materialises vendor/ at the commits pinned in repos.lock and applies the
    # committed patches under patches/. Idempotent; fast when already present.
    subprocess.run([str(root / "scripts/fetch-repos.sh")], check=True, env=env)

    only = {n for n in args.only.split(",") if n}
    rows, ran, skipped_by_filter = [], 0, 0

    for status, repo, crate, name in targets:
        # `blocked` and `out-of-scope` are first-class states, not omissions -
        # they appear in the report so the inventory is complete by construction.
        if status != "extracting":
            rows.append((name, f"skip:{status}", 0, "-", 0))
            print(f"==> skip ({status}): {name}")
            continue
        if only and name not in only:
            rows.append((name, "notrun", 0, "-", 0))
            print(f"==> not run (--only): {name}")
            skipped_by_filter += 1
            continue
        print(f"==> extract: {name}")
        rows.append(extract_one(name, repo, crate, root, out, charon, aeneas, env))
        ran += 1

    write_tsv(out / "run.tsv", rows)

    print()
    subprocess.run([sys.executable, str(report), str(out)], check=True)
    print(f"==> models in {out}/<target>/")
    print(f"==> report  {out}/GAPS.md   (summary: {out}/summary.tsv)")

    # A run is complete when no target was filtered out. Only a complete run may
    # overwrite the committed inventory; --publish forces it, --no-publish
    # forbids it.
    complete = skipped_by_filter == 0 and ran > 0
    do_publish = complete if args.publish is None else args.publish
    if do_publish:
        publish(out, root)
    elif args.publish is None:
        print(f"==> not published: partial run ({skipped_by_filter} target(s) "
              f"filtered out). Use --publish to override.")

    if args.strict:
        bad = blockers(out)
        if bad:
            print(f"!! --strict: {len(bad)} target(s) produced no usable model: "
                  + ", ".join(bad), file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())