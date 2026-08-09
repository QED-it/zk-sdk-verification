#!/usr/bin/env python3
"""
scripts/extract.py - M0 Step 2: run the source under verification through
Charon + Aeneas, and regenerate the translation-gap inventory.

    scripts/extract.py [OUT_DIR] [options]

PIPELINE
--------
  verification/scope.toml   the source of truth for WHAT is translated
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

Aeneas always writes to OUT/<target>/. A target with `dest` in scope.toml then
gets its generated files copied into that in-repo directory, leaving any
hand-written files there untouched.

gap_report.py is imported so that verdicts and the blocker set
are defined once (avoiding code duplication and limiting possible inconsistencies).
The `gap_report.py` script stays runnable on its own against a finished OUT_DIR.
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

import gap_report


# --- environment ----------------------------------------------------------

def build_env() -> dict:
    """PATH for the pinned nightly and Lean, plus the opam switch Aeneas needs."""
    env = dict(os.environ)
    parts = [str(Path.home() / ".cargo/bin"), str(Path.home() / ".elan/bin")]
    if sys.platform == "darwin" and shutil.which("brew"):
        # Homebrew's bin is absent from a non-login shell's PATH.
        try:
            prefix = subprocess.run(["brew", "--prefix"], capture_output=True,
                                    text=True, timeout=30).stdout.strip()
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
            capture_output=True, text=True, timeout=30, env=env)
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


def raise_stack_limit(stack_kb: int) -> str:
    """Raise RLIMIT_STACK; children inherit it."""
    want = stack_kb * 1024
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


# --- scope.toml -----------------------------------------------------------

def parse_scope(scope: Path, out: Path, root: Path):
    """scope.toml -> per-target argument files, targets.tsv, proves.tsv."""
    data = tomllib.loads(scope.read_text())
    defaults = data.get("defaults", {})
    (out / "args").mkdir(parents=True, exist_ok=True)
    targets, proves, seen = [], [], set()

    for t in data.get("target", []):
        name = t.get("name") or t["crate"].replace("/", "-")
        # Every artifact path derives from `name`; a duplicate silently clobbers.
        if name in seen:
            sys.exit(f"scope.toml: duplicate target name {name!r}")
        seen.add(name)

        args = []
        for p in t.get("start_from", []):
            # Charon comma-splits this flag's value itself.
            if "," in p:
                sys.exit(f"scope.toml [{name}]: {p!r} must not contain ','")
            args += ["--start-from", p]
        for key in ("opaque", "exclude", "include"):
            for p in t.get(key, defaults.get(key, [])) + t.get(key + "_extra", []):
                args += ["--" + key, p]
        (out / "args" / f"{name}.txt").write_text("".join(a + "\n" for a in args))

        targets.append(dict(status=t.get("status", ""), repo=t["repo"],
                            crate=t["crate"], name=name,
                            dest=check_dest(t.get("dest", ""), name, root)))
        for pr in t.get("proves", []):
            proves.append(dict(name=name, theorem=pr.get("theorem", "?"),
                               item=pr.get("item", "")))

    gap_report.write_tsv(out, "targets.tsv", targets)
    gap_report.write_tsv(out, "proves.tsv", proves)
    return targets


def check_dest(dest: str, name: str, root: Path) -> str:
    """Reject a `dest` that escapes the repo; scope.toml should not write anywhere."""
    if not dest:
        return ""
    p = (root / dest).resolve()
    if root not in p.parents and p != root:
        sys.exit(f"scope.toml [{name}]: dest {dest!r} is outside the repo")
    return dest


# --- running the tools ----------------------------------------------------

def run_tool(cmd, log: Path, env: dict, cwd: Path = None):
    """Run one tool; a negative code means killed by signal."""
    t0 = time.time()
    try:
        with log.open("wb") as fh:
            # stdin from /dev/null: cargo otherwise eats the driver's input.
            p = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                               stdout=fh, stderr=subprocess.STDOUT)
        rc = p.returncode
    except OSError as e:
        # Missing vendor dir or unexecutable binary: one target fails, not the run.
        log.write_text(f"extract.py: could not run {cmd[0]}: {e}\n")
        rc = 127
    return rc, int(time.time() - t0)


def describe_rc(rc: int) -> str:
    if rc >= 0:
        return f"exit {rc}"
    try:
        nm = signal.Signals(-rc).name
    except ValueError:
        nm = "unknown"
    hint = " - likely stack overflow" if -rc in (signal.SIGSEGV, signal.SIGBUS) else ""
    return f"killed by {nm}{hint}"


def extract_one(name, repo, crate, root, out, charon, aeneas, env):
    """Extract one target into OUT. Returns (run.tsv row, number of Lean files)."""
    llbc = out / f"{name}.llbc"
    dest = out / name
    # Clear both: a stale Lean dir from a previous run would look like success.
    llbc.unlink(missing_ok=True)
    shutil.rmtree(dest, ignore_errors=True)

    args = [a for a in (out / "args" / f"{name}.txt").read_text().split("\n") if a]

    # `-- --locked`: the crate graph must resolve exactly as the committed Cargo.lock.
    crc, csec = run_tool(
        [str(charon), "cargo", "--preset=aeneas"] + args
        + ["--dest-file", str(llbc), "--", "--locked"],
        out / f"charon-{name}.log", env, cwd=root / "vendor" / repo / crate)

    arc, asec = "-", 0
    if llbc.exists():
        dest.mkdir(parents=True, exist_ok=True)
        # -split-files also emits *External_Template.lean: the trusted surface.
        arc, asec = run_tool(
            [str(aeneas), "-backend", "lean", "-split-files", str(llbc),
             "-dest", str(dest)],
            out / f"aeneas-{name}.log", env)

    # Charon errors are non-fatal, so the filesystem is the ground truth for output.
    n_lean = len(list(dest.glob("*.lean"))) if dest.is_dir() else 0
    if not llbc.exists():
        print(f"    FAIL charon ({describe_rc(crc)}): no llbc emitted")
    elif n_lean == 0:
        print(f"    FAIL aeneas ({describe_rc(arc)}): llbc present, no Lean emitted")
    else:
        note = "" if crc == 0 and arc == 0 else \
            f"  [charon {describe_rc(crc)}, aeneas {describe_rc(arc)}]"
        print(f"    ok: {n_lean} Lean file(s){note}")
    return run_row(name, crc, csec, arc, asec), n_lean


def run_row(name, charon_rc, charon_secs=0, aeneas_rc="-", aeneas_secs=0):
    """One run.tsv row, built against the schema gap_report defines."""
    return dict(name=name, charon_rc=charon_rc, charon_secs=charon_secs,
                aeneas_rc=aeneas_rc, aeneas_secs=aeneas_secs)


def sync_dest(staging: Path, dest: Path):
    """Copy the generated files into an in-repo dest, leaving hand-written ones alone."""
    dest.mkdir(parents=True, exist_ok=True)
    copied = [n for n in gap_report.GENERATED if (staging / n).exists()]
    for n in copied:
        shutil.copy2(staging / n, dest / n)
    return copied


# --- publication ----------------------------------------------------------

def publish(out: Path, root: Path):
    """Copy the inventory to docs/"""
    docs = root / "docs"
    docs.mkdir(exist_ok=True)
    shutil.copy2(out / "GAPS.md", docs / "GAPS.md")
    print(f"==> published {docs / 'GAPS.md'}")


def blockers(out: Path):
    """Targets whose verdict means no usable model. Read as data, not grepped."""
    path = out / "summary.tsv"
    if not path.exists():
        return []
    with path.open() as fh:
        return [r["name"] for r in csv.DictReader(fh, delimiter="\t")
                if r.get("verdict") in gap_report.HARD_BLOCKERS]


# --------------------------------------------------------------------------

def main() -> int:
    root = Path(__file__).resolve().parent.parent
    default_out = Path(os.environ.get("TMPDIR", "/tmp")) / "ct-extract-full"

    ap = argparse.ArgumentParser(
        description="Run Charon + Aeneas over the targets in verification/scope.toml.")
    ap.add_argument("out_dir", nargs="?", default=str(default_out),
                    help="output directory (default: a temp dir; llbcs are large)")
    ap.add_argument("--only", default=os.environ.get("EXTRACT_ONLY", ""),
                    help="comma-separated target names; others recorded as 'not run'")
    ap.add_argument("--strict", action="store_true",
                    default=os.environ.get("EXTRACT_STRICT") == "1",
                    help=f"exit non-zero on any verdict in {sorted(gap_report.HARD_BLOCKERS)}")
    ap.add_argument("--no-sync", action="store_true",
                    help="do not copy generated files into targets' scope.toml `dest`")
    ap.add_argument("--publish", dest="publish", action="store_true", default=None,
                    help="copy GAPS.md to docs/ even after a partial run")
    ap.add_argument("--no-publish", dest="publish", action="store_false",
                    help="never copy GAPS.md to docs/")
    ap.add_argument("--dry-run", action="store_true",
                    help="validate scope.toml and write args, then stop")
    args = ap.parse_args()

    charon = root / "vendor/charon/bin/charon"
    aeneas = root / "vendor/aeneas/bin/aeneas"
    scope = root / "verification/scope.toml"

    for p, msg in ((charon, "run scripts/setup-toolchain.sh first"),
                   (aeneas, "run scripts/setup-toolchain.sh first"),
                   (scope, f"missing {scope}")):
        if not p.exists():
            print(msg, file=sys.stderr)
            return 1

    out = Path(args.out_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)

    targets = parse_scope(scope, out, root)
    print("==> targets in scope.toml:")
    for t in targets:
        arrow = f" -> {t['dest']}" if t["dest"] else ""
        print(f"    [{t['status']:<12}] {t['name']} ({t['crate']}){arrow}")
    print()

    if args.dry_run:
        print(f"==> dry run: scope.toml valid, {len(targets)} target(s)")
        return 0

    env = build_env()
    print(f"==> {raise_stack_limit(65520)}")
    subprocess.run([str(root / "scripts/fetch-repos.sh")], check=True, env=env)

    only = {n for n in args.only.split(",") if n}
    rows, ran, filtered = [], 0, 0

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
        row, n_lean = extract_one(name, repo, crate, root, out, charon, aeneas, env)
        rows.append(row)
        ran += 1

        # Only sync a successful extraction: a failed one must not wipe the model.
        if dest and n_lean and not args.no_sync:
            print(f"    synced to {dest}: {', '.join(sync_dest(out / name, root / dest))}")
        elif dest and not n_lean:
            print(f"    not synced to {dest}: no Lean emitted")

    gap_report.write_tsv(out, "run.tsv", rows)

    print()
    gap_report.main(out)
    print(f"==> models in {out}/<target>/")
    print(f"==> report  {out}/GAPS.md   (summary: {out}/summary.tsv)")

    # Only a complete run may overwrite the committed inventory.
    complete = filtered == 0 and ran > 0
    do_publish = complete if args.publish is None else args.publish
    if do_publish:
        publish(out, root)
    elif args.publish is None:
        print(f"==> not published: partial run ({filtered} filtered out). "
              f"Use --publish to override.")

    if args.strict:
        bad = blockers(out)
        if bad:
            print(f"!! --strict: {len(bad)} target(s) produced no usable model: "
                  + ", ".join(bad), file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())