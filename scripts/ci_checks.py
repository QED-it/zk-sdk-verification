#!/usr/bin/env python3
"""
scripts/ci_checks.py: the repo-wide checks CI runs (.github/workflows/lean.yml), so a local run
fails where CI would. Run after an extraction (setup.sh or extract.py).

    scripts/ci_checks.py [check ...]

With names, only those checks (CI runs each where it belongs, so the cheap ones fail fast); with
none, all of them. Stops at the first failing check, with exit 1.
"""

import difflib
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

import gap_report

ROOT = Path(__file__).resolve().parent.parent
DIFFTEST = "tests/difftest"


def run(*cmd: str, **kw) -> bool:
    """Run `cmd` in the repo root; True if it succeeds."""
    return subprocess.run(cmd, cwd=ROOT, **kw).returncode == 0


def output(*cmd: str) -> list[str]:
    """`cmd`'s stdout lines, stripped; exits if `cmd` fails."""
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if p.returncode:
        sys.exit(f"{' '.join(cmd)} failed:\n{p.stdout}")
    return [ln.strip() for ln in p.stdout.splitlines()]


def targets() -> bool:
    """targets.toml parses and validates."""
    return run(sys.executable, "scripts/extract.py", "--dry-run", stdout=subprocess.DEVNULL)


def extraction() -> bool:
    """libs/ and the gap report are as committed: the last extraction changed nothing."""
    return run("git", "diff", "--exit-code", "libs", gap_report.REPORT)


def native_decide() -> bool:
    """No native_decide in the Lean sources under libs/."""
    hits = [
        f"{p.relative_to(ROOT)}:{n}: {line.strip()}"
        for p in sorted((ROOT / "libs").rglob("*.lean"))
        if ".lake" not in p.parts
        for n, line in enumerate(p.read_text().splitlines(), 1)
        if "native_decide" in line
    ]
    for hit in hits:
        print(hit)
    return not hits


def lint() -> bool:
    """ruff on scripts/, at ruff.toml's required-version (needs uv)."""
    version = tomllib.loads((ROOT / "ruff.toml").read_text())["required-version"]
    return run("uvx", "--from", f"ruff{version}", "ruff", "check", "scripts/")


def merlin_to_lean(lines: list[str], prf: bool = False) -> list[str]:
    """merlin's `debug-transcript` trace, rewritten as the Lean prints `encode`; with `prf`, each
    PRF keeps its squeezed bytes."""
    out = "\n".join(lines)
    # merlin's comments, and the PRF bytes unless kept
    out = re.sub(r"\t#.*" if prf else r"\t#.*|(?<=PRF:).*", "", out)
    out = re.sub(r"Initialize STROBE-128\((\w*)\)", r"meta-AD : \1", out)
    out = re.sub(r" \|\| LE32\((\d+)\)", lambda m: int(m[1]).to_bytes(4, "little").hex(), out)
    return [ln.strip() for ln in out.splitlines()]


def eval_msm(lines: list[str]) -> list[str]:
    """A sigma test's Lean output, each `msm` block replaced by `verify`'s outcome on it, which
    dalek evaluates (`tests/difftest/msm.rs`): the Lean cannot evaluate points."""
    cmd = ["cargo", "run", "-q", "--manifest-path", f"{DIFFTEST}/Cargo.toml", "--bin", "msm"]
    p = subprocess.run(cmd, cwd=ROOT, input="\n".join(lines), stdout=subprocess.PIPE, text=True)
    if p.returncode:
        sys.exit("the msm evaluator failed")
    return [ln.strip() for ln in p.stdout.splitlines()]


def sigma_to_lean(lines: list[str]) -> list[str]:
    """A sigma test's Rust output, rewritten as the Lean prints it: `merlin_to_lean`, keeping the
    PRF bytes (the Lean's injected challenges), and only the outcome for a vector the commitment
    guard rejects: the sdk absorbs each `Y_i` before checking the next, a transcript the spec does
    not have."""
    out: list[str] = []
    for ln in merlin_to_lean(lines, prf=True):
        if ln.startswith("vector "):
            block_start = len(out)
        out.append(ln)
        if ln == "commitment guard":
            out[block_start + 1 :] = [ln]
    return out


# A test's rewrite of its Rust output into the Lean's, where they differ; others compare as is.
RUST_REWRITES = {"transcript": merlin_to_lean, "a2_1": sigma_to_lean}
# A test's rewrite of its Lean output, for what only Rust evaluates.
LEAN_REWRITES = {"a2_1": eval_msm}


def difftest() -> bool:
    """Each test runs its Lean half, <name>/<name>.lean, and its Rust half, <name>/main.rs, on
    the same inputs; their outputs must match. Needs vendor/."""
    # Every directory with a Rust half is a test; Cargo.toml needs a [[bin]] for it.
    names = sorted(p.parent.name for p in (ROOT / DIFFTEST).glob("*/main.rs"))
    if not names:
        sys.exit(f"no tests under {DIFFTEST}")
    # Seeded from the sdk's, cargo keeps the sdk's versions and adds only the test-only crates.
    shutil.copyfile(ROOT / "vendor/zk-elgamal-proof/Cargo.lock", ROOT / DIFFTEST / "Cargo.lock")
    passed = True
    for name in names:
        rust_rewrite = RUST_REWRITES.get(name, lambda lines: lines)
        lean_rewrite = LEAN_REWRITES.get(name, lambda lines: lines)
        lean_path, rust_path = f"{DIFFTEST}/{name}/{name}.lean", f"{DIFFTEST}/{name}/main.rs"
        lean = lean_rewrite(output("lake", "lean", lean_path))  # builds its imports, if stale
        cargo = ("cargo", "run", "-q", "--manifest-path", f"{DIFFTEST}/Cargo.toml", "--bin", name)
        rust = rust_rewrite(output(*cargo))
        diff = "\n".join(difflib.unified_diff(lean, rust, lean_path, rust_path, lineterm=""))
        print(diff or f"ok   {name}: {len(lean)} lines match")
        passed &= not diff
    return passed


# In run order: the slow difftest last.
CHECKS = {
    "targets": targets,
    "extraction": extraction,
    "native-decide": native_decide,
    "lint": lint,
    "difftest": difftest,
}


def main() -> int:
    sys.stdout.reconfigure(line_buffering=True)  # in order with the tools' output when piped (CI)
    names = sys.argv[1:] or list(CHECKS)
    unknown = [n for n in names if n not in CHECKS]
    if unknown:
        print(f"unknown check: {' '.join(unknown)} (one of: {' '.join(CHECKS)})", file=sys.stderr)
        return 2
    for name in names:
        print(f"==> {name}")
        if not CHECKS[name]():
            sys.exit(f"{name} failed")
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
