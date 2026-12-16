#!/usr/bin/env python3
"""
scripts/ci_checks.py: the repo-wide checks CI runs (.github/workflows/lean.yml), so a local run
fails where CI would. Run after an extraction (setup.sh or extract.py).

    scripts/ci_checks.py [check ...]

With names, only those checks (CI runs each where it belongs, so the cheap ones fail fast); with
none, all of them. Stops at the first failing check, with exit 1.
"""

import difflib
import hashlib
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

import gap_report

ROOT = Path(__file__).resolve().parent.parent
DIFFTEST = "tests/difftest"
CARGO_RUN = ("cargo", "run", "-q", "--manifest-path", f"{DIFFTEST}/Cargo.toml", "--bin")


def run(*cmd: str, **kw) -> bool:
    """Run `cmd` in the repo root; True if it succeeds."""
    return subprocess.run(cmd, cwd=ROOT, **kw).returncode == 0


def output(*cmd: str, stdin: list[str] | None = None) -> list[str]:
    """`cmd`'s stdout lines, stripped, fed the lines `stdin`; exits if `cmd` fails."""
    text = None if stdin is None else "\n".join(stdin)
    p = subprocess.run(cmd, cwd=ROOT, input=text, stdout=subprocess.PIPE, text=True)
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


def ruff_on_path_is(spec: str) -> bool:
    """The ruff on PATH is the exact version `spec` (`==X.Y.Z`) pins."""
    if not spec.startswith("==") or not shutil.which("ruff"):
        return False
    p = subprocess.run(("ruff", "--version"), stdout=subprocess.PIPE, text=True)
    return p.returncode == 0 and p.stdout.split()[1:] == [spec.removeprefix("==").strip()]


def lint() -> bool:
    """ruff on scripts/, at ruff.toml's required-version: the ruff on PATH when it is that
    version, otherwise that version through uvx (needs uv)."""
    spec = tomllib.loads((ROOT / "ruff.toml").read_text())["required-version"]
    if ruff_on_path_is(spec):
        return run("ruff", "check", "scripts/")
    return run("uvx", "--from", f"ruff{spec}", "ruff", "check", "scripts/")


def merlin_to_lean(lines: list[str], prf: bool = False) -> list[str]:
    """merlin's `debug-transcript` trace, rewritten as the Lean prints `encode`; `prf` keeps the
    PRF bytes."""
    out = "\n".join(lines)
    out = re.sub(r"\t#.*" if prf else r"\t#.*|(?<=PRF:).*", "", out)
    out = re.sub(r"Initialize STROBE-128\((\w*)\)", r"meta-AD : \1", out)
    out = re.sub(r" \|\| LE32\((\d+)\)", lambda m: int(m[1]).to_bytes(4, "little").hex(), out)
    return [ln.strip() for ln in out.splitlines()]


def eval_msm(lines: list[str]) -> list[str]:
    """A sigma test's Lean output, each `msm` block evaluated by dalek (`msm.rs`)."""
    return output(*CARGO_RUN, "msm", stdin=lines)


def rejected(lines: list[str]) -> list[str]:
    """A sigma test's output, without the transcript of each vector rejected before the batched
    check: the spec has none there."""
    out: list[str] = []
    for ln in lines:
        if ln in ("reject: deserialization", "reject: input guard", "reject: commitment guard"):
            while not out[-1].startswith("vector "):  # drops the vector's transcript
                out.pop()
        out.append(ln)
    return out


# A test's rewrites of its Lean and Rust outputs into one form, by name prefix (`a2`: the sigma
# tests); `list` keeps an output as is.
REWRITES = {
    "transcript": (list, merlin_to_lean),
    "a2": (lambda ls: rejected(eval_msm(ls)), lambda ls: rejected(merlin_to_lean(ls, prf=True))),
}


def vectors_ok(name: str) -> bool:
    """A sigma test's vectors match `vectors.sha256`: their seed is fixed, so changes show."""
    path = f"target/{name}.vectors"
    line = f"{hashlib.sha256((ROOT / DIFFTEST / path).read_bytes()).hexdigest()}  {path}"
    if line in (ROOT / DIFFTEST / "vectors.sha256").read_text().splitlines():
        return True
    print(f"not in {DIFFTEST}/vectors.sha256 (changed, or not deterministic):\n{line}")
    return False


def outcomes_ok(lines: list[str]) -> bool:
    """A sigma test's output accepts each honest vector and rejects each mutant."""
    names = [ln.removeprefix("vector ") for ln in lines if ln.startswith("vector ")]
    outcomes = [ln for ln in lines if ln == "accept" or ln.startswith("reject: ")]
    wrong = [
        f"wrong outcome: {name}: {outcome}"
        for name, outcome in zip(names, outcomes, strict=True)
        if name.startswith("honest_") != (outcome == "accept")
    ]
    for w in wrong:
        print(w)
    return not wrong


def difftest() -> bool:
    """Each test runs its Lean half, <name>/<name>.lean, and its Rust half, <name>/main.rs, on
    the same inputs; their outputs must match. A sigma test (`a2`) first generates its vectors
    (`sigma.rs`), which `vectors_ok` and `outcomes_ok` check. Needs vendor/."""
    # Every directory with a Rust half is a test; Cargo.toml needs a `bin` for it.
    names = sorted(p.parent.name for p in (ROOT / DIFFTEST).glob("*/main.rs"))
    if not names:
        sys.exit(f"no tests under {DIFFTEST}")
    # Seeded from the sdk's, cargo keeps the sdk's versions and adds only the test-only crates.
    shutil.copyfile(ROOT / "vendor/zk-elgamal-proof/Cargo.lock", ROOT / DIFFTEST / "Cargo.lock")
    passed = True
    for name in names:
        lean_rewrite, rust_rewrite = REWRITES.get(name.split("_")[0], (list, list))
        lean_path, rust_path = f"{DIFFTEST}/{name}/{name}.lean", f"{DIFFTEST}/{name}/main.rs"
        sigma = name.startswith("a2")
        if sigma:
            output(*CARGO_RUN, name, "generate")
            passed &= vectors_ok(name)
        lean = lean_rewrite(output("lake", "lean", lean_path))  # builds its imports, if stale
        rust = rust_rewrite(output(*CARGO_RUN, name))
        diff = "\n".join(difflib.unified_diff(lean, rust, lean_path, rust_path, lineterm=""))
        print(diff or f"ok   {name}: {len(lean)} lines match")
        passed &= not diff and (not sigma or outcomes_ok(rust))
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
