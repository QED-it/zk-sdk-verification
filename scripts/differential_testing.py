#!/usr/bin/env python3
"""
scripts/differential_testing.py: the differential tests. Each runs a Lean half,
tests/<name>/<name>.lean, and a Rust half, tests/<name>/main.rs, on the same inputs, and
diffs their output. First, it checks that tests/Cargo.lock has the sdk's crate versions. Needs an
extraction and vendor/. Stdlib only.
"""

import difflib
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run(cmd: list[str]) -> list[str]:
    """`cmd`'s stdout lines, stripped; exits if `cmd` fails."""
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if p.returncode:
        sys.exit(f"{' '.join(cmd)} failed:\n{p.stdout}")
    return [ln.strip() for ln in p.stdout.splitlines()]


def lock(path: str) -> set[tuple[str, str]]:
    """The (name, version) of each crate in the Cargo.lock at `path`."""
    return {(p["name"], p["version"]) for p in tomllib.loads((ROOT / path).read_text())["package"]}


def merlin_to_lean(lines: list[str]) -> list[str]:
    """merlin's `debug-transcript` trace, rewritten as the Lean prints `encode`."""
    out = "\n".join(lines)
    out = re.sub(r"\t#.*|(?<=PRF:).*", "", out)  # merlin's comments, PRF bytes
    out = re.sub(r"Initialize STROBE-128\((\w*)\)", r"meta-AD : \1", out)
    out = re.sub(r" \|\| LE32\((\d+)\)", lambda m: int(m[1]).to_bytes(4, "little").hex(), out)
    return [ln.strip() for ln in out.splitlines()]


# Each test's directory under tests/, with the rewrite of its Rust output into the Lean's.
TESTS = {
    "transcript": merlin_to_lean,  # the model's `encode` vs merlin's trace of transcript.rs
    "hkdf": lambda lines: lines,  # the interface's `Kdf.hkdf` vs the sdk's HKDF-SHA512
}


def main() -> int:
    # A crate the sdk also uses must be at the sdk's version; test-only crates are free.
    sdk = lock("vendor/zk-elgamal-proof/Cargo.lock")
    names = {n for n, _ in sdk}
    if drift := sorted(f"{n} {v}" for n, v in lock("tests/Cargo.lock") - sdk if n in names):
        sys.exit(f"tests/Cargo.lock: not the sdk's versions: {', '.join(drift)}")
    failed = False
    for name, rewrite in TESTS.items():
        lean_path, rust_path = f"tests/{name}/{name}.lean", f"tests/{name}/main.rs"
        lean = run(["lake", "lean", lean_path])  # builds its imports first, if stale
        rust = rewrite(run(["cargo", "run", "-q", "--locked", "--manifest-path", "tests/Cargo.toml",
                            "--bin", name]))
        diff = "\n".join(difflib.unified_diff(lean, rust, lean_path, rust_path, lineterm=""))
        print(diff or f"ok   {name}: {len(lean)} lines match")
        failed |= bool(diff)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
