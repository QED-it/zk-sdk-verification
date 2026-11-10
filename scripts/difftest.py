#!/usr/bin/env python3
"""
scripts/difftest.py: the differential tests. Each runs a Lean half,
tests/difftest/<name>/<name>.lean, and a Rust half, tests/difftest/<name>/main.rs, on the
same inputs, and diffs their output. Needs an extraction and vendor/. Stdlib only.
"""

import difflib
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = "tests/difftest"  # the Cargo package of the Rust halves, a directory per test


def run(cmd: list[str]) -> list[str]:
    """`cmd`'s stdout lines, stripped; exits if `cmd` fails."""
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if p.returncode:
        sys.exit(f"{' '.join(cmd)} failed:\n{p.stdout}")
    return [ln.strip() for ln in p.stdout.splitlines()]


def merlin_to_lean(lines: list[str]) -> list[str]:
    """merlin's `debug-transcript` trace, rewritten as the Lean prints `encode`."""
    out = "\n".join(lines)
    out = re.sub(r"\t#.*|(?<=PRF:).*", "", out)  # merlin's comments, PRF bytes
    out = re.sub(r"Initialize STROBE-128\((\w*)\)", r"meta-AD : \1", out)
    out = re.sub(r" \|\| LE32\((\d+)\)", lambda m: int(m[1]).to_bytes(4, "little").hex(), out)
    return [ln.strip() for ln in out.splitlines()]


# Each test's directory under DIR, with the rewrite of its Rust output into the Lean's.
TESTS = {
    "transcript": merlin_to_lean,  # the model's `encode` vs merlin's trace of transcript.rs
    "hkdf": lambda lines: lines,  # the interface's `Kdf.hkdf` vs the sdk's HKDF-SHA512
}


def main() -> int:
    # Seeded from the sdk's, cargo keeps the sdk's versions and adds only the test-only crates.
    shutil.copyfile(ROOT / "vendor/zk-elgamal-proof/Cargo.lock", ROOT / DIR / "Cargo.lock")
    failed = False
    for name, rewrite in TESTS.items():
        lean_path, rust_path = f"{DIR}/{name}/{name}.lean", f"{DIR}/{name}/main.rs"
        lean = run(["lake", "lean", lean_path])  # builds its imports first, if stale
        rust = rewrite(run(["cargo", "run", "-q", "--manifest-path", f"{DIR}/Cargo.toml",
                            "--bin", name]))
        diff = "\n".join(difflib.unified_diff(lean, rust, lean_path, rust_path, lineterm=""))
        print(diff or f"ok   {name}: {len(lean)} lines match")
        failed |= bool(diff)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
