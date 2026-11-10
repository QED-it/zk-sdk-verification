#!/usr/bin/env python3
"""
scripts/hkdf_diff.py: HKDF differential test. Diffs the Lean interface's `Kdf.hkdf`
(tests/hkdf/hkdf.lean) against the sdk's HKDF-SHA512 (tests/hkdf/src/main.rs), on the same
inputs. Both print the same lines. Stdlib only.
"""

import difflib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run(cmd: list[str]) -> list[str]:
    """`cmd`'s stdout lines; exits if `cmd` fails."""
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if p.returncode:
        sys.exit(f"{' '.join(cmd)} failed:\n{p.stdout}")
    return p.stdout.splitlines()


def main() -> int:
    # The Lean half's imports, rebuilt if stale.
    run(["lake", "build", "-q", "ZkSdk.Spec.Derivation", "Crypto.SHA2.Core"])
    lean = run(["lake", "env", "lean", "tests/hkdf/hkdf.lean"])
    rust = run(["cargo", "run", "-q", "--locked", "--manifest-path", "tests/hkdf/Cargo.toml"])
    diff = "\n".join(difflib.unified_diff(lean, rust, "lean", "rust", lineterm=""))
    print(diff or f"ok   {len(lean)} lines match")
    return 1 if diff else 0


if __name__ == "__main__":
    sys.exit(main())
