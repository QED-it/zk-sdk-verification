#!/usr/bin/env python3
"""
scripts/transcript_diff.py: transcript differential test. Diffs `encode` of the Lean model
(tests/transcript/transcript.lean) against merlin's trace of the sdk's transcript.rs
(tests/transcript/src/main.rs), on the same calls. Needs an extraction and vendor/. Stdlib only.
"""

import difflib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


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


def main() -> int:
    # The Lean half's imports, rebuilt if stale.
    run(["lake", "build", "-q", "ZkSdk.Model.Transcript.Funs"])
    lean = run(["lake", "env", "lean", "tests/transcript/transcript.lean"])
    rust = merlin_to_lean(run(["cargo", "run", "-q", "--locked", "--manifest-path",
                               "tests/transcript/Cargo.toml"]))
    diff = "\n".join(difflib.unified_diff(lean, rust, "lean", "rust", lineterm=""))
    print(diff or f"ok   {len(lean)} lines match")
    return 1 if diff else 0


if __name__ == "__main__":
    sys.exit(main())
