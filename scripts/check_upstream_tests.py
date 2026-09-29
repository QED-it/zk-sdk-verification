"""Fail when a pre-patch edits or drops an upstream test.

CI's `pre-patch-rust-test` job runs the patched sdk's tests and fails on any failure. It
cannot see a patch that changes a test instead of the code: the suite still passes. This
compares the source of every upstream `#[test]` fn at the pin (the vendor checkout's HEAD)
with the patched working tree fetch-repos.sh leaves. A test a patch adds is fine.

    ./scripts/fetch-repos.sh zk-elgamal-proof && python3 scripts/check_upstream_tests.py
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The crates whose tests vouch for the pre-patches, per repo.
CRATES = {"zk-elgamal-proof": ["zk-sdk", "zk-sdk-pod"]}
TEST_ATTR = re.compile(r"#\[test\]\s*(?:#\[[^\]]*\]\s*)*fn\s+(\$?\w+)")  # `$name`: a macro


def bodies(files: dict) -> dict:
    """{`<file>::<fn>`: whitespace-normalised source} for every `#[test]` fn."""
    out = {}
    for rel, text in files.items():
        for m in TEST_ATTR.finditer(text):
            start = text.find("{", m.end())
            depth, i = 0, start
            while i < len(text):
                depth += {"{": 1, "}": -1}.get(text[i], 0)
                if depth == 0:
                    break
                i += 1
            key = f"{rel}::{m[1]}"
            while key in out:  # the same name in two modules of one file
                key += "'"
            out[key] = " ".join(text[m.start() : i + 1].split())
    return out


def git(tree: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", tree, *args], check=True, capture_output=True,
                          text=True).stdout


def main() -> int:
    bad = 0
    for repo, crates in CRATES.items():
        tree = ROOT / "vendor" / repo
        paths = [p for p in git(tree, "ls-tree", "-r", "--name-only", "HEAD", "--", *crates)
                 .splitlines() if p.endswith(".rs")]
        shipped = bodies({p: git(tree, "show", f"HEAD:{p}") for p in paths})
        patched = bodies({p: (tree / p).read_text() for p in paths if (tree / p).exists()})
        for key in sorted(shipped):
            if key not in patched:
                print(f"FAIL {repo}: {key} is gone under the pre-patches")
                bad += 1
            elif patched[key] != shipped[key]:
                print(f"FAIL {repo}: {key} is edited by a pre-patch")
                bad += 1
        if not bad:
            print(f"ok   {repo}: {len(shipped)} upstream tests unchanged by the pre-patches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
