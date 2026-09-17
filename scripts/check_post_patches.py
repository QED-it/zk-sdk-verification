#!/usr/bin/env python3
"""
scripts/check_post_patches.py: Lean side of a post-patch's `Ops:` claim.

A `Class: replay` patch fills a `sorry` with literal transcript appends, declared as
e.g. `Ops: Append("dom-sep", "pubkey-proof")`. No model or Rust test reaches that
Lean, so each side is checked against the Ops line (docs/m0.md Step 8; Rust side
pending). Here: the `Array.make N#usize [...]` literals the diff adds must encode the
Ops strings, in order, with the declared lengths. Only `Append` is known; other
classes are skipped, not checked. Stdlib only, so CI runs it.
"""

import re
import sys
from pathlib import Path

APPEND = re.compile(r'Append\("([^"]*)", "([^"]*)"\)')
LITERAL = re.compile(r"Array\.make (\d+)#usize \[([^\]]*)\]")  # a `[u8; N]` literal


def check(p: Path) -> str:
    header, _, diff = p.read_text().partition("\ndiff --git ")
    if "\nClass: replay" not in header:
        return f"skip {p}"
    ops = re.search(r"^Ops: (.*)$", header, re.MULTILINE)
    if not ops:
        sys.exit(f"{p}: Class replay needs an Ops line")
    want = [s.encode() for pair in APPEND.findall(ops[1]) for s in pair]
    added = "\n".join(ln[1:] for ln in diff.splitlines() if ln.startswith("+"))
    got = [(int(n), bytes(map(int, re.findall(r"(\d+)#u8", b)))) for n, b in LITERAL.findall(added)]
    if [(len(w), w) for w in want] != got:
        sys.exit(f"{p}: Ops {[list(w) for w in want]} != literals {[(n, list(b)) for n, b in got]}")
    return f"ok   {p}: {len(got)} literal(s) match Ops"


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    for p in sorted((root / "patches/post").rglob("*.patch")):
        print(check(p).replace(str(root) + "/", ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
