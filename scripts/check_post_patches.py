#!/usr/bin/env python3
"""
scripts/check_post_patches.py: Lean side of a post-patch's `Ops:` claim.

A `Class: replay` patch fills a `sorry` with literal transcript ops, declared as e.g.
`Ops: Append("dom-sep", "range-proof"), AppendU64("n", n)`. No model or Rust test
reaches that Lean, so each side is checked against that line (docs/m0.md Step 8; Rust
side pending). Here: the quoted arguments are the byte literals the body passes - a
bare one like `n` is a value - so the `Array.make N#usize [...]` the diff adds must be
exactly them, in order, with the declared lengths. Other classes are skipped. Stdlib
only, so CI runs it.
"""

import re
import sys
from pathlib import Path

OPS = re.compile(r"^Ops: (.*(?:\n[ \t]+.*)*)$", re.MULTILINE)  # a line, or an indented block
STRING = re.compile(r'"([^"]*)"')
LITERAL = re.compile(r"Array\.make (\d+)#usize \[([^\]]*)\]")  # a `[u8; N]` literal


def check(p: Path) -> str:
    header, _, diff = p.read_text().partition("\ndiff --git ")
    # A blank context line is " ", not "": stripped, GNU patch (CI) rejects the hunk.
    if any(not ln for ln in diff.rstrip("\n").splitlines()):
        sys.exit(f"{p}: blank line in the diff; a blank context line keeps its leading space")
    if "\nClass: replay" not in header:
        return f"skip {p}"
    ops = OPS.search(header)
    if not ops:
        sys.exit(f"{p}: Class replay needs an Ops line")
    want = [(len(s), s) for s in map(str.encode, STRING.findall(ops[1]))]
    added = "\n".join(ln[1:] for ln in diff.splitlines() if ln.startswith("+"))
    got = [(int(n), bytes(map(int, re.findall(r"(\d+)#u8", b)))) for n, b in LITERAL.findall(added)]
    if want != got:
        sys.exit(f"{p}: Ops declares {want}, diff adds {got}")
    return f"ok   {p}: {len(got)} literal(s) match Ops"


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    for p in sorted((root / "patches/post").rglob("*.patch")):
        print(check(p).replace(str(root) + "/", ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
