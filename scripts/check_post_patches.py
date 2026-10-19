#!/usr/bin/env python3
"""
scripts/check_post_patches.py: Lean side of a post-patch's `Ops:` claim.

A `Class: replay` patch fills a `sorry` with literal transcript ops, declared as e.g.
`Ops: Append("dom-sep", "range-proof"), AppendU64("n", n)`. No model or Rust test
reaches that Lean, so each side is checked against that line (docs/m0.md Step 8; Rust
side pending). Here: the quoted arguments are the byte literals the body passes - a
bare one like `n` is a value - so the `Array.make N#usize [...]` the diff adds must be
exactly them, in order, with the declared lengths. Quoting nothing bars an undeclared
literal but binds none, so it logs `NONE`. Other classes are skipped; an unreadable
`Class:` stops the run. An empty post-patch tree is valid: all current gaps may be resolved on
the Rust side or as explicit hand models. Stdlib only, so CI runs it.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# extract-gap/SKILL.md's taxonomy; a value outside it is a typo, not a class to skip.
CLASSES = {"equiv-rewrite", "replay", "totality", "boundary", "hand-model", "weaken", "strengthen"}

CLASS = re.compile(r"^Class: (.+)$", re.MULTILINE)
OPS = re.compile(r"^Ops: (.*(?:\n[ \t]+.*)*)$", re.MULTILINE)  # a line, or an indented block
STRING = re.compile(r'"([^"]*)"')
LITERAL = re.compile(r"Array\.make (\d+)#usize \[([^\]]*)\]")  # a `[u8; N]` literal
BYTE = re.compile(r"(\d+)#u8")


def check(p: Path) -> str:
    header, _, diff = p.read_text().partition("\ndiff --git ")
    p = p.relative_to(ROOT)  # read first: every message below is repo-relative
    cls = CLASS.search(header)
    if not cls:
        sys.exit(f"{p}: no `Class:` line")
    kind = cls[1].strip()
    if kind not in CLASSES:
        sys.exit(f"{p}: unknown Class {kind!r}, not one of {sorted(CLASSES)}")
    if kind != "replay":
        return f"skip {p}: Class {kind} makes no Ops claim about Lean literals"
    ops = OPS.search(header)
    if not ops:
        sys.exit(f"{p}: Class replay needs an Ops line")
    want = [(len(s), s) for s in map(str.encode, STRING.findall(ops[1]))]
    added = "\n".join(ln[1:] for ln in diff.splitlines() if ln.startswith("+"))
    try:
        got = [(int(n), bytes(map(int, BYTE.findall(b)))) for n, b in LITERAL.findall(added)]
    except ValueError as e:  # a byte outside 0..255; name the patch rather than traceback
        sys.exit(f"{p}: bad byte in an Array.make literal: {e}")
    if want != got:
        sys.exit(f"{p}: Ops declares {want}, diff adds {got}")
    if not want:
        return f"NONE {p}: Ops declares no byte literal, diff adds none"
    return f"ok   {p}: {len(want)} literal(s) match Ops"


def main() -> int:
    patches = sorted((ROOT / "patches/post").rglob("*.patch"))
    if not patches:
        print("ok   no post-extraction patches")
        return 0
    for p in patches:
        print(check(p))
    return 0


if __name__ == "__main__":
    sys.exit(main())
