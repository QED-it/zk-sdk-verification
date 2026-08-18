#!/usr/bin/env python3
"""Fast lexical guardrails for committed Lean sources.

The kernel build remains authoritative. These checks prevent known trust-surface escapes from
being hidden in generated or hand-written files before Lean is invoked.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path


FORBIDDEN = ("sorry", "native_decide")


def code_without_comments(text: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i] if not depth else "\n" if text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def violations(path: Path) -> list[str]:
    code = code_without_comments(path.read_text(errors="replace"))
    found = []
    for token in FORBIDDEN:
        if re.search(rf"\b{re.escape(token)}\b", code):
            found.append(token)
    return found


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    failures = []
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts or path.name.endswith("External_Template.lean"):
            continue
        for token in violations(path):
            failures.append(f"{path.relative_to(root.parent)}: forbidden `{token}`")
    for failure in failures:
        print(f"error: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("ok: Lean sources contain no sorry or native_decide")
    return 0


if __name__ == "__main__":
    sys.exit(main())
