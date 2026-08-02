#!/usr/bin/env python3
"""
scripts/llbc-diff.py - structurally compare two .llbc files, or pretty-print one.

    scripts/llbc-diff.py OLD.llbc NEW.llbc        # what differs, and where
    scripts/llbc-diff.py --pretty IN.llbc OUT.json # indented copy, for reading

WHY NOT JUST PRETTY-PRINT AND DIFF
----------------------------------
Charon writes the llbc as a single line of JSON, so `cmp` reports a byte offset
and `diff` reports "line 1 differs" - neither locates anything. The obvious fix
is to indent both files and diff the result, but that is the wrong tool twice
over:

 - The big targets are 60-82MB on one line. Indented, they are several hundred
   MB each, and a textual diff of two such files reports thousands of shifted
   lines for a single inserted element.
 - A textual diff cannot tell you *what kind* of difference it found. The
   question that matters is whether two runs differ in recorded metadata
   (harmless), in the ORDER of a list (harmless, but means the llbc is not
   byte-reproducible, which matters for the CI plan in docs/m0.md Step 6), or in
   actual translated content (serious).

This walks both JSON trees and reports differences as JSON paths, classified.
Pretty-printing is still available via --pretty when you want to read a file,
but it stays a deliberate, single-file operation rather than something the
extraction script does to every target on every run.

MEMORY
------
Loading an 82MB JSON into Python dicts costs well over a gigabyte. Files above
--max-mb (default 25) are refused unless you pass --force. The small Track A
targets are comfortably under that, and they are enough to identify run-to-run
metadata, which is what you usually want.
"""

import argparse
import json
import sys
from pathlib import Path


def load(path: Path, max_mb: float, force: bool):
    size = path.stat().st_size / 1e6
    if size > max_mb and not force:
        sys.exit(f"{path.name} is {size:.0f}MB; refusing to parse. "
                 f"Use a smaller target, or --force (needs several GB of RAM).")
    with path.open() as f:
        return json.load(f)


def key_of(x):
    """Stable, hashable summary of a JSON value, for order-insensitive compare."""
    return json.dumps(x, sort_keys=True)


def walk(a, b, path, diffs, limit):
    """Record differences between two JSON trees as (kind, path, detail).

    Kinds:
      type      - the two sides are different JSON types at this path
      only-old  - key present on the old side only
      only-new  - key present on the new side only
      length    - lists of different length
      reordered - lists with the same elements in a different order. Called out
                  separately because it means the two runs produced the same
                  content and the serialisation is simply not deterministic -
                  a very different conclusion from a content change.
      value     - differing scalars
    """
    if len(diffs) >= limit:
        return

    if type(a) is not type(b):
        diffs.append(("type", path, f"{type(a).__name__} vs {type(b).__name__}"))
        return

    if isinstance(a, dict):
        for k in a.keys() - b.keys():
            diffs.append(("only-old", f"{path}.{k}", ""))
        for k in b.keys() - a.keys():
            diffs.append(("only-new", f"{path}.{k}", ""))
        # Sorted so a rerun reports differences in the same order every time.
        for k in sorted(a.keys() & b.keys()):
            walk(a[k], b[k], f"{path}.{k}", diffs, limit)
        return

    if isinstance(a, list):
        if len(a) != len(b):
            diffs.append(("length", path, f"{len(a)} vs {len(b)}"))
            return
        # Same elements in a different order is a distinct finding, so check it
        # before descending - otherwise a single rotation reports as thousands
        # of value differences and buries everything else.
        if a != b and sorted(map(key_of, a)) == sorted(map(key_of, b)):
            diffs.append(("reordered", path, f"{len(a)} element(s)"))
            return
        for i, (x, y) in enumerate(zip(a, b)):
            walk(x, y, f"{path}[{i}]", diffs, limit)
        return

    if a != b:
        diffs.append(("value", path, f"{str(a)[:60]!r} vs {str(b)[:60]!r}"))


def main() -> int:
    p = argparse.ArgumentParser(add_help=True, description=__doc__.split("\n")[1])
    p.add_argument("old")
    p.add_argument("new", nargs="?")
    p.add_argument("--pretty", action="store_true",
                   help="write an indented copy of OLD to NEW and exit")
    p.add_argument("--max-mb", type=float, default=25.0)
    p.add_argument("--force", action="store_true")
    p.add_argument("--limit", type=int, default=40,
                   help="stop after this many differences")
    args = p.parse_args()

    old = Path(args.old)

    if args.pretty:
        if not args.new:
            sys.exit("--pretty needs an output path")
        data = load(old, args.max_mb, args.force)
        # sort_keys so two pretty-printed files are comparable line by line even
        # when the source serialisation ordered its keys differently.
        Path(args.new).write_text(json.dumps(data, indent=2, sort_keys=True))
        print(f"wrote {args.new}")
        return 0

    if not args.new:
        sys.exit("need two files, or --pretty")
    new = Path(args.new)

    a, b = load(old, args.max_mb, args.force), load(new, args.max_mb, args.force)

    # Top-level shape first: it is usually where run metadata lives, and knowing
    # the key set makes the paths below readable.
    if isinstance(a, dict) and isinstance(b, dict):
        print("top-level keys: " + ", ".join(sorted(a.keys() | b.keys())) + "\n")

    diffs = []
    walk(a, b, "", diffs, args.limit)

    if not diffs:
        print("identical")
        return 0

    for kind, path, detail in diffs:
        print(f"{kind:<10} {path or '<root>'}" + (f"   {detail}" if detail else ""))

    kinds = {k for k, _, _ in diffs}
    print(f"\n{len(diffs)} difference(s)"
          + (" (limit reached; rerun with --limit)" if len(diffs) >= args.limit else ""))

    # The interpretation, stated rather than left to the reader.
    if kinds <= {"reordered"}:
        print("All differences are ordering only: same content, non-deterministic "
              "serialisation. The extraction agrees; the llbc is not byte-reproducible.")
    elif kinds <= {"value", "reordered"} and len(diffs) < 5:
        print("A handful of scalar differences - check whether these are recorded "
              "run metadata (paths, versions, timestamps) rather than translated content.")
    else:
        print("Structural differences: the two runs translated different things.")
    return 1


if __name__ == "__main__":
    sys.exit(main())