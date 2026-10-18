#!/usr/bin/env python3
"""
scripts/gap_diff.py - what a change does to the gap reports, as Markdown.

    scripts/gap_diff.py BASE_DIR HEAD_DIR [--run-url URL] [--max-diff CHARS]

BASE_DIR and HEAD_DIR each hold one extraction's docs/gaps/*.md and, optionally, a COMMIT
file with the commit they were produced from. For every report it prints:

  - a per-target table: verdict and each count before -> after, flagged better / worse;
  - the report's `**Total: ...**` and `**Hard blockers: ...**` lines, before -> after;
  - the full unified diff, collapsed, cut at --max-diff characters.

The summary table is found by its header (first column `Target`), and columns are matched
by name, so a base and a head written by different gap_report.py versions still compare
on the columns they share. A missing directory (that side's extraction failed) is
reported, not fatal.
"""

import argparse
import difflib
import re
from pathlib import Path

ROW = re.compile(r"^\|(.*)\|\s*$")
TOTAL = re.compile(r"^\*\*Total: (.+?)\.?\*\*\s*$")
BLOCKERS = re.compile(r"^\*\*Hard blockers: (.*)\*\*\s*$")
NUMBER = re.compile(r"^-?\d+$")

# Higher is further along. Old and new gap_report.py names side by side.
RANK = {"skip": -1, "not-run": 0, "no-llbc": 0, "aborted": 1, "no-lean": 1,
        "stub": 2, "sorry": 2, "partial": 3, "tool-errors": 3, "clean": 4}
VERDICT_COLUMNS = ("Verdict", "Status")


def cells(line: str) -> list[str] | None:
    m = ROW.match(line)
    return [c.strip() for c in m[1].split("|")] if m else None


def summary_table(text: str) -> tuple[list[str], dict[str, dict[str, str]]]:
    """(columns, {target: {column: value}}) of the first table whose header starts `Target`."""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        head = cells(line)
        if not head or head[0] != "Target" or i + 1 >= len(lines) or "---" not in lines[i + 1]:
            continue
        rows = {}
        for body in lines[i + 2:]:
            row = cells(body)
            if row is None:
                break
            rows[row[0].strip("`")] = dict(zip(head, row, strict=True))
        return head, rows
    return [], {}


def totals(text: str) -> dict[str, str]:
    """{'error(s)': '96', 'external item(s)': '305', 'Hard blockers': '10'}."""
    out = {}
    for line in text.splitlines():
        if m := TOTAL.match(line):
            count, _, what = m[1].partition(" ")
            out[what] = count
        elif m := BLOCKERS.match(line):
            out["Hard blockers"] = str(len([t for t in m[1].split(",") if t.strip()]))
    return out


def change(old: str | None, new: str | None) -> str:
    if old == new:
        return old or ""
    if old is None:
        return f"{new} (new)"
    if new is None:
        return f"~~{old}~~"
    if NUMBER.match(old) and NUMBER.match(new):
        d = int(new) - int(old)
        return f"{old} → **{new}** ({d:+d})"
    return f"{old} → **{new}**"


def verdict_of(row: dict[str, str] | None) -> str | None:
    if row is None:
        return None
    return next((row[c] for c in VERDICT_COLUMNS if c in row), None)


def trend(old: str | None, new: str | None) -> int:
    """+1 better, -1 worse, 0 same or not comparable."""
    if old is None or new is None or old == new:
        return 0
    a, b = RANK.get(old), RANK.get(new)
    if a is None or b is None:
        return 0
    return (b > a) - (b < a)


def compare(name: str, old_text: str, new_text: str, max_diff: int) -> tuple[list[str], int, int]:
    out = [f"### `{name}`", ""]
    old_cols, old_rows = summary_table(old_text)
    new_cols, new_rows = summary_table(new_text)
    shared = [c for c in new_cols if c in old_cols and c != "Target"]
    better = worse = 0
    if new_cols:
        cols = ["Target", "", *shared]
        out += ["| " + " | ".join(cols) + " |", "|" + "---|" * len(cols)]
        for target in [*new_rows, *[t for t in old_rows if t not in new_rows]]:
            o, n = old_rows.get(target), new_rows.get(target)
            t = trend(verdict_of(o), verdict_of(n))
            better += t > 0
            worse += t < 0
            flag = {1: "🟢 better", -1: "🔴 worse"}.get(t, "")
            if o is None:
                flag = "🆕 new"
            elif n is None:
                flag = "removed"
            vals = [change(o and o.get(c), n and n.get(c)) for c in shared]
            out.append(f"| `{target}` | {flag} | " + " | ".join(vals) + " |")
        out.append("")
    else:
        out += ["_No per-target table found in this report._", ""]

    ot, nt = totals(old_text), totals(new_text)
    moved = [f"{k}: {change(ot.get(k), nt.get(k))}" for k in nt if ot.get(k) != nt.get(k)]
    if moved:
        out += ["Totals - " + "; ".join(moved), ""]

    diff = "".join(difflib.unified_diff(old_text.splitlines(keepends=True),
                                        new_text.splitlines(keepends=True),
                                        f"base/{name}", f"head/{name}", n=1))
    if diff:
        cut = len(diff) > max_diff
        body = diff[:max_diff].replace("```", "` ` `")
        out += ["<details><summary>Full diff" + (" (truncated)" if cut else "") + "</summary>",
                "", "```diff", body.rstrip("\n"), "```", "", "</details>", ""]
    return out, better, worse


def commit(d: Path) -> str:
    f = d / "COMMIT"
    return f.read_text().strip()[:12] if f.is_file() else "?"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("base", type=Path)
    ap.add_argument("head", type=Path)
    ap.add_argument("--run-url", default="")
    ap.add_argument("--max-diff", type=int, default=12000,
                    help="characters of raw diff per report (PR comments cap at 65536)")
    args = ap.parse_args()

    out = ["## Extraction: this PR vs its base", ""]
    link = (
        f" [Workflow run, with both sides' full reports]({args.run_url})."
        if args.run_url
        else ""
    )
    missing = [s for s, d in (("base", args.base), ("head", args.head)) if not d.is_dir()]
    if missing:
        out.append(f"⚠️ The {' and '.join(missing)} extraction produced no reports, so there "
                   f"is nothing to compare.{link}")
        print("\n".join(out))
        return 0

    out += [(f"Base `{commit(args.base)}` (the master commit this PR merges into) → head "
             f"`{commit(args.head)}` (this PR merged into it).{link}"), ""]
    names = sorted({p.name for d in (args.base, args.head) for p in d.glob("*.md")})
    sections, better, worse, same = [], 0, 0, []
    for name in names:
        o, n = args.base / name, args.head / name
        old_text = o.read_text() if o.is_file() else ""
        new_text = n.read_text() if n.is_file() else ""
        if old_text == new_text:
            same.append(f"`{name}`")
            continue
        lines, b, w = compare(name, old_text, new_text, args.max_diff)
        sections += lines
        better, worse = better + b, worse + w

    if sections:
        out += [f"**{better} target(s) better, {worse} worse** (by verdict)."
                + (f" Unchanged: {', '.join(same)}." if same else ""), "", *sections]
    else:
        out.append("No change to any gap report.")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
