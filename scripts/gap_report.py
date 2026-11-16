#!/usr/bin/env python3
"""
scripts/gap_report.py - summarise one extraction run.

    scripts/gap_report.py OUT_DIR

Reads what scripts/extract.py left in OUT_DIR and writes:

    OUT_DIR/GAPS.md       the inventory, for the team
    docs/gaps/<scope>.md  the published copy (direct runs; extract.py gates its own)

TRUST RULE. Every figure comes from an exit code (run.tsv), a file on disk (the
llbc, the generated Lean), the llbc's own `has_errors` flag, or the generated Lean
itself (`sorry`, `axiom`). The tools' logs are never read.

extract.py imports this module for the verdict, so it is defined once, here.
"""

import contextlib
import json
import re
import shutil
import signal
import sys
from collections import defaultdict
from enum import StrEnum
from pathlib import Path


class Verdict(StrEnum):
    """Outcome of one target, as printed in GAPS.md."""

    CLEAN = "clean"  # Lean emitted, both tools exit 0, no sorry
    TOOL_ERRORS = "tool-errors"  # Lean emitted, no sorry, a tool reported errors
    SORRY = "sorry"  # Lean emitted, some of it `sorry`
    ABORTED = "aborted"  # a tool crashed; its output may be truncated
    NO_LEAN = "no-lean"  # Aeneas produced nothing
    NO_LLBC = "no-llbc"  # Charon produced nothing
    NOT_RUN = "not-run"  # filtered out by --only
    SKIPPED = "skip"  # written as skip:<scope status>

    @classmethod
    def skipped(cls, status: str) -> str:
        return f"{cls.SKIPPED}:{status or 'unset'}"


# No usable model came out: not synced, and fails --strict.
HARD_BLOCKERS = frozenset({Verdict.NO_LLBC, Verdict.NO_LEAN, Verdict.SORRY, Verdict.ABORTED})

VERDICT_HELP = {
    Verdict.CLEAN: "Lean emitted, both tools exit 0, no `sorry`",
    Verdict.TOOL_ERRORS: "Lean emitted, no `sorry`, a tool exited 1 or Charon flagged "
    "errors in the llbc",
    Verdict.SORRY: "Lean emitted, some of it `sorry`",
    Verdict.ABORTED: "a tool crashed (signal or any other non-zero exit)",
    Verdict.NO_LEAN: "Aeneas produced nothing",
    Verdict.NO_LLBC: "Charon produced nothing",
    Verdict.NOT_RUN: "filtered out by --only",
    Verdict.SKIPPED: "not attempted, shown as skip:<status from the scope file>",
}

# Exit 1 = Aeneas finished with errors; Charon exits 0 on its errors and sets `has_errors`.
# Any other non-zero exit blocks: Aeneas 2 = uncaught exception, Charon 101 = build failed.
ERROR_EXIT = 1

ROOT = Path(__file__).resolve().parent.parent
POST_PATCHES = "patches/post"  # <scope>/*.patch, under the repo root
TARGETS_LINE = re.compile(r"^Targets: (.+)$", re.MULTILINE)

# The files Aeneas generates, in reading order. extract.py syncs these.
GENERATED = (
    "Types.lean",
    "Funs.lean",
    "TypesExternal_Template.lean",
    "FunsExternal_Template.lean",
)

# Handover files, written with a header row and read by name.
TSV_COLUMNS = {
    "targets.tsv": ["status", "repo", "crate", "name", "dest"],
    "proves.tsv": ["name", "theorem", "item"],
    "run.tsv": ["name", "charon_rc", "charon_secs", "aeneas_rc", "aeneas_secs"],
    "patches.tsv": ["side", "name", "patch", "gap"],  # side: pre (name=repo) | post
    "scope.tsv": ["name", "path", "description"],
}

FLAT = str.maketrans({"\t": " ", "\n": " ", "\r": " "})

# Generated Lean. Comments go first, so a doc comment cannot fake a `sorry` or axiom.
LEAN_COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)
SORRY = re.compile(r"\bsorry\b")
# Unanchored: catches indented axioms, modifiers and attributes on the same line, and
# a name Aeneas wrapped onto the next line. `axiom` is a reserved word in Lean.
AXIOM = re.compile(r"(?<![\w.])axiom\s+([^\s:({\[]+)")


def parse_rc(rc):
    """An exit code as an int, or None if the tool never ran."""
    try:
        return int(rc)
    except (TypeError, ValueError):
        return None


def describe_rc(rc) -> str:
    """Human form of an exit code."""
    rc = parse_rc(rc)
    if rc is None:
        return "not run"
    if rc >= 0:
        return f"exit {rc}"
    try:
        nm = signal.Signals(-rc).name
    except ValueError:
        nm = "unknown"
    hint = " - likely stack overflow" if -rc in (signal.SIGSEGV, signal.SIGBUS) else ""
    return f"killed by {nm}{hint}"


def tool_cell(rc, flagged=False) -> str:
    """One tool's outcome in the run table.

    `flagged` is Charon's llbc `has_errors`: True, False, or None when unreadable.
    """
    if rc is None:
        return "not run"
    if rc not in (0, ERROR_EXIT):
        return describe_rc(rc)
    if rc == ERROR_EXIT or flagged is True:
        return "errors"
    return "errors?" if flagged is None else "ok"


def post_patches(root: Path, scope: str) -> list[tuple[str, Path]]:
    """(target, patch) per `Targets:` entry, in patch-name order."""
    pairs = []
    for p in sorted((root / POST_PATCHES / scope).glob("*.patch")):
        lines = TARGETS_LINE.findall(p.read_text())
        if len(lines) != 1:
            sys.exit(f"{p.relative_to(root)}: expected one `Targets:` line, found {len(lines)}")
        pairs += [(t.strip(), p) for t in lines[0].split(",")]
    return pairs


def write_tsv(out: Path, name: str, rows):
    cols = TSV_COLUMNS[name]
    lines = ["\t".join(cols)]
    lines += ["\t".join(str(r.get(c, "")).translate(FLAT) for c in cols) for r in rows]
    (out / name).write_text("\n".join(lines) + "\n")


def read_tsv(out: Path, name: str):
    path = out / name
    if not path.exists():
        return []
    rows = [ln.split("\t") for ln in path.read_text().splitlines() if ln]
    cols = TSV_COLUMNS[name]
    if rows and rows[0] == cols:
        rows = rows[1:]
    return [dict(zip(cols, r, strict=True)) for r in rows]


def scan_target(out: Path, target: dict, run: dict, patches=()) -> dict:
    """Everything the report knows about one target. `patches`: its post-patch rows."""
    status, name = target["status"], target["name"]
    ran = status == "extracting" and run.get("charon_rc", Verdict.NOT_RUN) != Verdict.NOT_RUN
    base = out if ran else out / "did-not-run"  # no artefacts this pass; ignore old ones
    llbc, dest = base / f"{name}.llbc", base / name

    lean = sorted(dest.glob("*.lean")) if dest.is_dir() else []
    n_sorry, axioms = 0, set()
    for f in lean:
        code = LEAN_COMMENT.sub("", f.read_text(errors="replace"))
        if not f.name.endswith("External_Template.lean"):
            n_sorry += len(SORRY.findall(code))
        axioms |= {(a, f.name) for a in AXIOM.findall(code)}

    rcs = {"Charon": parse_rc(run.get("charon_rc")), "Aeneas": parse_rc(run.get("aeneas_rc"))}
    crashed = [f"{t} {describe_rc(rc)}" for t, rc in rcs.items() if rc not in (None, 0, ERROR_EXIT)]
    errored = [t for t, rc in rcs.items() if rc == ERROR_EXIT]

    # Charon can exit 0 and still record errors in the llbc it writes. None = unknown
    # (unreadable, or no such field after a Charon upgrade): treated as flagged below,
    # so a lost check shows up as `tool-errors` rather than passing as `clean`.
    # Broad catch on purpose: the fallback fails closed, and one bad llbc (e.g. a
    # RecursionError on deep nesting) must not take down the whole report.
    llbc_errors = None
    if llbc.exists():
        with contextlib.suppress(Exception):
            flag = json.loads(llbc.read_bytes()).get("has_errors")
            llbc_errors = flag if isinstance(flag, bool) else None

    if status != "extracting":
        verdict = Verdict.skipped(status)
    elif not ran:
        verdict = Verdict.NOT_RUN
    elif not llbc.exists():
        verdict = Verdict.NO_LLBC
    elif not lean:
        verdict = Verdict.NO_LEAN
    elif crashed:  # ahead of the Lean: a truncated model can look complete
        verdict = Verdict.ABORTED
    elif n_sorry:
        verdict = Verdict.SORRY
    elif errored or llbc_errors is not False:
        verdict = Verdict.TOOL_ERRORS
    else:
        verdict = Verdict.CLEAN

    # Paths only, never read. Aeneas' log is an earlier run's when there is no llbc.
    logs = [p for p, fresh in ((base / f"charon-{name}.log", ran),
                               (base / f"aeneas-{name}.log", llbc.exists()))
            if fresh and p.exists()]

    return {
        "status": status,
        "verdict": verdict,
        # Without an llbc the verdict already says so; the flag only matters with one.
        "charon": tool_cell(rcs["Charon"], llbc_errors if llbc.exists() else False),
        "aeneas": tool_cell(rcs["Aeneas"]),
        "lean_files": [f.name for f in lean],
        "n_sorry": n_sorry,
        "axioms": sorted(axioms),
        "crashed": crashed,
        "patched": [r["patch"] for r in patches],
        "logs": logs,
    }


def format_target(rec: dict) -> str:
    """One console line for a target."""
    v = rec["verdict"]  # extract.py appends the exit codes when they are non-zero
    if v in HARD_BLOCKERS:
        extra = f" ({rec['n_sorry']} sorry)" if rec["n_sorry"] else ""
        return f"FAIL {v}: {VERDICT_HELP[v]}{extra}"
    return f"{v}: {len(rec['lean_files'])} Lean file(s)"


def publish(out: Path, root: Path, scope_name: str) -> Path:
    """Copy this run's inventory to docs/gaps/<scope>.md."""
    dst = root / "docs" / "gaps" / f"{scope_name}.md"
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(out / "GAPS.md", dst)
    print(f"==> published {dst}")
    return dst


def main(out_dir=None, records=None) -> int:
    """Render the report. `records` skips a re-scan when extract.py already did one."""
    direct = out_dir is None
    if direct and len(sys.argv) != 2:
        sys.exit("usage: gap_report.py OUT_DIR")
    out = Path(out_dir or sys.argv[1]).resolve()
    if not (out / "targets.tsv").exists():
        sys.exit(f"{out}: not an extraction directory (no targets.tsv)")

    targets = read_tsv(out, "targets.tsv")
    proves = read_tsv(out, "proves.tsv")
    runs = {r["name"]: r for r in read_tsv(out, "run.tsv")}
    scope = (read_tsv(out, "scope.tsv") or [{}])[0]
    scope_name = scope.get("name", out.name)
    pre, post = [], defaultdict(list)
    for r in read_tsv(out, "patches.tsv"):
        (pre if r["side"] == "pre" else post[r["name"]]).append(r)

    records = dict(records or {})
    for t in targets:
        n = t["name"]
        records.setdefault(n, scan_target(out, t, runs.get(n, {}), post.get(n, ())))
    recs = {t["name"]: records[t["name"]] for t in targets}  # scope-file order

    L = []
    w = L.append
    w(f"# Translation outcome: {scope_name}")
    w("")
    w("Generated by `scripts/gap_report.py` from a `scripts/extract.py` run"
      + (f" of `{scope['path']}`." if scope.get("path") else "."))
    w("Built from exit codes and generated files only; the tool logs are not read.")
    w("For what failed and why, open the logs listed in section 4.")
    w("")

    w("## 1. Run summary")
    w("")
    w("`verdict`: " + "; ".join(f"`{v}` = {h}" for v, h in VERDICT_HELP.items()) + ".")
    w("")
    w("`Charon`, `Aeneas`: `ok` = exit 0; `errors` = exit 1 or Charon's llbc `has_errors`;")
    w("`errors?` = flag unreadable; `not run` = no exit code; otherwise the exit code or signal.")
    w("")
    w("`sorry` and axioms are occurrences detected in the post-patched Lean, comments")
    w("excluded; `sorry` is not counted in `*External_Template.lean`. `Post-patches` is")
    w("the number applied to the target's Lean (listed in section 5).")
    w("")
    w("| Target | Charon | Aeneas | sorry | Axioms | Post-patches | Verdict |")
    w("| --- | --- | --- | ---: | ---: | ---: | --- |")
    for n, r in recs.items():
        w(f"| `{n}` | {r['charon']} | {r['aeneas']} | {r['n_sorry']} | "
          f"{len(r['axioms'])} | {len(r['patched'])} | {r['verdict']} |")
    w("")
    blocked = [n for n, r in recs.items() if r["verdict"] in HARD_BLOCKERS]
    if blocked:
        w("**Hard blockers (no usable model): " + ", ".join(f"`{n}`" for n in blocked) + "**")
        w("")

    w("## 2. Theorem coverage")
    w("")
    w("A theorem is in play only if its target has a usable model and the item it")
    w("names was translated - the second half is not checked here.")
    w("")
    w("| Theorem | Target | Verdict | Item |")
    w("| --- | --- | --- | --- |")
    for p in proves:
        v = recs.get(p["name"], {}).get("verdict", "?")
        w(f"| {p['theorem']} | `{p['name']}` | {v} | {p['item']} |")
    mapped = {p["name"] for p in proves}
    unmapped = [n for n, r in recs.items() if r["status"] == "extracting" and n not in mapped]
    if unmapped:
        w("")
        w("No `proves` mapping yet: " + ", ".join(f"`{n}`" for n in unmapped) + ".")
    w("")

    w("## 3. Trusted surface")
    w("")
    w("Every `axiom` in the generated Lean: assumed, not proved. Template axioms are")
    w("the external boundary; an axiom in `Funs.lean` or `Types.lean` is worth a look.")
    w("")
    users = defaultdict(set)
    for n, r in recs.items():
        for a, f in r["axioms"]:
            users[(a, f)].add(n)
    with_lean = {n for n, r in recs.items() if r["lean_files"]}

    def names(ns):
        return ", ".join(f"`{n}`" for n in sorted(ns))

    if users:
        w(f"`all` = every target with Lean: {names(with_lean)}.")
        w("")
    for (a, f), ns in sorted(users.items()):
        rest = with_lean - ns  # the shorter side is printed
        by = names(ns) if len(rest) >= len(ns) else "all" + (f" but {names(rest)}" if rest else "")
        w(f"- `{a}` ({f}) - needed by {by}")
    if users:
        w("")
        w(f"**Total: {len(users)} axiom(s).**")
    else:
        w("_None emitted._")
    w("")

    w("## 4. Where to look")
    w("")
    look = [(n, r) for n, r in recs.items()
            if r["verdict"] != Verdict.CLEAN and r["verdict"] != Verdict.NOT_RUN
            and not r["verdict"].startswith(Verdict.SKIPPED)]
    for n, r in look:
        logs = ", ".join(f"`{p.name}`" for p in r["logs"]) or "no log"
        why = "; ".join([r["verdict"], *r["crashed"]])
        w(f"- `{n}` ({why}): {logs}")
    if not look:
        w("_Nothing: every target that ran is clean._")
    w("")

    w("## 5. Patches")
    w("")
    w("Pre-patches change the source before Charon. Post-patches change the generated")
    w("Lean before it is scanned.")
    w("")
    for r in pre:
        w(f"- pre `{r['name']}`: `{r['patch']}` fixes {r['gap']}")
    by_patch = defaultdict(list)
    for n, rows in post.items():
        for r in rows:
            by_patch[(r["patch"], r["gap"])].append(f"`{n}`")
    for (patch, gap), ns in by_patch.items():
        w(f"- post {', '.join(ns)}: `{patch}` patches `{gap}`")
    # extract.py applies a post-patch only when its target runs: report the rest.
    applied = {(n, r["patch"]) for n, rows in post.items() for r in rows}
    inert = [(t, p) for t, p in post_patches(ROOT, scope_name) if (t, p.name) not in applied]
    for t, p in inert:
        v = recs.get(t, {}).get("verdict", "no such target")
        w(f"- post `{t}`: `{p.name}` **not applied** - target is `{v}`")
    if not (pre or post or inert):
        w("_None._")
    w("")

    (out / "GAPS.md").write_text("\n".join(L) + "\n")
    print(
        f"==> report written [{scope_name}]: {len(recs)} target(s), "
        f"{len(users)} axiom(s), {len(blocked)} hard blocker(s)"
        + (f", {len(inert)} post-patch(es) NOT APPLIED" if inert else "")
    )
    if direct:
        publish(out, ROOT, scope_name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
