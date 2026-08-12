#!/usr/bin/env python3
"""
Turn an extraction run into the team's (internal) gap inventory.

    Usage: scripts/gap_report.py OUT_DIR

Reads what scripts/extract.py left in OUT_DIR (scope.tsv, targets.tsv,
proves.tsv, run.tsv, charon-*.log, aeneas-*.log, <target>/*.lean) and writes:

    OUT_DIR/GAPS.md      the internal inventory
    OUT_DIR/summary.tsv  one row per target, stable and diffable

OUT_DIR is one scope's output (extract.py writes OUT_ROOT/<scope>/), so a
report covers exactly one scope.

This script is runnable on its own against a finished run.
"""

import re
import sys
from collections import Counter, defaultdict
from enum import StrEnum
from pathlib import Path


# Shared vocabulary. extract.py imports all of this rather than restating it.
class Verdict(StrEnum):
    """Outcome of one target. The value is what lands in summary.tsv."""

    CLEAN = "clean"  # Lean emitted, no errors
    PARTIAL = "partial"  # Lean emitted, with holes
    STUB = "stub"  # files emitted, every definition is a sorry
    NO_LEAN = "no-lean"  # Aeneas produced nothing
    NO_LLBC = "no-llbc"  # Charon produced nothing
    NOT_RUN = "not-run"  # filtered out by --only
    SKIPPED = "skip"  # written as skip:<status from the scope file>

    @classmethod
    def skipped(cls, status: str) -> str:
        return f"{cls.SKIPPED}:{status or 'unset'}"


# No usable model came out. extract.py imports this for --strict.
HARD_BLOCKERS = frozenset({Verdict.NO_LLBC, Verdict.NO_LEAN, Verdict.STUB})

# One line each, for the report legend; keeps the prose in step with the enum.
VERDICT_HELP = {
    Verdict.CLEAN: "Lean emitted, no errors",
    Verdict.PARTIAL: "Lean emitted, with holes",
    Verdict.STUB: "files emitted, every definition is a `sorry`",
    Verdict.NO_LEAN: "Aeneas produced nothing",
    Verdict.NO_LLBC: "Charon produced nothing",
    Verdict.NOT_RUN: "filtered out by --only",
}

# The files Aeneas generates.
GENERATED = (
    "Types.lean",
    "Funs.lean",
    "TypesExternal_Template.lean",
    "FunsExternal_Template.lean",
)

# Handover files between extract.py and this script.
TSV_COLUMNS = {
    # One row: which scope file produced this output dir.
    "scope.tsv": ["name", "path", "description"],
    "targets.tsv": ["status", "repo", "crate", "name", "dest"],
    "proves.tsv": ["name", "theorem", "item"],
    "run.tsv": ["name", "charon_rc", "charon_secs", "aeneas_rc", "aeneas_secs"],
    "summary.tsv": [
        "name",
        "status",
        "llbc_bytes",
        "lean_files",
        "defs",
        "sorry_defs",
        "charon_errors",
        "aeneas_errors",
        "skipped_bodies",
        "axioms",
        "ax_chosen",
        "ax_unclassified",
        "verdict",
    ],
}

ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")

# Charon reports rustc-style. The optional bracket is the error code.
CHARON_ERR = re.compile(r"^error(\[[A-Z0-9]+\])?:")

# Aeneas logs that say which *functions* have no model.
IGNORED_BODY = re.compile(r"Ignoring the body of '([^']+)'")

# A template line is `axiom <path>` or `axiom <path> : <type>`.
AXIOM_NAME = re.compile(r"^axiom\s+([A-Za-z0-9_.]+)")


def opaque_patterns(args_file: Path):
    """The --opaque patterns extract.py passed to Charon for one target.

    Read back out of the per-target argument file, not the scope file, so the
    report classifies against the flags the run actually used.
    """
    if not args_file.exists():
        return []
    lines = args_file.read_text().splitlines()
    return [
        lines[i + 1]
        for i, ln in enumerate(lines)
        if ln == "--opaque" and i + 1 < len(lines)
    ]


def charon_pattern_to_regex(pat: str) -> re.Pattern:
    """Translate a Charon name pattern into a matcher for an Aeneas axiom name.

    Charon uses '::' and '_' as a segment wildcard; Aeneas writes the same paths
    with '.', so separators and wildcards both need translating.

    Two approximations, both erring towards "chosen" (7a), which is the bucket a
    reviewer reads line by line - so a misclassification surfaces:
      - trailing '_' matches any depth, not one segment
      - leading 'crate' matches any first segment (the scope file says "crate",
        Aeneas emits the real crate name, and the mapping is not recoverable here)
    """
    segs = pat.split("::")
    parts = []
    for i, s in enumerate(segs):
        parts.append(
            r"[^.]+" if (s == "_" or (i == 0 and s == "crate")) else re.escape(s)
        )
    if segs[-1] == "_":
        parts[-1] = r".*"
    return re.compile(r"^" + r"\.".join(parts) + r"(\.|$)")


def read_log(path: Path):
    """Decode a tool log into lines, tolerating everything the tools emit."""
    if not path.exists():
        return []
    txt = path.read_bytes().decode("utf-8", errors="replace").replace("\x00", "")
    return re.split(r"[\r\n]+", ANSI.sub("", txt))


def error_kind(msg: str) -> str:
    """Collapse an Aeneas error to its class, without destroying identifiers.

    A quoted name is the instance, not the kind; everything after the first colon
    is instance detail. Digits are left alone, so curve25519 stays curve25519.
    """
    m = re.sub(r"'[^']*'", "'…'", msg.strip())
    return m.split(":")[0].strip()


# A top-level declaration, optionally preceded by attributes and modifiers.
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|divergent)\s+)*"
    r"(def|theorem|abbrev|instance|inductive|structure|axiom)\s+"
    r"([A-Za-z0-9_.\u00ab\u00bb']+)",
    re.M,
)

# Aeneas writes an untranslatable body as a standalone `sorry` line, or `:= sorry`.
SORRY = re.compile(r"^[ \t]*sorry[ \t]*$|:=[ \t]*sorry\b", re.M)


def count_defs(txt: str):
    """Return (n_defs, defs containing a sorry, extra sorry lines).

    Blocks run declaration-to-declaration, not doc-comment-to-doc-comment:
    consecutive defs without a `/--` header would merge, undercounting defs and
    misattributing sorries.
    """
    marks = [(m.start(), m.group(1), m.group(2)) for m in DECL.finditer(txt)]
    n_defs, names, total = 0, [], len(SORRY.findall(txt))
    for i, (pos, kind, name) in enumerate(marks):
        if kind != "def":
            continue
        n_defs += 1
        end = marks[i + 1][0] if i + 1 < len(marks) else len(txt)
        if SORRY.search(txt[pos:end]):
            names.append(name)
    # Sorries beyond one per stub def are unfilled fields of a trait instance.
    return n_defs, names, max(0, total - len(names))


def write_tsv(out: Path, name: str, rows):
    """Write a handover TSV with its header row."""
    cols = TSV_COLUMNS[name]
    lines = ["\t".join(cols)]
    lines += ["\t".join(str(r.get(c, "")) for c in cols) for r in rows]
    (out / name).write_text("\n".join(lines) + "\n")


def read_tsv(out: Path, name: str):
    """Read a handover TSV as dicts, tolerating a legacy headerless file."""
    path = out / name
    if not path.exists():
        return []
    rows = [ln.split("\t") for ln in path.read_text().splitlines() if ln]
    cols = TSV_COLUMNS[name]
    if rows and rows[0] == cols:
        rows = rows[1:]
    return [dict(zip(cols, r)) for r in rows]


def scan_target(out: Path, target: dict, run: dict) -> dict:
    """Everything the report knows about one target.

    Split out of main() so extract.py can call it immediately after each target
    runs and print a structured line.
    """
    status, repo, crate, name = (target[k] for k in ("status", "repo", "crate", "name"))
    llbc = out / f"{name}.llbc"
    dest = out / name

    # The filesystem, not the exit code, is the ground truth for success.
    lean_files = sorted(p.name for p in dest.glob("*.lean")) if dest.is_dir() else []

    charon_lines = read_log(out / f"charon-{name}.log")
    charon_errors = [ln for ln in charon_lines if CHARON_ERR.match(ln)]

    # Catch all Aeneas [Error] fragments written on one physical line
    aeneas_msgs = []
    for ln in read_log(out / f"aeneas-{name}.log"):
        for part in ln.split("[Error]")[1:]:
            part = part.strip()
            if part:
                aeneas_msgs.append(part)

    skipped_bodies = sorted(
        {m.group(1) for msg in aeneas_msgs for m in [IGNORED_BODY.search(msg)] if m}
    )

    # *External_Template.lean is where Aeneas names everything it couldn't translate
    axioms = []
    for tpl in sorted(dest.glob("*External_Template.lean")) if dest.is_dir() else []:
        for ln in read_log(tpl):
            if ln.startswith("axiom "):
                axioms.append(ln.strip())

    # Split the trusted surface by WHY the item is external:
    #   chosen       - matches an --opaque pattern, i.e. a deliberate boundary
    #   unclassified - everything else (Aeneas gap, or no body available)
    rxs = [
        charon_pattern_to_regex(p)
        for p in opaque_patterns(out / "args" / f"{name}.txt")
    ]
    ax_chosen, ax_other = [], []
    for a in sorted(set(axioms)):
        m = AXIOM_NAME.match(a)
        item = m.group(1) if m else ""
        (ax_chosen if any(r.match(item) for r in rxs) else ax_other).append(a)

    n_defs, sorry_names, bare_sorry = 0, [], 0
    for f in (sorted(dest.glob("*.lean")) if dest.is_dir() else []):
        if f.name.endswith("External_Template.lean"):
            continue
        d, s_names, bare = count_defs(f.read_text(errors="replace"))
        n_defs += d
        sorry_names += s_names
        bare_sorry += bare

    if status != "extracting":
        verdict = Verdict.skipped(status)
    elif run.get("charon_rc") == Verdict.NOT_RUN:
        verdict = Verdict.NOT_RUN
    elif not llbc.exists():
        verdict = Verdict.NO_LLBC
    elif not lean_files:
        verdict = Verdict.NO_LEAN
    elif n_defs and len(sorry_names) == n_defs:
        verdict = Verdict.STUB
    elif aeneas_msgs or charon_errors:
        verdict = Verdict.PARTIAL
    else:
        verdict = Verdict.CLEAN

    return dict(
        status=status,
        repo=repo,
        crate=crate,
        verdict=verdict,
        llbc_bytes=llbc.stat().st_size if llbc.exists() else 0,
        lean_files=lean_files,
        n_defs=n_defs,
        sorry_names=sorted(sorry_names),
        bare_sorry=bare_sorry,
        charon_errors=charon_errors,
        aeneas_msgs=aeneas_msgs,
        skipped_bodies=skipped_bodies,
        axioms=sorted(set(axioms)),
        ax_chosen=ax_chosen,
        ax_other=ax_other,
        charon_secs=run.get("charon_secs", "0"),
        aeneas_secs=run.get("aeneas_secs", "0"),
    )


def format_target(rec: dict) -> str:
    """One console line for a target, from the same counts the report uses."""
    v = rec["verdict"]
    if v in HARD_BLOCKERS:
        return f"FAIL {v}: {VERDICT_HELP.get(v, '')}"
    n, stubs = len(rec["lean_files"]), len(rec["sorry_names"])
    detail = f"{n} Lean file(s)"
    if rec["n_defs"]:
        detail += f", {rec['n_defs'] - stubs}/{rec['n_defs']} defs with bodies"
    return f"{v}: {detail}"


def main(out_dir=None, records=None) -> int:
    """Render the report. `records` skips a re-scan when the pipeline already did one."""
    out = Path(out_dir or sys.argv[1]).resolve()

    meta = read_tsv(out, "scope.tsv")
    targets = read_tsv(out, "targets.tsv")
    proves = read_tsv(out, "proves.tsv")
    runs = {r["name"]: r for r in read_tsv(out, "run.tsv")}

    # extract.py writes to OUT_ROOT/<scope>/, so the directory name is the scope
    # name - the fallback for an output dir made by hand or before scope.tsv.
    scope_name = meta[0]["name"] if meta else out.name

    # Fill in anything the caller did not scan (skipped and not-run targets),
    # and order by the scope file so the inventory is complete however invoked.
    records = dict(records or {})
    for t in targets:
        records.setdefault(t["name"], scan_target(out, t, runs.get(t["name"], {})))
    by_target = {t["name"]: records[t["name"]] for t in targets}

    # ---- summary.tsv --------------------------------------------------------
    # The file CI can diff to catch a regression (docs/m0.md Step 6). No scope
    # column: one output dir is one scope.
    write_tsv(
        out,
        "summary.tsv",
        [
            dict(
                name=name,
                status=t["status"],
                llbc_bytes=t["llbc_bytes"],
                lean_files=len(t["lean_files"]),
                defs=t["n_defs"],
                sorry_defs=len(t["sorry_names"]),
                charon_errors=len(t["charon_errors"]),
                aeneas_errors=len(t["aeneas_msgs"]),
                skipped_bodies=len(t["skipped_bodies"]),
                axioms=len(t["axioms"]),
                ax_chosen=len(t["ax_chosen"]),
                ax_unclassified=len(t["ax_other"]),
                verdict=t["verdict"],
            )
            for name, t in by_target.items()
        ],
    )

    # ---- GAPS.md ------------------------------------------------------------
    L = []
    w = L.append

    w(f"# Gaps - scope `{scope_name}`")
    w("")
    w("Generated by `scripts/gap_report.py`; classification in `docs/m0.md`.")
    w("")

    w("## 1. Run summary")
    w("")
    # Legend generated from the enum so it cannot drift from the verdicts used.
    w("Verdicts: " + "; ".join(f"`{v}` = {h}" for v, h in VERDICT_HELP.items()) + ".")
    w(
        "Hard blockers (no usable model): "
        + ", ".join(f"`{v}`" for v in sorted(HARD_BLOCKERS))
        + "."
    )
    w("A `sorry` body is a name with no model, so real coverage is `defs - sorry`.")
    w("")
    w(
        "| Target | llbc | Lean files | defs | sorry | Charon err | Aeneas err | Skipped fns | Axioms | Verdict |"
    )
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    for name, t in by_target.items():
        size = f"{t['llbc_bytes']/1e6:.1f}M" if t["llbc_bytes"] else "-"
        w(
            "| `{}` | {} | {} | {} | {} | {} | {} | {} | {} | {} |".format(
                name,
                size,
                len(t["lean_files"]),
                t["n_defs"],
                len(t["sorry_names"]),
                len(t["charon_errors"]),
                len(t["aeneas_msgs"]),
                len(t["skipped_bodies"]),
                len(t["axioms"]),
                t["verdict"],
            )
        )
    w("")

    blocked = [n for n, t in by_target.items() if t["verdict"] in HARD_BLOCKERS]
    if blocked:
        w("**No usable model: " + ", ".join(f"`{n}`" for n in blocked) + "** - every")
        w("theorem they claim is unreachable. Known causes in `docs/issues/`: the")
        w("Aeneas opaque-ADT construction crash (`include` the plain-data ADT) and the")
        w("Charon `.cloned()` trait-clause mismatch (fatal on the llbc).")
        w("")

    w("## 2. Theorem coverage")
    w("")
    w("| Theorem | Target | Verdict | Item |")
    w("| --- | --- | --- | --- |")
    for pr in proves:
        name, theorem, item = pr["name"], pr["theorem"], pr["item"]
        v = by_target.get(name, {}).get("verdict", "?")
        w(f"| {theorem} | `{name}` | {v} | {item} |")
    w("")

    unmapped = [
        n
        for n, t in by_target.items()
        if t["status"] == "extracting" and not any(p["name"] == n for p in proves)
    ]
    if unmapped:
        w("No `proves` mapping yet: " + ", ".join(f"`{n}`" for n in unmapped) + ".")
        w("")

    w("## 3. Functions with no model")
    w("")
    w("Names that exist with no definition. `skipped` = body dropped after an error,")
    w("`stub` = emitted as `sorry`.")
    w("")
    any_skipped = False
    for name, t in by_target.items():
        if not (t["skipped_bodies"] or t["sorry_names"]):
            continue
        any_skipped = True
        w(f"### `{name}`")
        for fn in t["skipped_bodies"]:
            w(f"- skipped: `{fn}`")
        for fn in t["sorry_names"]:
            w(f"- stub: `{fn}`")
        if t["bare_sorry"] > len(t["sorry_names"]):
            w(
                f"- plus {t['bare_sorry'] - len(t['sorry_names'])} bare `sorry` in field "
                "positions - an incomplete trait instance, so the file will not parse"
            )
        w("")
    if not any_skipped:
        w("_None._")
        w("")

    w("## 4. Charon errors")
    w("")
    any_charon = False
    for name, t in by_target.items():
        if not t["charon_errors"]:
            continue
        any_charon = True
        w(f"### `{name}` - {len(t['charon_errors'])} error(s)")
        for e in t["charon_errors"]:
            w(f"- `{e.strip()}`")
        w("")
    if not any_charon:
        w("_None._")
        w("")

    w("## 5. Aeneas errors, by target")
    w("")
    any_aeneas = False
    for name, t in by_target.items():
        if not t["aeneas_msgs"]:
            continue
        any_aeneas = True
        w(f"### `{name}` - {len(t['aeneas_msgs'])} error(s)")
        for k, c in Counter(error_kind(m) for m in t["aeneas_msgs"]).most_common():
            w(f"- {c:4d}  {k}")
        w("")
    if not any_aeneas:
        w("_None._")
        w("")

    w("## 6. Aeneas error kinds, all targets")
    w("")
    w("`Targets` = distinct targets an error kind hits.")
    w("")
    w("| Count | Targets | Kind |")
    w("| ---: | ---: | --- |")
    total = Counter()
    spread = defaultdict(set)
    for name, t in by_target.items():
        for m in t["aeneas_msgs"]:
            k = error_kind(m)
            total[k] += 1
            spread[k].add(name)
    for k, c in total.most_common():
        w(f"| {c} | {len(spread[k])} | {k} |")
    w("")
    w(
        f"**Total: {sum(total.values())} error(s) across "
        f"{len([t for t in by_target.values() if t['status'] == 'extracting'])} extracting targets.**"
    )
    w("")

    w("## 7. Trusted surface: external items to supply")
    w("")
    w("- **7a chosen** - matched an `--opaque` pattern the target ran with.")
    w("- **7b unclassified** - external: the toolchain could do no better")
    w("  (Aeneas gap, or no body: syscall, extern).")
    w("")
    users = defaultdict(set)
    chosen_in = defaultdict(set)
    for name, t in by_target.items():
        for a in t["axioms"]:
            users[a].add(name)
        for a in t["ax_chosen"]:
            chosen_in[a].add(name)

    if not users:
        w("_None emitted - check that targets produced Lean at all._")
        w("")
    else:
        # An item can be opaque-by-choice in one target and not another (Track B
        # crates run with `opaque = []`), so that gets its own bucket.
        chosen, mixed, other = [], [], []
        for a in sorted(users):
            if not chosen_in[a]:
                other.append(a)
            elif chosen_in[a] == users[a]:
                chosen.append(a)
            else:
                mixed.append(a)

        def emit(items, note_mixed=False):
            for a in items:
                w(f"- `{a}`")
                w(f"  - needed by: {', '.join('`'+n+'`' for n in sorted(users[a]))}")
                if note_mixed:
                    w(
                        f"  - opaque by choice only in: "
                        f"{', '.join('`'+n+'`' for n in sorted(chosen_in[a]))}"
                    )
            w("")

        w(f"### 7a. Chosen boundary ({len(chosen)})")
        w("")
        emit(chosen) if chosen else (w("_None._"), w(""))

        w(f"### 7b. Unclassified ({len(other)})")
        w("")
        emit(other) if other else (w("_None._"), w(""))

        if mixed:
            w(f"### 7c. Mixed ({len(mixed)})")
            w("")
            w(
                "Opaque by choice in some targets, external for another reason elsewhere -"
            )
            w(
                "usually a `[defaults].opaque` entry a target overrides with `opaque = []`."
            )
            w("Check the two boundaries are meant to differ.")
            w("")
            emit(mixed, note_mixed=True)

        w(
            f"**Total: {len(users)} external item(s) - "
            f"{len(chosen)} chosen, {len(other)} unclassified, {len(mixed)} mixed.**"
        )
        w("")

    # Reported, never deleted: silently removing output costs an afternoon.
    known = {n for n in by_target} | {"args"}
    stale = sorted(p.name for p in out.iterdir() if p.is_dir() and p.name not in known)
    if stale:
        w("## 8. Stale output directories")
        w("")
        w(
            f"In the output dir but not in scope `{scope_name}`. Left in place; remove by"
        )
        w(
            "hand or use a fresh OUT_DIR. If these look like another scope's targets, two"
        )
        w("scopes were pointed at one directory.")
        w("")
        for s in stale:
            w(f"- `{s}`")
        w("")

    (out / "GAPS.md").write_text("\n".join(L) + "\n")

    # Console summary
    hard = len(blocked)
    unclassified = len([a for a in users if not chosen_in[a]]) if users else 0
    print(
        f"==> report written [{scope_name}]: {len(by_target)} target(s), "
        f"{sum(total.values())} Aeneas error(s), {len(users)} external item(s) "
        f"({unclassified} unclassified), {hard} hard blocker(s)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
