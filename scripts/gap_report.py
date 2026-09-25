#!/usr/bin/env python3
"""
scripts/gap_report.py - summarise one extraction run.

    scripts/gap_report.py OUT_DIR

Reads what scripts/extract.py left in OUT_DIR (targets.tsv, proves.tsv, run.tsv,
patches.tsv, scope.tsv, charon-*.log, aeneas-*.log, <target>/*.lean) and writes:

    OUT_DIR/GAPS.md      the inventory, for the team (internal)
    OUT_DIR/summary.tsv  one row per target, stable and diffable
    docs/gaps/<scope>.md the published copy - committed, so the inventory moves
                         under review, and a rerun never leaves a stale one behind

Run directly it always publishes. Called from extract.py it does not: that path
publishes only a complete run, so a --only subset cannot overwrite the inventory.

A triage help: it answers "which targets produced a model, where
did they fail, and what is the model assuming" so the team knows where to look.
Reading the generated Lean is still needed.

extract.py imports this module, so verdicts, the blocker set, the TSV schemas and
the counting live here and are defined once. It stays runnable on its own against
a finished OUT_DIR - report changes should never cost a re-extraction.
"""

import re
import shutil
import signal
import sys
from collections import Counter, defaultdict
from enum import StrEnum
from pathlib import Path


class Verdict(StrEnum):
    """Outcome of one target. The value is what lands in summary.tsv."""

    CLEAN = "clean"  # Lean emitted, no errors, no sorry
    PARTIAL = "partial"  # Lean emitted, with errors
    STUB = "stub"  # Lean emitted, but some of it is `sorry`
    ABORTED = "aborted"  # a tool died; whatever it wrote is truncated
    NO_LEAN = "no-lean"  # Aeneas produced nothing
    NO_LLBC = "no-llbc"  # Charon produced nothing
    NOT_RUN = "not-run"  # filtered out by --only
    SKIPPED = "skip"  # written as skip:<scope status>

    @classmethod
    def skipped(cls, status: str) -> str:
        return f"{cls.SKIPPED}:{status or 'unset'}"


# No usable model came out. extract.py imports this for --strict.
HARD_BLOCKERS = frozenset(
    {Verdict.NO_LLBC, Verdict.NO_LEAN, Verdict.STUB, Verdict.ABORTED}
)

VERDICT_HELP = {
    Verdict.CLEAN: "Lean emitted, no errors",
    Verdict.PARTIAL: "Lean emitted, with errors",
    Verdict.STUB: "Lean emitted, but some of it is `sorry`",
    Verdict.ABORTED: "a tool died mid-run, leaving truncated Lean",
    Verdict.NO_LEAN: "Aeneas produced nothing",
    Verdict.NO_LLBC: "Charon produced nothing",
    Verdict.NOT_RUN: "filtered out by --only",
    # Printed with the scope status appended, so the legend names the prefix.
    Verdict.SKIPPED: "not attempted, shown as skip:<status from the scope file>",
}

ROOT = Path(__file__).resolve().parent.parent  # the repo, for the few paths outside OUT
POST_PATCHES = ROOT / "patches/post"  # <scope>/<target>/*.patch, as extract.py filed them

# The files Aeneas generates, in the order they are worth reading.
GENERATED = (
    "Types.lean",
    "Funs.lean",
    "TypesExternal_Template.lean",
    "FunsExternal_Template.lean",
)

# Handover files between the two scripts. Written with a header row and read by
# name, so adding a column cannot silently shift the meaning of another.
TSV_COLUMNS = {
    "targets.tsv": ["status", "repo", "crate", "name", "dest"],
    "proves.tsv": ["name", "theorem", "item"],
    "run.tsv": ["name", "charon_rc", "charon_secs", "aeneas_rc", "aeneas_secs"],
    # One row per applied patch. side: pre (name = repo) or post (name = target).
    "patches.tsv": ["side", "name", "patch", "gap"],
    "scope.tsv": ["name", "path", "description", "claims_theorems"],
    "summary.tsv": [
        "name",
        "status",
        "llbc_bytes",
        "lean_files",
        "sorry",
        "charon_errors",
        "aeneas_errors",
        "skipped_bodies",
        "patched",
        "axioms",
        "verdict",
    ],
}

# In a TSV field a tab silently truncates it on read-back, a newline splits the row.
FLAT = str.maketrans({"\t": " ", "\n": " ", "\r": " "})

# Aeneas' logs have tons of ANSI escapes e.g. `[[91mError[39m]`
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")

# Charon reports rustc-style, the optional bracket is the error code. Its own diagnostics
# are followed by a location line; an `error:` quoted from a subprocess's stderr is not.
CHARON_ERR = re.compile(r"^error(\[[A-Z0-9]+\])?:")
CHARON_LOC = re.compile(r"^\s*--> ")

# Aeneas dies with an OCaml exception and no [Error] marker.
CRASH = re.compile(r"^Uncaught exception|^\s*\((?:Invalid_argument|Failure|Not_found)")

# Every Aeneas wording for a dropped item, not `Could not add type annotations`, which
# keeps it. The name runs to the reason: it holds lifetimes and usually no closing quote.
NO_BODY = re.compile(
    r"(?:Ignoring the body of|Could not (?:translate|generate names for) [a-z ]+?) "
    r"'(.+?)'? because of previous error"
)

# An axiom's name; Aeneas may wrap it onto the line after a bare `axiom`.
AXIOM = re.compile(r"^axiom\s+([^\s:({\[]+)", re.MULTILINE)

# `sorry` Lean keyword
SORRY = re.compile(r"^[ \t]*sorry[ \t]*$|:=[ \t]*sorry\b", re.MULTILINE)


def describe_rc(rc) -> str:
    """Human form of an exit code; "-" means the tool never ran."""
    if not isinstance(rc, int):
        return "not run"
    if rc >= 0:
        return f"exit {rc}"
    try:
        nm = signal.Signals(-rc).name
    except ValueError:
        nm = "unknown"
    hint = " - likely stack overflow" if -rc in (signal.SIGSEGV, signal.SIGBUS) else ""
    return f"killed by {nm}{hint}"


def aborts(run: dict, charon_errors, aeneas_errors) -> list[str]:
    """Tools that died without saying so in their log.

    Aeneas writes Types.lean before Funs.lean, so a signal mid-run leaves a
    truncated model behind a log with nothing wrong in it; the exit code is the
    only evidence. A code the tool did explain with an error line is left to the
    log parsers, which say more about it than a number can.
    """
    out = []
    for tool, col, explained in (
        ("Charon", "charon_rc", charon_errors),
        ("Aeneas", "aeneas_rc", aeneas_errors),
    ):
        try:
            rc = int(run.get(col, ""))
        except (TypeError, ValueError):
            continue  # never ran, or holds a verdict sentinel
        if rc and (rc < 0 or not explained):
            out.append(f"{tool} {describe_rc(rc)}")
    return out


def read_log(path: Path):
    """Decode a tool log into lines - stripping all ANSI escapes characters."""
    if not path.exists():
        return []
    txt = path.read_bytes().decode("utf-8", errors="replace").replace("\x00", "")
    return re.split(r"[\r\n]+", ANSI.sub("", txt))


def charon_own_errors(lines):
    """Charon's errors, minus the ones it quoted from a failed subprocess's stderr.

    Also drops Charon's rare unspanned errors, which still reach the report via its rc.
    """
    return [
        ln
        for i, ln in enumerate(lines)
        if CHARON_ERR.match(ln)
        and CHARON_LOC.match(next((x for x in lines[i + 1 :] if x.strip()), ""))
    ]


def crash_summary(lines):
    """The OCaml exception Aeneas died on and where it was raised. Empty if it did not."""
    for i, ln in enumerate(lines):
        if CRASH.match(ln):
            # Up to the message's first line break: an adt dump can follow.
            head = " ".join(x.strip() for x in lines[i : i + 5] if x.strip())
            exc = re.split(r"\\| Raised at ", head)[0]
            if head.startswith("\\", len(exc)):
                exc += ' ...")'  # the cut left the quote and paren open
            at = next((x.split()[2] for x in lines[i:] if x.startswith("Raised at ")), "")
            return [f"{exc} - raised at {at}" if at else exc]
    return []


def error_kind(msg: str) -> str:
    """Collapse an Aeneas error to its class, keeping identifiers intact.

    HEURISTIC, tuned against observed logs. Affects grouping only, never totals.
    Splitting on ',' too merges "Internal error: ..." with "Internal error, ...".
    """
    # A quoted name is the instance, not the kind; so is anything after the first
    # colon ("Invalid input for unop: cast<...>" -> "Invalid input for unop").
    return re.sub(r"'[^']*'", "'...'", msg.strip()).split(":")[0].split(",")[0].strip()


def by_count(counter: Counter) -> list[tuple[str, int]]:
    """Commonest first, ties alphabetical: `most_common` breaks them by log order."""
    return sorted(counter.items(), key=lambda kv: (-kv[1], kv[0]))


def write_tsv(out: Path, name: str, rows):
    """Write a handover TSV with its header row. One row per line, always."""
    cols = TSV_COLUMNS[name]
    lines = ["\t".join(cols)]
    lines += ["\t".join(str(r.get(c, "")).translate(FLAT) for c in cols) for r in rows]
    (out / name).write_text("\n".join(lines) + "\n")


def read_tsv(out: Path, name: str):
    """Read a handover TSV as dicts."""
    path = out / name
    if not path.exists():
        return []
    rows = [ln.split("\t") for ln in path.read_text().splitlines() if ln]
    cols = TSV_COLUMNS[name]
    if rows and rows[0] == cols:
        rows = rows[1:]
    return [dict(zip(cols, r, strict=True)) for r in rows]


def scan_target(out: Path, target: dict, run: dict, patches=()) -> dict:
    """Everything the report knows about one target. `patches`: its patches.tsv rows."""
    status, name = target["status"], target["name"]
    rc = run.get("charon_rc", Verdict.NOT_RUN)  # no run row: this pass did not run it
    if status != "extracting" or rc == Verdict.NOT_RUN:
        out = out / "did-not-run"  # no artifacts this pass; ignore an earlier run's
    llbc = out / f"{name}.llbc"
    dest = out / name

    lean_files = sorted(p.name for p in dest.glob("*.lean")) if dest.is_dir() else []

    n_sorry = 0
    for f in lean_files:
        if not f.endswith("External_Template.lean"):
            n_sorry += len(SORRY.findall((dest / f).read_text(errors="replace")))

    charon_errors = charon_own_errors(read_log(out / f"charon-{name}.log"))

    # Aeneas ran only if Charon left an llbc; without one the log is an earlier run's.
    aeneas_lines = read_log(out / f"aeneas-{name}.log") if llbc.exists() else []
    crash = crash_summary(aeneas_lines)
    aeneas_msgs = []
    for ln in aeneas_lines:
        # We can split on `[Error]` because `read_log` stips all ANSI escapes
        for part in ln.split("[Error]")[1:]:
            if part.strip():
                aeneas_msgs.append(part.strip())

    # The log is pre-patch: a dropped function a patch supplies is marked, not counted.
    patched = [(r["patch"], r["gap"]) for r in patches]
    dropped = {m.group(1) for ln in aeneas_lines for m in NO_BODY.finditer(ln)}
    skipped_bodies = sorted(dropped - {g for _, g in patched})

    # *External_Template.lean is where Aeneas names what it could not translate and
    # expects us to supply. Names only: the signature wraps unpredictably.
    axioms = set()
    if dest.is_dir():
        for tpl in sorted(dest.glob("*External_Template.lean")):
            axioms |= {f"axiom {n}" for n in AXIOM.findall(tpl.read_text(errors="replace"))}

    died = aborts(run, charon_errors, aeneas_msgs)

    if status != "extracting":
        verdict = Verdict.skipped(status)
    elif rc == Verdict.NOT_RUN:
        verdict = Verdict.NOT_RUN
    elif not llbc.exists():
        verdict = Verdict.NO_LLBC
    elif not lean_files:
        verdict = Verdict.NO_LEAN
    # Ahead of the Lean: a truncated model can look complete.
    elif died or crash:
        verdict = Verdict.ABORTED
    elif n_sorry:
        verdict = Verdict.STUB
    elif aeneas_msgs or charon_errors:
        verdict = Verdict.PARTIAL
    else:
        verdict = Verdict.CLEAN

    return {
        "status": status,
        "verdict": verdict,
        "llbc_bytes": llbc.stat().st_size if llbc.exists() else 0,
        "lean_files": lean_files,
        "n_sorry": n_sorry,
        "charon_errors": charon_errors,
        "aeneas_msgs": aeneas_msgs,
        "skipped_bodies": skipped_bodies,
        "patched": patched,
        "crash": crash,
        "aborts": died,
        "axioms": sorted(axioms),
    }


def format_target(rec: dict) -> str:
    """One concise console line for a target."""
    v = rec["verdict"]
    if v in HARD_BLOCKERS:
        if rec["aborts"]:
            extra = f" - {'; '.join(rec['aborts'])}"
        elif rec["crash"]:
            extra = f" - {rec['crash'][0][:60]}"
        elif rec["n_sorry"]:
            extra = f" ({rec['n_sorry']} sorry)"
        else:
            extra = ""
        return f"FAIL {v}: {VERDICT_HELP.get(v, '')}{extra}"
    n_err = len(rec["aeneas_msgs"]) + len(rec["charon_errors"])
    detail = f"{len(rec['lean_files'])} Lean file(s)"
    if n_err:
        detail += f", {n_err} error(s)"
    return f"{v}: {detail}"


def publish(out: Path, root: Path, scope_name: str) -> Path:
    """Copy this run's inventory to docs/gaps/<scope>.md."""
    docs = root / "docs" / "gaps"
    docs.mkdir(parents=True, exist_ok=True)
    dst = docs / f"{scope_name}.md"
    shutil.copy2(out / "GAPS.md", dst)
    print(f"==> published {dst}")
    return dst


def main(out_dir=None, records=None) -> int:
    """Render the report. `records` skips a re-scan when the pipeline did one."""
    # A direct run publishes. extract.py passes out_dir and publishes itself, gated on
    # the run being complete, so a --only subset cannot overwrite the inventory.
    direct = out_dir is None
    if direct and len(sys.argv) != 2:
        sys.exit("usage: gap_report.py OUT_DIR")
    out = Path(out_dir or sys.argv[1]).resolve()
    # extract.py writes targets.tsv before extracting anything, so it is always there.
    if not (out / "targets.tsv").exists():
        sys.exit(f"{out}: not an extraction directory (no targets.tsv)")

    targets = read_tsv(out, "targets.tsv")
    proves = read_tsv(out, "proves.tsv")
    runs = {r["name"]: r for r in read_tsv(out, "run.tsv")}
    scope = (read_tsv(out, "scope.tsv") or [{}])[0]

    pre, patches = [], defaultdict(list)  # post-patches, by target
    for r in read_tsv(out, "patches.tsv"):
        pre.append(r) if r["side"] == "pre" else patches[r["name"]].append(r)

    # Fill in whatever the caller did not scan (skipped and not-run targets), and
    # order by the scope file so the inventory is complete however it was invoked.
    records = dict(records or {})
    for t in targets:
        n = t["name"]
        # .get: `patches[n]` would insert an empty list and make the dict look non-empty.
        records.setdefault(n, scan_target(out, t, runs.get(n, {}), patches.get(n, ())))
    by_target = {t["name"]: records[t["name"]] for t in targets}

    write_tsv(
        out,
        "summary.tsv",
        [
            {
                "name": name,
                "status": t["status"],
                "llbc_bytes": t["llbc_bytes"],
                "lean_files": len(t["lean_files"]),
                "sorry": t["n_sorry"],
                "charon_errors": len(t["charon_errors"]),
                "aeneas_errors": len(t["aeneas_msgs"]),
                "skipped_bodies": len(t["skipped_bodies"]),
                "patched": len(t["patched"]),
                "axioms": len(t["axioms"]),
                "verdict": t["verdict"],
            }
            for name, t in by_target.items()
        ],
    )

    L = []
    w = L.append
    scope_name = scope.get("name", out.name)

    w(f"# Internal translation gaps: {scope_name}")
    w("")
    w(
        "Generated by `scripts/gap_report.py` from a `scripts/extract.py` run"
        + (f" of `{scope['path']}`." if scope.get("path") else ".")
    )
    w("")

    w("## 1. Run summary")
    w("")
    w("`verdict`: " + "; ".join(f"`{v}` = {h}" for v, h in VERDICT_HELP.items()) + ".")
    w("")
    w(
        "Hard blockers (no usable model): "
        + ", ".join(f"`{v}`" for v in sorted(HARD_BLOCKERS))
        + "."
    )
    w("")
    w("Errors are on the pre-patched source, before post-patches (section 7); `Patched` is")
    w("the dropped functions a post-patch supplies, left out of `No model`; `sorry`, `Axioms`,")
    w("`Verdict` are from the patched Lean.")
    w("")
    # No llbc size: it embeds absolute paths, and CI diffs this report (summary.tsv has it).
    w(
        "| Target | Lean | sorry | Charon err | Aeneas err | No model | Patched "
        "| Axioms | Verdict |"
    )
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    for name, t in by_target.items():
        w(
            f"| `{name}` | {len(t['lean_files'])} | {t['n_sorry']} | "
            f"{len(t['charon_errors'])} | {len(t['aeneas_msgs'])} | "
            f"{len(t['skipped_bodies'])} | {len(t['patched'])} | {len(t['axioms'])} | "
            f"{t['verdict']} |"
        )
    w("")

    blocked = [n for n, t in by_target.items() if t["verdict"] in HARD_BLOCKERS]
    if blocked:
        w("**Hard blockers: " + ", ".join(f"`{n}`" for n in blocked) + "**")
        w("")
        w("Every theorem these targets claim is unreachable until they emit a model.")
        w("")

    w("## 2. Theorem coverage")
    w("")
    w("From each target's `proves`. A theorem is only in play if its target emitted")
    w("a model **and** the item it names has a body - the second half is not checked")
    w("here, so cross-reference section 3.")
    w("")
    w("| Theorem | Target | Verdict | Item |")
    w("| --- | --- | --- | --- |")
    for pr in proves:
        v = by_target.get(pr["name"], {}).get("verdict", "?")
        w(f"| {pr['theorem']} | `{pr['name']}` | {v} | {pr['item']} |")
    w("")

    unmapped = [
        n
        for n, t in by_target.items()
        if t["status"] == "extracting" and not any(p["name"] == n for p in proves)
    ]
    if scope.get("claims_theorems") == "false":
        w("This scope claims no theorem - it exercises the pipeline. Nothing to pin.")
        w("")
    elif unmapped:
        w(
            "No `proves` mapping yet: "
            + ", ".join(f"`{n}`" for n in unmapped)
            + ". Must be pinned before the freeze."
        )
        w("")

    w("## 3. Functions with no model")
    w("")
    w("Aeneas dropped these functions, emitted them with a `sorry` body, or died.")
    w("Post-patched ones (section 7) are marked `patched` and not counted.")
    w("")
    any_gap = False
    for name, t in by_target.items():
        if not (t["skipped_bodies"] or t["patched"] or t["n_sorry"] or t["crash"] or t["aborts"]):
            continue
        any_gap = True
        w(f"### `{name}`")
        for a in t["aborts"]:
            w(f"- {a}: the Lean it left is truncated, not a partial model")
        for c in t["crash"]:
            w(f"- Aeneas crashed: `{c}`")
        for fn in t["skipped_bodies"]:
            w(f"- dropped: `{fn}`")
        for p, fn in t["patched"]:
            w(f"- patched by `{p}`: `{fn}`")
        if t["n_sorry"]:
            w(f"- {t['n_sorry']} `sorry` in generated Lean - grep `{name}/`")
        w("")
    if not any_gap:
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

    w("## 5. Aeneas error kinds")
    w("")
    w("| Count | Targets | Kind |")
    w("| ---: | ---: | --- |")
    total, spread = Counter(), defaultdict(set)
    for name, t in by_target.items():
        for m in t["aeneas_msgs"]:
            k = error_kind(m)
            total[k] += 1
            spread[k].add(name)
    for k, c in by_count(total):
        w(f"| {c} | {len(spread[k])} | {k} |")
    w("")
    if total:
        w("Per target:")
        w("")
        for name, t in by_target.items():
            if t["aeneas_msgs"]:
                kinds = Counter(error_kind(m) for m in t["aeneas_msgs"])
                w(
                    f"- `{name}` ({len(t['aeneas_msgs'])}): "
                    + "; ".join(f"{c} {k}" for k, c in by_count(kinds)[:3])
                    + ("; ..." if len(kinds) > 3 else "")
                )
        w("")
    w(f"**Total: {sum(total.values())} error(s).**")
    w("")

    w("## 6. Trusted surface")
    w("")
    w("Every line is an `axiom` in a `*External_Template.lean` - something the")
    w("development will **assume** rather than prove. Some are boundaries the scope")
    w("file chose (the curve, the transcript); others are items the toolchain could")
    w("not translate.")
    w("")
    users = defaultdict(set)
    for name, t in by_target.items():
        for a in t["axioms"]:
            users[a].add(name)
    if users:
        for a in sorted(users):
            w(f"- `{a}`")
            w(f"  - needed by: {', '.join('`' + n + '`' for n in sorted(users[a]))}")
        w("")
        w(f"**Total: {len(users)} external item(s).**")
    else:
        w("_None emitted - check that targets produced Lean at all._")
    w("")

    w("## 7. Patches")
    w("")
    w("Each file carries its own rationale. Pre-extraction (`patches/pre/<repo>/`) are")
    w("applied to the source before Charon, so what they fix appears nowhere above.")
    w("")
    by_repo = Counter(t["repo"] for t in targets)
    for r in pre:
        n = by_repo[r["name"]]
        w(f"- `{r['name']}` (source of {n} target(s)): `{r['patch']}` fixes {r['gap']}")
    if not pre:
        w("_None._")
    w("")
    w("Post-extraction (`patches/post/<scope>/<target>/`) are applied to the generated Lean")
    w("before it was scanned. `sorry`, axioms and verdicts are post-patch; Aeneas errors")
    w("and dropped functions are pre-patch, patched ones marked in section 3.")
    w("")
    for name, rows in patches.items():
        for r in rows:
            w(f"- `{name}`: `{r['patch']}` patches `{r['gap']}`")
    # extract.py applies a patch only when it reaches its target: one filed elsewhere is inert.
    applied = {(r["name"], r["patch"]) for rows in patches.values() for r in rows}
    on_disk = sorted((POST_PATCHES / scope_name).rglob("*.patch"))
    inert = [p for p in on_disk if (p.parent.name, p.name) not in applied]
    for p in inert:
        v = by_target.get(p.parent.name, {}).get("verdict", "no such target")
        w(f"- `{p.parent.name}`: `{p.name}` **not applied** - target is `{v}`")
    if not (patches or inert):
        w("_None._")
    w("")

    known = {t["name"] for t in targets} | {"args"}
    stale = sorted(p.name for p in out.iterdir() if p.is_dir() and p.name not in known)
    if stale:
        w("## 8. Stale output directories")
        w("")
        w(
            "Not in the scope file. Left in place; remove by hand or use a fresh OUT_DIR."
        )
        w("")
        for s in stale:
            w(f"- `{s}`")
        w("")

    (out / "GAPS.md").write_text("\n".join(L) + "\n")

    print(
        f"==> report written [{scope_name}]: {len(by_target)} target(s), "
        f"{sum(total.values())} Aeneas error(s), {len(users)} external item(s), "
        f"{len(blocked)} hard blocker(s)"
        + (f", {len(inert)} post-patch(es) NOT APPLIED" if inert else "")
    )
    if direct:
        publish(out, ROOT, scope_name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
