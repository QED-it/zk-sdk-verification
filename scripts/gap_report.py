#!/usr/bin/env python3
"""
scripts/gap_report.py - turn an extraction run into an internal WIP M0 gap inventory.

    Usage: scripts/gap_report.py OUT_DIR

Reads what scripts/extract.py left in OUT_DIR (targets.tsv, proves.tsv,
run.tsv, charon-*.log, aeneas-*.log, <target>/*.lean) and writes:

    OUT_DIR/GAPS.md      the inventory, for the freeze
    OUT_DIR/summary.tsv  one row per target, stable and diffable

Runnable on its own against a finished run.
"""

import re
import sys
from collections import Counter, defaultdict
from enum import StrEnum
from pathlib import Path


# Shared vocabulary. extract.py imports all of this rather than restating it.
class Verdict(StrEnum):
    """Outcome of one target. The value is what lands in summary.tsv."""

    CLEAN = "clean"          # Lean emitted, no errors
    PARTIAL = "partial"      # Lean emitted, with holes
    STUB = "stub"            # files emitted, every definition is a sorry
    NO_LEAN = "no-lean"      # Aeneas produced nothing
    NO_LLBC = "no-llbc"      # Charon produced nothing
    NOT_RUN = "not-run"      # filtered out by --only
    SKIPPED = "skip"         # written as skip:<scope.toml status>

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
GENERATED = ("Types.lean", "Funs.lean",
             "TypesExternal_Template.lean", "FunsExternal_Template.lean")

# Handover files between extract.py and this script.
TSV_COLUMNS = {
    "targets.tsv": ["status", "repo", "crate", "name", "dest"],
    "proves.tsv": ["name", "theorem", "item"],
    "run.tsv": ["name", "charon_rc", "charon_secs", "aeneas_rc", "aeneas_secs"],
    "summary.tsv": ["name", "status", "llbc_bytes", "lean_files", "defs",
                    "sorry_defs", "charon_errors", "aeneas_errors",
                    "skipped_bodies", "axioms", "ax_chosen", "ax_unclassified",
                    "verdict"],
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

    Read back out of the per-target argument file rather than re-parsing
    scope.toml, so the report classifies against the flags that were actually
    used. If scope.toml changed after the run, this stays honest about the run.
    """
    if not args_file.exists():
        return []
    lines = args_file.read_text().splitlines()
    return [lines[i + 1] for i, ln in enumerate(lines)
            if ln == "--opaque" and i + 1 < len(lines)]


def charon_pattern_to_regex(pat: str) -> re.Pattern:
    """Translate a Charon name pattern into a matcher for an Aeneas axiom name.

    Charon writes paths with '::' and uses '_' as a segment wildcard
    ("curve25519_dalek::_" means anything in that crate). Aeneas writes the same
    paths with '.' ("curve25519_dalek.scalar.Scalar.as_bytes"), so separators
    need translating as well as wildcards.

    Two deliberate approximations, both erring towards "chosen":
      - a trailing '_' matches any depth below that point, not one segment
      - a leading 'crate' matches any first segment, because scope.toml says
        "crate" while Aeneas emits the real crate name (solana_zk_sdk), and the
        directory-name-to-crate-name mapping is not recoverable here.
    Erring towards "chosen" is the safe direction: that bucket is the one a
    reviewer reads line by line, so a misclassification surfaces rather than
    hiding in the tail.
    """
    segs = pat.split("::")
    parts = []
    for i, s in enumerate(segs):
        parts.append(r"[^.]+" if (s == "_" or (i == 0 and s == "crate")) else re.escape(s))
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

    Two normalisations, both narrow:
      - a quoted name is the instance, not the kind ('...foo::bar' -> '...')
      - everything after the first colon is instance detail
        ("Invalid input for unop: cast<...>" -> "Invalid input for unop")
    Digits are left alone, so curve25519 stays curve25519.
    """
    m = re.sub(r"'[^']*'", "'…'", msg.strip())
    return m.split(":")[0].strip()


# A top-level declaration, optionally preceded by attributes and modifiers.
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|divergent)\s+)*"
    r"(def|theorem|abbrev|instance|inductive|structure|axiom)\s+"
    r"([A-Za-z0-9_.\u00ab\u00bb']+)", re.M)

# Aeneas writes an untranslatable body as a standalone `sorry` line, or `:= sorry`.
SORRY = re.compile(r"^[ \t]*sorry[ \t]*$|:=[ \t]*sorry\b", re.M)


def count_defs(txt: str):
    """Return (n_defs, defs containing a sorry, extra sorry lines).

    Blocks run from one top-level declaration to the next, not from one doc
    comment to the next: consecutive defs without a `/--` header would otherwise
    merge into a single block, undercounting defs and misattributing sorries.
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

    Split out of main() so extract.py can call it immediately after each
    target runs and print a structured line, instead of the pipeline
    counting Lean files itself.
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

    skipped_bodies = sorted({
        m.group(1) for msg in aeneas_msgs
        for m in [IGNORED_BODY.search(msg)] if m
    })

    # *External_Template.lean is where Aeneas names everything it couldn't translate
    axioms = []
    for tpl in sorted(dest.glob("*External_Template.lean")) if dest.is_dir() else []:
        for ln in read_log(tpl):
            if ln.startswith("axiom "):
                axioms.append(ln.strip())

    # Split the trusted surface by WHY the item is external. Everything
    # arrives as an `axiom`, but there are 2 main classifications:
    #   chosen       - matches an --opaque pattern from scope.toml, i.e. we
    #                  decided not to translate it. Deliberate boundary.
    #   unclassified - everything else. E.g. Aeneas could not handle the
    #                  construct, or Charon had no body to give it.
    rxs = [charon_pattern_to_regex(p)
           for p in opaque_patterns(out / "args" / f"{name}.txt")]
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
        status=status, repo=repo, crate=crate, verdict=verdict,
        llbc_bytes=llbc.stat().st_size if llbc.exists() else 0,
        lean_files=lean_files,
        n_defs=n_defs, sorry_names=sorted(sorry_names), bare_sorry=bare_sorry,
        charon_errors=charon_errors,
        aeneas_msgs=aeneas_msgs,
        skipped_bodies=skipped_bodies,
        axioms=sorted(set(axioms)),
        ax_chosen=ax_chosen, ax_other=ax_other,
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

    targets = read_tsv(out, "targets.tsv")
    proves = read_tsv(out, "proves.tsv")
    runs = {r["name"]: r for r in read_tsv(out, "run.tsv")}

    # Fill in anything the caller did not scan (skipped and not-run targets),
    # and order by scope.toml so the inventory is complete however it was invoked.
    records = dict(records or {})
    for t in targets:
        records.setdefault(t["name"], scan_target(out, t, runs.get(t["name"], {})))
    by_target = {t["name"]: records[t["name"]] for t in targets}

    # ---- summary.tsv --------------------------------------------------------
    # This is the file the CI can diff on to catch a regression
    # (docs/m0.md Step 6 proposes committing extraction output and
    # running `git diff --exit-code`).
    write_tsv(out, "summary.tsv", [dict(
        name=name, status=t["status"], llbc_bytes=t["llbc_bytes"],
        lean_files=len(t["lean_files"]), defs=t["n_defs"],
        sorry_defs=len(t["sorry_names"]), charon_errors=len(t["charon_errors"]),
        aeneas_errors=len(t["aeneas_msgs"]), skipped_bodies=len(t["skipped_bodies"]),
        axioms=len(t["axioms"]), ax_chosen=len(t["ax_chosen"]),
        ax_unclassified=len(t["ax_other"]), verdict=t["verdict"],
    ) for name, t in by_target.items()])

    # ---- GAPS.md ------------------------------------------------------------
    L = []
    w = L.append

    w("# Translation-gap inventory")
    w("")
    w("Generated by `scripts/gap_report.py` from a `scripts/extract.py` run.")
    w("Scope is `verification/scope.toml`; classification lives in `docs/m0.md`.")
    w("")
    w("Each gap below is still **unclassified**. M0 Step 2 requires every one to be")
    w("marked *axiomatized* (backed by differential tests against reference vectors)")
    w("or *hand-modeled* (with a refinement proof obligation back to source), and the")
    w("classification frozen with Solana before A1/B1 begin.")
    w("")

    # Section 1: the run itself. This has to come first - every count below is
    # meaningless for a target that emitted no Lean.
    w("## 1. Run summary")
    w("")
    # Legend generated from the enum so it cannot drift from the verdicts used.
    w("`verdict`: " + "; ".join(f"`{v}` = {h}" for v, h in VERDICT_HELP.items()) + ".")
    w("")
    w("Hard blockers (no usable model): "
      + ", ".join(f"`{v}`" for v in sorted(HARD_BLOCKERS)) + ".")
    w("")
    w("`defs` counts emitted definitions; `sorry` counts those whose body Aeneas could")
    w("not fill. A definition with a `sorry` body is a name with no model - it is not")
    w("output, it only looks like output. Read `defs - sorry` as the real coverage.")
    w("")
    w("| Target | llbc (byte size) | Lean (nb files) | defs | sorry | Charon err | Aeneas err | Skipped fns | Axioms | Verdict |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    for name, t in by_target.items():
        size = f"{t['llbc_bytes']/1e6:.1f}M" if t["llbc_bytes"] else "-"
        w("| `{}` | {} | {} | {} | {} | {} | {} | {} | {} | {} |".format(
            name, size, len(t["lean_files"]), t["n_defs"], len(t["sorry_names"]),
            len(t["charon_errors"]), len(t["aeneas_msgs"]),
            len(t["skipped_bodies"]), len(t["axioms"]), t["verdict"]))
    w("")

    blocked = [n for n, t in by_target.items()
               if t["verdict"] in HARD_BLOCKERS]
    if blocked:
        w("**Hard blockers (no Lean emitted): " + ", ".join(f"`{n}`" for n in blocked) + "**")
        w("")
        w("Every theorem these targets claim is unreachable until they emit. Known")
        w("causes: the Aeneas opaque-ADT construction crash (fix by `include`-ing the")
        w("constructed plain-data ADT) and the Charon `.cloned()` trait-clause mismatch")
        w("(fatal - Aeneas dies on the llbc). Both in `docs/issues/`.")
        w("")

    # Section 2: theorem reachability. This is the reason the report exists: the
    # freeze gate asks what is provable, not what is broken.
    w("## 2. Theorem coverage")
    w("")
    w("From each target's `proves` in `scope.toml`. A theorem is only in play if its")
    w("target emitted Lean **and** the specific item it names has a body. The second")
    w("half is not machine-checked - `proves.item` is prose, not a Charon path - so the")
    w("skipped-function list is printed alongside for manual cross-reference. Pinning")
    w("`proves` to machine-checkable item paths is a freeze-agenda item.")
    w("")
    w("| Theorem | Target | Verdict | Item |")
    w("| --- | --- | --- | --- |")
    for pr in proves:
        name, theorem, item = pr["name"], pr["theorem"], pr["item"]
        v = by_target.get(name, {}).get("verdict", "?")
        w(f"| {theorem} | `{name}` | {v} | {item} |")
    w("")

    unmapped = [n for n, t in by_target.items()
                if t["status"] == "extracting" and not any(p["name"] == n for p in proves)]
    if unmapped:
        w("Targets with no `proves` mapping yet: " + ", ".join(f"`{n}`" for n in unmapped)
          + ". These carry only a `track` label; the theorem-to-item mapping must be")
        w("pinned before the freeze.")
        w("")

    # Section 3: functions with no model. The most directly actionable list -
    # each of these is a named function that reached Aeneas and came out empty.
    w("## 3. Functions with no model")
    w("")
    w("A target can look healthy on file count while the exact function a theorem is about has no body.")
    w("This is because Aeneas processes a target function by function. When it hits something it cannot")
    w("translate in one function, it does not abandon the whole target. It reports the error, drops that")
    w("function, and carries on. Ignoring the body of 'X' because of previous error is Aeneas telling us:")
    w("X exists as a name, but it has no definition. So, file count in the Aeneas target folder (where")
    w("Aeneas writes the generated Lean from the LLBC) is a bad proxy for coverage of the extraction pipeline.")
    w("A target can emit four files and still be missing the one function a theorem is about, so we need to")
    w("track which theorems are excluded in the target.")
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
            w(f"- plus {t['bare_sorry'] - len(t['sorry_names'])} bare `sorry` in "
              "field positions - Aeneas could not complete a trait instance, so "
              "those fields have no definition at all and the file will not parse")
        w("")
    if not any_skipped:
        w("_None._")
        w("")

    # Section 4: Charon-level gaps, with the actual messages. Counts alone were
    # not enough to act on - Charon errors are non-fatal, so the message is the
    # only way to know whether the emitted llbc is trustworthy.
    w("## 4. Charon-level gaps")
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

    # Section 5: Aeneas gaps, per target first and rolled up second.
    w("## 5. Aeneas-level gaps, by target")
    w("")
    for name, t in by_target.items():
        if not t["aeneas_msgs"]:
            continue
        w(f"### `{name}` - {len(t['aeneas_msgs'])} error(s)")
        for k, c in Counter(error_kind(m) for m in t["aeneas_msgs"]).most_common():
            w(f"- {c:4d}  {k}")
        w("")

    w("## 6. Aeneas gap kinds, all targets")
    w("")
    w("The same errors rolled up. `targets` is the number of distinct targets a kind")
    w("appears in - a kind hitting one target is a local fix, a kind hitting twelve is")
    w("a single root cause and worth an upstream issue.")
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
    w(f"**Total: {sum(total.values())} error(s) across "
      f"{len([t for t in by_target.values() if t['status'] == 'extracting'])} extracting targets.**")
    w("")

    # Section 7: the trusted surface. This is the part that outlives M0 - it
    # feeds Spec/Curve.lean (Step 3) and Assumption.lean (Step 4).
    w("## 7. Trusted surface: external items to supply")
    w("")
    w("Every line is an `axiom` in a `*External_Template.lean`, i.e. something the")
    w("development will **assume** rather than prove. This list is the input to")
    w("`Spec/Curve.lean` (Step 3) and `Assumption.lean` (Step 4), and it is the list")
    w("Solana signs off at the freeze. `needed by` shows which targets depend on each,")
    w("so the cost of un-axiomatising any one of them is visible.")
    w("")
    w("Split by **why** the item is external, matched against the `--opaque`")
    w("patterns each target actually ran with:")
    w("")
    w("- **Chosen boundary** - we told Charon not to translate it. The classification")
    w("  question is only *what properties do we assert about it*, e.g. the curve")
    w("  interface in `Spec/Curve.lean`.")
    w("- **Unclassified** - not covered by any `opaque` pattern, so it is external")
    w("  because the toolchain could not do better: an Aeneas language gap, or an")
    w("  item with no body available (syscalls, extern). Each needs a decision:")
    w("  axiomatize, hand-model, or fix upstream. **This is the list that carries")
    w("  the M0 Step 2 work.**")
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
        # An item can be opaque-by-choice in one target and not in another (the
        # Track B crates run with `opaque = []`). That is worth seeing rather
        # than collapsing, so it gets its own bucket.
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
                    w(f"  - opaque by choice only in: "
                      f"{', '.join('`'+n+'`' for n in sorted(chosen_in[a]))}")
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
            w("Opaque by choice in some targets, external for another reason in others.")
            w("Usually a `[defaults].opaque` entry that a Track B target overrides with")
            w("`opaque = []`. Worth checking the two boundaries are meant to differ.")
            w("")
            emit(mixed, note_mixed=True)

        w(f"**Total: {len(users)} external item(s) - "
          f"{len(chosen)} chosen, {len(other)} unclassified, {len(mixed)} mixed.**")
        w("")

    # Stale directories from a previous scope.toml are reported, never deleted:
    # silently removing output is the kind of surprise that costs an afternoon.
    known = {n for n in by_target} | {"args"}
    stale = sorted(p.name for p in out.iterdir()
                   if p.is_dir() and p.name not in known)
    if stale:
        w("## 8. Stale output directories")
        w("")
        w("Present in the output dir but not in `scope.toml`. Left in place, not")
        w("deleted - remove by hand or use a fresh OUT_DIR.")
        w("")
        for s in stale:
            w(f"- `{s}`")
        w("")

    (out / "GAPS.md").write_text("\n".join(L) + "\n")

    # Console summary: the two numbers worth seeing without opening the file.
    hard = len(blocked)
    unclassified = len([a for a in users if not chosen_in[a]]) if users else 0
    print(f"==> report written: {len(by_target)} target(s), "
          f"{sum(total.values())} Aeneas error(s), {len(users)} external item(s) "
          f"({unclassified} unclassified), {hard} hard blocker(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())