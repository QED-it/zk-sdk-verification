#!/usr/bin/env python3
"""
scripts/gap-report.py - turn an extraction run into the M0 Step 2 gap inventory.

    Usage: scripts/gap-report.py OUT_DIR

Reads what scripts/extract-full.sh left in OUT_DIR (targets.tsv, proves.tsv,
run.tsv, charon-*.log, aeneas-*.log, <target>/*.lean) and writes:

    OUT_DIR/GAPS.md      the inventory, for the freeze pack
    OUT_DIR/summary.tsv  one row per target, stable and diffable

Runnable on its own against a finished run - report changes should never cost
another hour of extraction.
"""

import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

# Aeneas draws a progress bar, so its logs contain ANSI escapes and carriage
# returns, and they hold raw non-UTF-8 / NUL bytes that abort BSD sed and trip
# grep's binary-file detection. Everything below reads bytes and normalises in
# Python.
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")

# Charon reports rustc-style. The optional bracket is the error code.
CHARON_ERR = re.compile(r"^error(\[[A-Z0-9]+\])?:")

# Aeneas attributes cascades explicitly. These names are the most theorem-
# relevant lines in the whole log: they say which *functions* have no model.
IGNORED_BODY = re.compile(r"Ignoring the body of '([^']+)'")

# A template line is `axiom <path>` or `axiom <path> : <type>`.
AXIOM_NAME = re.compile(r"^axiom\s+([A-Za-z0-9_.]+)")


def opaque_patterns(args_file: Path):
    """The --opaque patterns extract-full.sh passed to Charon for one target.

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
    """Decode a tool log into lines, tolerating everything the tools emit.

    Progress-bar redraws glue output together with carriage returns, so \\r is a
    line separator here as much as \\n - otherwise a whole run's errors hide on
    one physical line. (This was the bug that made earlier gap counts too low.)
    """
    if not path.exists():
        return []
    txt = path.read_bytes().decode("utf-8", errors="replace").replace("\x00", "")
    return re.split(r"[\r\n]+", ANSI.sub("", txt))


def error_kind(msg: str) -> str:
    """Collapse an Aeneas error to its class, without destroying identifiers.

    Two normalisations, both narrow:
      - a quoted name is the instance, not the kind ('...foo::bar' -> '…')
      - everything after the first colon is instance detail
        ("Invalid input for unop: cast<...>" -> "Invalid input for unop")
    Digits are left alone, so curve25519 stays curve25519.
    """
    m = re.sub(r"'[^']*'", "'…'", msg.strip())
    return m.split(":")[0].strip()


def load_tsv(path: Path):
    if not path.exists():
        return []
    return [ln.split("\t") for ln in path.read_text().splitlines() if ln]


def main() -> int:
    out = Path(sys.argv[1]).resolve()
    root = Path(__file__).resolve().parent.parent

    pins = {}
    for line in (root / "repos.lock").read_text().splitlines():
        fields = line.split()
        if fields and not fields[0].startswith("#") and len(fields) == 3:
            pins[fields[0]] = fields[2]

    targets = load_tsv(out / "targets.tsv")            # status repo crate name
    proves = load_tsv(out / "proves.tsv")              # name theorem item
    runs = {r[0]: r for r in load_tsv(out / "run.tsv")}  # name crc csec arc asec

    by_target = {}

    for status, repo, crate, name in targets:
        llbc = out / f"{name}.llbc"
        dest = out / name

        # The filesystem, not the exit code, is the ground truth for success.
        # Charon exits 0 with errors reported; Aeneas exits 0 having written
        # nothing. Both facts are recorded and neither is inferred from the other.
        lean_files = sorted(p.name for p in dest.glob("*.lean")) if dest.is_dir() else []

        charon_lines = read_log(out / f"charon-{name}.log")
        charon_errors = [ln for ln in charon_lines if CHARON_ERR.match(ln)]

        # Aeneas can print several [Error] fragments on one physical line when
        # the progress bar redraws mid-message. Splitting on the marker recovers
        # each one; findall with a greedy tail would merge them.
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

        # *External_Template.lean is where Aeneas names everything it could not
        # translate and expects us to supply. Every `axiom` here is a line item
        # in the trusted surface and needs a Step-2 classification.
        axioms = []
        for tpl in sorted(dest.glob("*External_Template.lean")) if dest.is_dir() else []:
            for ln in read_log(tpl):
                if ln.startswith("axiom "):
                    axioms.append(ln.strip())

        # Split the trusted surface by WHY the item is external. Both kinds
        # arrive as an `axiom` in the same template, but they are different
        # decisions and a reviewer treats them differently:
        #   chosen       - matches an --opaque pattern from scope.toml, i.e. we
        #                  decided not to translate it. Deliberate boundary.
        #   unclassified - everything else. Either Aeneas could not handle the
        #                  construct, or Charon had no body to give it (syscalls,
        #                  extern items). Both need triage; the axiom name alone
        #                  cannot tell them apart, so the report does not guess.
        rxs = [charon_pattern_to_regex(p)
               for p in opaque_patterns(out / "args" / f"{name}.txt")]
        ax_chosen, ax_other = [], []
        for a in sorted(set(axioms)):
            m = AXIOM_NAME.match(a)
            item = m.group(1) if m else ""
            (ax_chosen if any(r.match(item) for r in rxs) else ax_other).append(a)

        # IMPORTANT: File count is not coverage.
        # Aeneas emits `def f ... := do sorry` for a definition it could not
        # translate, and bare `sorry` in the field slots
        # of a trait instance it could not complete. Both look like output on
        # disk and are worth nothing: a target can show four Lean files where
        # every body is a stub. Counting them is the difference between "emitted
        # Lean" and "has a model".
        n_defs, sorry_names, bare_sorry = 0, [], 0
        for f in (sorted(dest.glob("*.lean")) if dest.is_dir() else []):
            if f.name.endswith("External_Template.lean"):
                continue
            txt = f.read_text(errors="replace")
            bare_sorry += len(re.findall(r"^\s*sorry\s*$", txt, re.M))
            for block in re.split(r"\n(?=/--)", txt):
                m = re.search(r"\bdef\s+\n?\s*([A-Za-z0-9_.]+)", block)
                if not m:
                    continue
                n_defs += 1
                if re.search(r"^\s*sorry\s*$", block, re.M):
                    sorry_names.append(m.group(1))

        run = runs.get(name, [name, "?", "0", "-", "0"])

        if status != "extracting":
            verdict = f"skip:{status or 'unset'}"
        elif run[1] == "notrun":
            verdict = "not-run"
        elif not llbc.exists():
            verdict = "no-llbc"        # Charon produced nothing: hard blocker
        elif not lean_files:
            verdict = "no-lean"        # Aeneas crashed: hard blocker
        elif n_defs and len(sorry_names) == n_defs:
            verdict = "stub"           # files exist, every body is a sorry
        elif aeneas_msgs or charon_errors:
            verdict = "partial"        # Lean exists, but with holes
        else:
            verdict = "clean"

        by_target[name] = dict(
            status=status, repo=repo, crate=crate, verdict=verdict,
            llbc_bytes=llbc.stat().st_size if llbc.exists() else 0,
            lean_files=lean_files,
            n_defs=n_defs, sorry_names=sorted(sorry_names), bare_sorry=bare_sorry,
            charon_errors=charon_errors,
            aeneas_msgs=aeneas_msgs,
            skipped_bodies=skipped_bodies,
            axioms=sorted(set(axioms)),
            ax_chosen=ax_chosen, ax_other=ax_other,
            charon_secs=run[2], aeneas_secs=run[4],
        )

    # ---- summary.tsv --------------------------------------------------------
    # Deliberately boring and column-stable: this is the file CI diffs to catch a
    # regression (docs/m0.md Step 6 proposes committing extraction output and
    # running `git diff --exit-code`). Wall times are excluded because they are
    # not reproducible and would make every diff noisy.
    rows = ["name\tstatus\tllbc_bytes\tlean_files\tdefs\tsorry_defs"
            "\tcharon_errors\taeneas_errors"
            "\tskipped_bodies\taxioms\tax_chosen\tax_unclassified\tverdict"]
    for name, t in by_target.items():
        rows.append("\t".join([
            name, t["status"], str(t["llbc_bytes"]), str(len(t["lean_files"])),
            str(t["n_defs"]), str(len(t["sorry_names"])),
            str(len(t["charon_errors"])), str(len(t["aeneas_msgs"])),
            str(len(t["skipped_bodies"])), str(len(t["axioms"])),
            str(len(t["ax_chosen"])), str(len(t["ax_other"])), t["verdict"],
        ]))
    (out / "summary.tsv").write_text("\n".join(rows) + "\n")

    # ---- GAPS.md ------------------------------------------------------------
    L = []
    w = L.append

    w("# Translation-gap inventory")
    w("")
    w("Generated by `scripts/gap-report.py` from a `scripts/extract-full.sh` run.")
    w("Scope is `verification/scope.toml`; reviewed decisions live in")
    w("[`GAP-DECISIONS.md`](GAP-DECISIONS.md). Reproduce with")
    w("`scripts/extract-full.sh OUT_DIR` using the pinned inputs below.")
    w("")
    w("| Input | Commit |")
    w("| --- | --- |")
    for name in ("zk-elgamal-proof", "token-2022", "charon", "aeneas"):
        w(f"| `{name}` | `{pins.get(name, 'missing')}` |")
    w("")
    w("The entries below are raw observations, not final classifications. Initial")
    w("provisional decisions are kept in `GAP-DECISIONS.md`; most items remain")
    w("unresolved. M0 Step 2 requires every residual in-scope gap to be marked")
    w("*axiomatized* (backed by differential tests against reference vectors) or")
    w("*hand-modeled* (with a refinement obligation back to source), then frozen")
    w("with Solana before A1/B1 begin.")
    w("")
    # Rendered relative to the file's own directory. `extract-full.sh` moves
    # the generated GAPS.md back to $ROOT/docs.
    w("![Extraction pipeline: Rust to LLBC via Charon, LLBC to Lean via Aeneas, "
      "with untranslated items resolved as axiomatised or hand-modelled]"
      "(charon_aeneas_gap_resolution_chain.png)")
    w("")

    # Section 1: the run itself. This has to come first - every count below is
    # meaningless for a target that emitted no Lean.
    w("## 1. Run summary")
    w("")
    w("`verdict`: `clean` = Lean emitted, no errors; `partial` = Lean emitted with")
    w("holes; `stub` = files emitted but every definition is a `sorry`; `no-lean` =")
    w("Aeneas produced nothing; `no-llbc` = Charon produced nothing. The last three")
    w("are hard blockers.")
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
               if t["verdict"] in ("no-llbc", "no-lean", "stub")]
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
    for name, theorem, item in proves:
        v = by_target.get(name, {}).get("verdict", "?")
        w(f"| {theorem} | `{name}` | {v} | {item} |")
    w("")

    unmapped = [n for n, t in by_target.items()
                if t["status"] == "extracting" and not any(p[0] == n for p in proves)]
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
