#!/usr/bin/env bash
# =============================================================================
# scripts/extract-full.sh - M0 Step 2: run the source under verification through
# Charon + Aeneas, and regenerate the translation-gap inventory.
#
#   Usage: scripts/extract-full.sh [OUT_DIR]
#          # OUT_DIR defaults to a temp dir; llbcs are large and regenerable, so
#          # they deliberately do not live in the repo.
#
#   Env:   EXTRACT_STRICT=1   exit non-zero if any target failed to emit Lean.
#                             (this is useful for CI runs once the expected set is green
#                               - see docs/m0.md Step 6.)
#          EXTRACT_ONLY=name1,name2
#                             run only these targets. Everything else is marked
#                             "not run" rather than silently missing, so a
#                             partial run never masquerades as a full one.
#
# WHAT THIS IS FOR
# ----------------
# M0 Step 2 asks for one artifact: an enumeration of every place the Rust falls
# outside Aeneas's supported safe-Rust subset, each gap classified as
# "axiomatized" or "hand-modeled", frozen with the Solana team before A1/B1
# begin (docs/m0.md, Step 2 + Step 7).
#
# This script produces the *raw material* for that classification. It does not
# classify - the calssification is a human judgement we need to make. What this
# script must do is make the raw material honest:
#
#   1. run every in-scope target,
#   2. say, per target, whether it produced Lean at all,
#   3. attribute every gap to the target it came from,
#   4. name the external items the Lean model will rest on (the trusted surface).
#
# PIPELINE SHAPE
# --------------
#   verification/scope.toml   the source of truth for WHAT is translated
#           |
#           v  (parsed once, into per-target argument files)
#   Charon (rustc plugin)  ->  <target>.llbc          low-level borrow calculus
#           |
#           v
#   Aeneas -backend lean   ->  <target>/*.lean        pure functional model
#           |                  <target>/*External_Template.lean
#           |                                          <- the trusted surface
#           v
#   scripts/gap-report.py  ->  GAPS.md + summary.tsv
#
# Extraction is slow-ish. Report generation is super fast + it's also helpful to be
# able to iterate on the report generation independently to surface more data from
# the extraction as we dig deeper in the code (unless we need to output more
# context from the extraction - we don't need to re-run the extraction everytime we
# want to re-generate the GAPS.md file).
# So, we split concerns here. Each task (extraction vs report generation) lives in
# its own file.
#
# We can now re-run:
# `scripts/gap-report.py OUT_DIR` against an existing run to change the report
# without re-extracting anything.
# =============================================================================

set -euo pipefail

# --- 0. Locations ------------------------------------------------------------
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CHARON="$ROOT/vendor/charon/bin/charon"
AENEAS="$ROOT/vendor/aeneas/bin/aeneas"
SCOPE="$ROOT/verification/scope.toml"
REPORT="$ROOT/scripts/gap-report.py"
OUT="${1:-${TMPDIR:-/tmp}/ct-extract-full}"

# --- 1. Toolchain environment ------------------------------------------------
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"

if [ "$(uname -s)" = Darwin ] && command -v brew >/dev/null 2>&1; then
  brew_bin="$(brew --prefix)/bin"; export PATH="$brew_bin:$PATH"
fi

eval "$(opam env --switch=ct-verification 2>/dev/null)" || true

# --- 2. Preconditions --------------------------------------------------------
# Fail loudly and early with an actionable message.
[ -x "$CHARON" ] && [ -x "$AENEAS" ] || { echo "run scripts/setup-toolchain.sh first" >&2; exit 1; }
[ -f "$SCOPE" ]  || { echo "missing $SCOPE" >&2; exit 1; }
[ -f "$REPORT" ] || { echo "missing $REPORT" >&2; exit 1; }

# --- 3. Output directory -----------------------------------------------------
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
ARGS_DIR="$OUT/args"          # per-target Charon argument files (see step 6)
mkdir -p "$ARGS_DIR"

# --- 4. Vendored sources -----------------------------------------------------
"$ROOT/scripts/fetch-repos.sh"

# --- 5. Stack limit ----------------------------------------------------------
# Charon's traversal recurses deeply on token-2022's program crate; the default
# 8MB stack overflows.
ulimit -s 65520 2>/dev/null || true

# --- 6. scope.toml -> per-target argument files ------------------------------
# Why a separate parse step at all: scope.toml is the authoritative selection,
# and its override semantics (`opaque` replaces [defaults].opaque, `opaque_extra`
# always appends) are easy to get subtly wrong. Doing it once, in one place, with
# validation, means an error in scope.toml is a clear message here rather than a
# mysterious 200-error Aeneas log later.
#
# Why one file per target instead of a space-joined flag string: the old version
# rebuilt the argument vector with `read -ra`, which word-splits. That imposed a
# "patterns must not contain spaces" rule on scope.toml, enforced only by a
# comment. Writing one argument per line and reading it back line-wise removes
# the restriction entirely and makes the exact Charon invocation for any target
# inspectable after the fact (`cat $OUT/args/<name>.txt`).
#
# The comma restriction on `start_from` is real and still validated: Charon
# comma-splits that flag's value itself.
python3 - "$SCOPE" "$OUT" <<'PY'
import sys, tomllib
from pathlib import Path

scope, out = Path(sys.argv[1]), Path(sys.argv[2])
data = tomllib.loads(scope.read_text())
defaults = data.get("defaults", {})

targets, proves, seen = [], [], set()

for t in data.get("target", []):
    name = t.get("name") or t["crate"].replace("/", "-")
    if name in seen:
        sys.exit(f"scope.toml: duplicate target name {name!r}")
    seen.add(name)

    args = []

    # --start-from: EXACTLY the roots of the translation. Everything reachable
    # from these is translated; everything else stays external. This is what
    # bounds each llbc.
    for p in t.get("start_from", []):
        if "," in p:
            sys.exit(f"scope.toml [{name}]: --start-from comma-splits; {p!r} must not contain ','")
        args += ["--start-from", p]

    for key in ("opaque", "exclude", "include"):
        pats = t.get(key, defaults.get(key, [])) + t.get(key + "_extra", [])
        for p in pats:
            args += ["--" + key, p]

    (out / "args" / f"{name}.txt").write_text("".join(a + "\n" for a in args))
    targets.append((t.get("status", ""), t["repo"], t["crate"], name))

    # `proves` maps theorem ids (docs/full-proposal.md A1-B3) to source items.
    # Carried through to the report so the inventory can be read as "which
    # theorems does this run actually unblock", which is the question the freeze
    # gate asks. Targets with only a `track` field and no `proves` show up as
    # unmapped - deliberately visible, since that mapping must be pinned before
    # the freeze too.
    for pr in t.get("proves", []):
        proves.append((name, pr.get("theorem", "?"), pr.get("item", "")))

(out / "targets.tsv").write_text("".join("\t".join(r) + "\n" for r in targets))
(out / "proves.tsv").write_text("".join("\t".join(r) + "\n" for r in proves))
PY

# --- 7. Extraction loop ------------------------------------------------------
# run.tsv is this loop's only output besides the logs: one row per target
# recording exit codes and wall time. Truncated at the start so a re-run in a
# reused OUT dir cannot accumulate rows from previous runs.
: > "$OUT/run.tsv"

echo "==> targets in scope.toml:"
awk -F'\t' '{printf "    [%-12s] %s (%s)\n", $1, $4, $3}' "$OUT/targets.tsv"
echo

only="${EXTRACT_ONLY:-}"

while IFS=$'\t' read -r st repo crate name; do

  if [ "$st" != extracting ]; then
    printf '%s\t%s\t%s\t%s\t%s\n' "$name" "skip:$st" "0" "-" "0" >> "$OUT/run.tsv"
    echo "==> skip ($st): $name"
    continue
  fi

  # EXTRACT_ONLY filter. Recorded as an explicit state rather than skipped
  # silently, so the report can say "not run" instead of "failed".
  if [ -n "$only" ] && ! printf '%s' ",$only," | grep -q ",$name,"; then
    printf '%s\t%s\t%s\t%s\t%s\n' "$name" "notrun" "0" "-" "0" >> "$OUT/run.tsv"
    echo "==> not run (EXTRACT_ONLY): $name"
    continue
  fi

  echo "==> extract: $name"

  # Clear BOTH the llbc and the Lean output directory before the run.
  rm -f "$OUT/$name.llbc"
  rm -rf "${OUT:?}/${name:?}"

  # Read the argument vector one flag per line.
  args=("--preset=aeneas")
  while IFS= read -r a; do args+=("$a"); done < "$ARGS_DIR/$name.txt"

  c0=$(date +%s)
  ( cd "$ROOT/vendor/$repo/$crate" \
      && "$CHARON" cargo "${args[@]}" --dest-file "$OUT/$name.llbc" -- --locked ) \
    > "$OUT/charon-$name.log" 2>&1 < /dev/null || true
  crc=$?
  c1=$(date +%s)

  arc="-"; a0=0; a1=0
  if [ -f "$OUT/$name.llbc" ]; then
    mkdir -p "$OUT/$name"
    # -split-files makes Aeneas emit Types/Funs separately AND, crucially,
    # *External_Template.lean for every opaque or unresolvable item. Those
    # templates ARE the trusted surface: each `axiom` in them is something the
    # development assumes rather than proves, and each must be classified
    # (axiomatize-with-differential-tests vs hand-model-with-refinement-proof)
    # before the freeze.
    a0=$(date +%s)
    "$AENEAS" -backend lean -split-files "$OUT/$name.llbc" -dest "$OUT/$name" \
      > "$OUT/aeneas-$name.log" 2>&1 < /dev/null || true
    arc=$?
    a1=$(date +%s)
  fi

  printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$crc" "$((c1-c0))" "$arc" "$((a1-a0))" >> "$OUT/run.tsv"

  leanc=$(find "$OUT/$name" -name '*.lean' 2>/dev/null | wc -l | tr -d ' ')
  if [ ! -f "$OUT/$name.llbc" ]; then
    echo "    FAIL charon: no llbc emitted"
  elif [ "$leanc" -eq 0 ]; then
    echo "    FAIL aeneas: llbc present, no Lean emitted"
  else
    echo "    ok: $leanc Lean file(s)"
  fi

done < "$OUT/targets.tsv"

# --- 8. Report ---------------------------------------------------------------
# Separate program, separately runnable. See scripts/gap-report.py for what it
# derives and why. It reads targets.tsv / proves.tsv / run.tsv and the logs, and
# writes GAPS.md (for humans) and summary.tsv (for machines
# and for `git diff` - docs/m0.md Step 6 proposes committing the extraction
# output and having CI diff it, which needs a stable, "diffable" summary).
echo
python3 "$REPORT" "$OUT"

echo "==> models in $OUT/<target>/"
echo "==> report  $OUT/GAPS.md   (summary: $OUT/summary.tsv)"

# Opt-in hard failure for CI. Off by default because during M0 the whole point
# is to survey the failures, not to be stopped by them.
if [ "${EXTRACT_STRICT:-0}" = 1 ]; then
  if grep -qE '	(no-llbc|no-lean)$' "$OUT/summary.tsv"; then
    echo "!! EXTRACT_STRICT: at least one target emitted no Lean" >&2
    exit 1
  fi
fi

# GAPS.md's canonical home is docs/ (committed, CI-diffable per docs/m0.md Step
# 6). The OUT_DIR copy stays next to the logs it describes; the diagram is
# copied alongside it so the image link resolves in both places.
cp "$OUT/GAPS.md" "$ROOT/docs/GAPS.md"
cp "$ROOT/docs/charon_aeneas_gap_resolution_chain.png" "$OUT/" 2>/dev/null || true