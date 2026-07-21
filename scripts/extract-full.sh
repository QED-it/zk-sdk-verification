#!/usr/bin/env bash
# Run the source under verification through Charon + Aeneas and consolidate a
# translation-gap inventory (M0 Step 2). verification/scope.toml is the single source of
# truth for WHAT is translated; only its `status = "extracting"` targets run here. Why it's
# a curated selection and not whole crates: see docs/m0.md.
#   Usage: scripts/extract-full.sh [OUT_DIR]   # defaults to a temp dir; llbcs can be huge
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CHARON="$ROOT/vendor/charon/bin/charon"
AENEAS="$ROOT/vendor/aeneas/bin/aeneas"
SCOPE="$ROOT/verification/scope.toml"
OUT="${1:-${TMPDIR:-/tmp}/ct-extract-full}"

export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [ "$(uname -s)" = Darwin ] && command -v brew >/dev/null 2>&1; then
  brew_bin="$(brew --prefix)/bin"; export PATH="$brew_bin:$PATH"
fi
eval "$(opam env --switch=5.3.0 2>/dev/null)" || true

[ -x "$CHARON" ] && [ -x "$AENEAS" ] || { echo "run scripts/setup-toolchain.sh first" >&2; exit 1; }
[ -f "$SCOPE" ] || { echo "missing $SCOPE" >&2; exit 1; }
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"   # --dest-file is resolved after cd'ing into the vendor crate

# Charon recurses deeply on token-2022's program crate; the default 8MB stack overflows.
ulimit -s 65520 2>/dev/null || true

# token-2022 host-build fixes (rationale in docs/m0.md), re-applied after any re-fetch:
# a [patch] so everything builds from the vendored zk-elgamal-proof checkout, an spl-pod
# copy with its unused zk-sdk 4.0.0 dep swapped out (keeps a single zk-sdk lineage;
# upstreaming that swap is a freeze-agenda item), and cdylib dropped where it cannot link.
T22="$ROOT/vendor/token-2022"
POD="$ROOT/vendor/patched/spl-pod-0.7.3"
if [ -d "$T22" ]; then
  if [ ! -d "$POD" ]; then
    echo "==> vendoring spl-pod 0.7.3 (zk-sdk 4.0.0 dep swapped to zk-sdk-pod)"
    mkdir -p "$POD"
    curl -sfL https://static.crates.io/crates/spl-pod/spl-pod-0.7.3.crate | tar xz -C "$POD" --strip-components 1
  fi
  if ! grep -q '^\[patch.crates-io\]' "$T22/Cargo.toml"; then
    echo "==> patching token-2022 to build from the vendored zk-elgamal-proof crates"
    cat >> "$T22/Cargo.toml" <<'EOF'

[patch.crates-io]
solana-zk-sdk = { path = "../zk-elgamal-proof/zk-sdk" }
solana-zk-sdk-pod = { path = "../zk-elgamal-proof/zk-sdk-pod" }
solana-zk-elgamal-proof-interface = { path = "../zk-elgamal-proof/interface" }
spl-pod = { path = "../patched/spl-pod-0.7.3" }
EOF
  fi
  python3 - "$T22" "$POD" <<'PY'
import pathlib, sys
t22, pod = map(pathlib.Path, sys.argv[1:])
def fix(path, old, new):   # idempotent: replace() is a no-op once applied
    path.write_text(path.read_text().replace(old, new))
# spl-pod's zk-sdk types moved to zk-sdk-pod upstream; same [u8;32] transparent wrapper
fix(pod / "Cargo.toml", '[dependencies.solana-zk-sdk]\nversion = "4.0.0"',
                        '[dependencies.solana-zk-sdk-pod]\nversion = "0.1.2"')
fix(pod / "src/optional_keys.rs", "solana_zk_sdk::encryption::pod::elgamal::PodElGamalPubkey",
                                  "solana_zk_sdk_pod::encryption::elgamal::PodElGamalPubkey")
# the program crate's own cdylib cannot host-link; the rlib Charon reads is unchanged
fix(t22 / "program/Cargo.toml", 'crate-type = ["cdylib", "lib"]', 'crate-type = ["lib"]')
PY
fi

# scope.toml -> TSV: status \t repo \t crate \t name \t charon flags (space-joined; patterns
# never contain spaces). `name` is the unique per-target output id (many targets share one
# crate); each of opaque/exclude/include defaults to [defaults].<key> unless the target
# overrides it, and `<key>_extra` always appends.
targets="$(python3 - "$SCOPE" <<'PY'
import sys, tomllib
data = tomllib.load(open(sys.argv[1], "rb"))
d = data.get("defaults", {})
for t in data.get("target", []):
    name = t.get("name") or t["crate"].replace("/", "-")
    flags = [f for p in t.get("start_from", []) for f in ("--start-from", p)]
    for key in ("opaque", "exclude", "include"):
        pats = t.get(key, d.get(key, [])) + t.get(key + "_extra", [])
        flags += [f for p in pats for f in ("--" + key, p)]
    print("\t".join([t.get("status", ""), t["repo"], t["crate"], name, " ".join(flags)]))
PY
)"

echo "==> targets in scope.toml:"
awk -F'\t' '{printf "    [%-12s] %s (%s)\n", $1, $4, $3}' <<< "$targets"

while IFS=$'\t' read -r st repo crate name flags; do
  [ "$st" = extracting ] || { echo "==> skip ($st): $name"; continue; }
  echo "==> extract: $name"
  read -ra args <<< "--preset=aeneas $flags"
  rm -f "$OUT/$name.llbc"   # a failed Charon run must not leave Aeneas a stale llbc to reuse
  ( cd "$ROOT/vendor/$repo/$crate" && "$CHARON" cargo "${args[@]}" --dest-file "$OUT/$name.llbc" ) \
    > "$OUT/charon-$name.log" 2>&1 || true
  if [ -f "$OUT/$name.llbc" ]; then
    rm -rf "${OUT:?}/${name:?}"; mkdir -p "$OUT/$name"
    "$AENEAS" -backend lean -split-files "$OUT/$name.llbc" -dest "$OUT/$name" > "$OUT/aeneas-$name.log" 2>&1 || true
  fi
done <<< "$targets"

# Consolidate gaps. Every grep may match nothing, so guard it (set -e + pipefail would abort).
{
  echo "# Translation-gap inventory"; echo
  echo "From verification/scope.toml; classification in docs/m0.md."; echo
  echo "## Charon-level gaps (per target)"
  for f in "$OUT"/charon-*.log; do
    [ -f "$f" ] || continue
    n=$(grep -acE '^error(\[[A-Z0-9]+\])?:' "$f" || true)
    [ "${n:-0}" -gt 0 ] && echo "- $(basename "$f" .log): $n error(s)"
  done
  echo; echo "## Aeneas-level gap kinds (deduplicated)"
  # LC_ALL=C + grep -a: logs hold non-UTF-8/NUL bytes (abort BSD sed, trip grep's binary
  # detection). tr \r: progress-bar redraws glue [Error] lines mid-line, so match anywhere.
  cat "$OUT"/aeneas-*.log 2>/dev/null | LC_ALL=C tr '\r' '\n' \
    | LC_ALL=C sed $'s/\x1b\\[[0-9;?]*[A-Za-z]//g' \
    | LC_ALL=C grep -aoE '\[Error\].*' | tr -d '0-9' | sort | uniq -c | sort -rn || true
  echo; echo "## External items to hand-model (FunsExternal templates)"
  grep -haE '^axiom ' "$OUT"/*/FunsExternal_Template.lean 2>/dev/null | sort -u || true
} > "$OUT/GAPS.md"

echo "==> done. Models in $OUT/<target>/, gaps in $OUT/GAPS.md"
