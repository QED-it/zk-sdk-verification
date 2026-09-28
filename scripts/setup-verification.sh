#!/usr/bin/env bash
# Warm the Lean side and build the proofs against a fresh extraction:
#   - Mathlib ........... the oleans we and Aeneas import (fetch-mathlib-cache.sh)
#   - Aeneas Lean lib ... vendor/aeneas/backends/lean, compiled once (the slow step)
#   - extraction ........ every scope in scopes/, synced into libs/ (extract.py --no-publish)
#   - lake build ........ libs/: specs, extracted model, bridges, kernel-checked
#
# Prerequisites: scripts/setup-toolchain.sh has run (vendor/ and the Charon + Aeneas
# binaries), and elan is installed. When a commit in repos.lock changes, re-run setup-toolchain.sh
# then setup-verification.sh; otherwise a plain `lake build` is enough.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

"$ROOT/scripts/fetch-mathlib-cache.sh"  # the Mathlib oleans we and Aeneas import
lake build Aeneas      # warm the Aeneas Lean library (the slow one-time compile)

# The bridges import the extracted model, so it is a build input. Needs step 1's binaries.
for f in "$ROOT"/scopes/*.toml; do
  python3 "$ROOT/scripts/extract.py" --scope "$(basename "$f" .toml)" --no-publish
done

lake build             # the spec and the extracted model
