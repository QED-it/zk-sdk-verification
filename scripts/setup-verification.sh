#!/usr/bin/env bash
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