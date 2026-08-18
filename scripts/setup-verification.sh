#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/verification"
export PATH="$HOME/.elan/bin:$PATH"

"$ROOT/scripts/fetch-mathlib-cache.sh"  # the Mathlib oleans we and Aeneas import
lake build Aeneas      # warm the Aeneas Lean library (the slow one-time compile)
lake build             # the spec (default target)
lake build ct-differential # executable boundary/model comparison runner
