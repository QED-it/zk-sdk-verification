#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/verification"
export PATH="$HOME/.elan/bin:$PATH"

lake exe cache get     # Mathlib oleans
lake build Aeneas      # warm the Aeneas Lean library (the slow one-time compile)
lake build             # the spec (default target)
