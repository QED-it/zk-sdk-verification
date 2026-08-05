#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
VERIFY="$ROOT/verification"

list_mathlib_imports() {
  git -C "$ROOT" ls-files '*.lean' |
    while IFS= read -r file; do
      awk '
        /^[[:space:]]*import[[:space:]]/ {
          sub(/^[[:space:]]*import[[:space:]]+/, "")
          sub(/[[:space:]]*--.*/, "")
          for (i = 1; i <= NF; i++) {
            if ($i == "Mathlib" || $i ~ /^Mathlib(\.[A-Za-z0-9_]+)+$/) {
              print $i
            }
          }
        }
      ' "$ROOT/$file"
    done |
    LC_ALL=C sort -u
}

case "${1:-fetch}" in
  --list)
    list_mathlib_imports
    ;;
  fetch)
    modules=()
    while IFS= read -r module; do
      [ -n "$module" ] && modules+=("$module")
    done < <(list_mathlib_imports)

    if [ "${#modules[@]}" -eq 0 ]; then
      echo "error: no Mathlib imports found in tracked Lean sources" >&2
      exit 1
    fi

    echo "Fetching Mathlib cache for:"
    printf '  %s\n' "${modules[@]}"
    (cd "$VERIFY" && lake exe cache get "${modules[@]}")
    ;;
  *)
    echo "usage: $0 [--list]" >&2
    exit 2
    ;;
esac
