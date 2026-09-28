#!/usr/bin/env bash
# Fetch just the Mathlib oleans this project needs, rather than all of Mathlib:
# `lake exe cache get` is given the modules imported by our Lean sources and by the
# Aeneas Lean backend, and downloads their transitive closure (~16% of Mathlib).
#
# Usage: fetch-mathlib-cache.sh [--list]
#   --list   print the module list instead of fetching it (CI keys its cache off this)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
AENEAS_LEAN="$ROOT/vendor/aeneas/backends/lean"
export PATH="$HOME/.elan/bin:$PATH"

# The Aeneas Lean backend (vendor/, from fetch-repos.sh) imports Mathlib modules of its own.
# Without it the list would be incomplete, and so would the fetch and CI's cache key.
if [ ! -d "$AENEAS_LEAN" ]; then
  echo "error: $AENEAS_LEAN is missing: run scripts/fetch-repos.sh first" >&2
  exit 1
fi

# Our own sources are tracked; the Aeneas backend's are not.
lean_sources() {
  git -C "$ROOT" ls-files '*.lean' | while IFS= read -r file; do
    printf '%s\n' "$ROOT/$file"
  done
  # Prune .lake: a build inside the backend would put all of Mathlib's sources there.
  find "$AENEAS_LEAN" -name .lake -prune -o -name '*.lean' -type f -print
}

list_mathlib_imports() {
  lean_sources |
    while IFS= read -r file; do
      # Lean imports, allowing the module-system forms (`public import`, `import all`).
      awk '
        /^[[:space:]]*([a-z]+[[:space:]]+)*import[[:space:]]/ {
          sub(/[[:space:]]*--.*/, "")
          sub(/^[[:space:]]*([a-z]+[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?/, "")
          if ($1 == "Mathlib" || $1 ~ /^Mathlib(\.[A-Za-z0-9_]+)+$/) {
            print $1
          }
        }
      ' "$file"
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
      echo "error: no Mathlib imports found in the Lean sources" >&2
      exit 1
    fi

    echo "Fetching Mathlib cache for:"
    printf '  %s\n' "${modules[@]}"
    (cd "$ROOT" && lake exe cache get "${modules[@]}")
    ;;
  *)
    echo "usage: $0 [--list]" >&2
    exit 2
    ;;
esac
