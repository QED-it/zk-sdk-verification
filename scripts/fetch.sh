#!/usr/bin/env bash
# Fetch the pinned inputs:
#   repos ..... vendor/: shallow clones of the repos.lock commits, then patches/pre/<name>/*.patch,
#               the committed pre-extraction fixes, applied in sorted order
#   mathlib ... the Mathlib oleans our Lean sources and the Aeneas Lean backend import, with their
#               closure (~1/6 of Mathlib), via `lake exe cache get`
#
# Usage:
#   fetch.sh repos
#     Clones only a missing checkout: one off its pin is an error, as re-cloning would delete
#     the builds inside it. Every run resets each checkout and re-applies patches/pre/,
#     discarding local edits to tracked files in vendor/.
#   fetch.sh mathlib [--list]
#     --list: print the module list instead of fetching it (CI keys its cache off this).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VENDOR="$ROOT/vendor"
AENEAS_LEAN="$VENDOR/aeneas/backends/lean"

usage() { echo "usage: $0 repos | mathlib [--list]" >&2; exit 2; }

# Reset checkout $1, then apply patches/pre/$2/ in sorted order. The reset drops the last run's
# patches, so a deleted one cannot linger, but keeps untracked build output (target/, bin/).
# `git apply`, as for the post-patches in extract.py: portable and all-or-nothing, so upstream
# drift cannot half-patch a checkout. `--index` stages new files too, so `git reset --hard`
# undoes every patch (here, and in CI's unpatched run).
apply_patches() {
  git -C "$1" reset -q --hard
  # `|| continue`, not `&&`: the loop's last command, so a false test would `set -e` us out.
  for patch in "$ROOT/patches/pre/$2"/*.patch; do
    [ -f "$patch" ] || continue
    git -C "$1" apply --index -p1 "$patch"
    echo "ok   $2: applied $(basename "$patch")"
  done
}

fetch_repos() {
  [ "$#" = 0 ] || usage
  mkdir -p "$VENDOR"
  while read -r name url sha; do
    case "$name" in "" | \#*) continue ;; esac
    dir="$VENDOR/$name"
    if [ ! -e "$dir" ]; then
      echo "fetch $name @ $sha"
      git init -q "$dir"
      git -C "$dir" remote add origin "$url"
      git -C "$dir" fetch -q --depth 1 origin "$sha"
      git -C "$dir" checkout -q FETCH_HEAD
    fi
    have="$(git -C "$dir" rev-parse -q --verify HEAD 2>/dev/null || true)"
    if [ "$have" != "$sha" ]; then
      echo "error: vendor/$name is at ${have:-no commit}, not its pin: rm -rf it, then re-run" >&2
      exit 1
    fi
    echo "ok   $name @ $sha"
    apply_patches "$dir" "$name"
  done < "$ROOT/repos.lock"
}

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

fetch_mathlib() {
  export PATH="$HOME/.elan/bin:$PATH"
  # The Aeneas Lean backend (vendor/, from `fetch.sh repos`) imports Mathlib modules of its own.
  # Without it the list would be incomplete, and so would the fetch and CI's cache key.
  if [ ! -d "$AENEAS_LEAN" ]; then
    echo "error: $AENEAS_LEAN is missing: run scripts/fetch.sh repos first" >&2
    exit 1
  fi

  case "${1:-}" in
    --list) list_mathlib_imports ;;
    "")
      modules=()
      while IFS= read -r m; do modules+=("$m"); done < <(list_mathlib_imports)
      # With no modules, `cache get` would fetch all of Mathlib.
      [ "${#modules[@]}" -gt 0 ] || { echo "error: no Mathlib imports found" >&2; exit 1; }
      echo "Fetching Mathlib cache for:"
      printf '  %s\n' "${modules[@]}"
      (cd "$ROOT" && lake exe cache get "${modules[@]}")
      ;;
    *) usage ;;
  esac
}

case "${1:-}" in
  repos) shift; fetch_repos "$@" ;;
  mathlib) shift; fetch_mathlib "$@" ;;
  *) usage ;;
esac
