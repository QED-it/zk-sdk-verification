#!/usr/bin/env bash
# Materialize vendor/ from pinned, verified inputs:
#   - repos.lock ................. git repos fetched shallow at exact commits (--depth 1, single ref)
#   - patches/pre/<name>/*.patch . committed pre-extraction source fixes, applied in sorted
#                                  order right after checkout - one file per gap, named for
#                                  what it fixes
#
# Usage: fetch-repos.sh [name ...] - with names, only those repos.lock entries are
# materialized (CI fetches just its subset); with none, all of them.
# Idempotent: repos already at their pinned commit and already-applied patches are skipped.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/repos.lock"
VENDOR="$ROOT/vendor"

# Requested subset, space-padded (" a b ") for substring matching; empty means "everything".
WANT=""
[ "$#" -gt 0 ] && WANT=" $* "

wanted() {
  [ -z "$WANT" ] && return 0
  case "$WANT" in *" $1 "*) return 0 ;; esac
  return 1
}

mkdir -p "$VENDOR"

sha256() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1; }

# Apply $2 inside tree $1 unless already applied (reverse-apply succeeding == applied).
apply_patch() {
  if git -C "$1" apply --reverse --check "$2" 2>/dev/null; then
    echo "ok   $(basename "$1"): $(basename "$2") (already applied)"
  else
    git -C "$1" apply "$2"
    echo "ok   $(basename "$1"): applied $(basename "$2")"
  fi
}

while read -r name url sha; do
  [ -z "${name:-}" ] && continue
  case "$name" in \#*) continue ;; esac
  wanted "$name" || continue

  dir="$VENDOR/$name"
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" = "$sha" ]; then
    echo "ok   $name @ $sha (cached)"
  else
    echo "fetch $name @ $sha"
    rm -rf "$dir"
    git init -q "$dir"
    git -C "$dir" remote add origin "$url"
    git -C "$dir" fetch -q --depth 1 origin "$sha"
    git -C "$dir" checkout -q FETCH_HEAD

    got="$(git -C "$dir" rev-parse HEAD)"
    [ "$got" = "$sha" ] || { echo "ERROR: $name is at $got, expected $sha" >&2; exit 1; }
    echo "ok   $name @ $sha"
  fi
  # `|| continue`, not `&&`: the outer loop's last command, so a false test would `set -e` us out.
  for patch in "$ROOT/patches/pre/$name"/*.patch; do
    [ -f "$patch" ] || continue
    apply_patch "$dir" "$patch"
  done
done < "$LOCK"
