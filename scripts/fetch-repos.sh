#!/usr/bin/env bash
# Materialize vendor/ from pinned, verified inputs:
#   - repos.lock ................. git repos fetched shallow at exact commits (--depth 1, single ref)
#   - patches/pre/<name>/*.patch . committed pre-extraction source fixes, applied in sorted
#                                  order right after checkout - one file per gap, named for
#                                  what it fixes
#
# Usage: fetch-repos.sh [--locked] [name ...] - with names, only those repos.lock entries are
# materialized (CI fetches just its subset); with none, all of them.
# Idempotent: repos already at their pinned commit and already-applied patches are skipped.
# --locked: as for cargo - a checkout off its pin is an error (exit 1), not a re-fetch.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/repos.lock"
VENDOR="$ROOT/vendor"

LOCKED=0
[ "${1:-}" = --locked ] && { LOCKED=1; shift; }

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

# Apply $2 inside tree $1 unless already applied (a clean reverse run == applied).
# patch(1), as for the post-extraction patches in scripts/extract.py. -F0: exact
# context; -f -s: no prompts, quiet on success.
apply_patch() {
  if patch -p1 -R -F0 -f -s --dry-run -d "$1" -i "$2" >/dev/null 2>&1; then
    echo "ok   $(basename "$1"): $(basename "$2") (already applied)"
  else
    # --dry-run first: patch(1) applies hunk by hunk, so a patch broken by upstream
    # drift would half-patch this checkout, which outlives the run.
    patch -p1 -F0 -f -s --dry-run -d "$1" -i "$2"
    patch -p1 -F0 -f -s -d "$1" -i "$2"
    echo "ok   $(basename "$1"): applied $(basename "$2")"
  fi
}

while read -r name url sha; do
  [ -z "${name:-}" ] && continue
  case "$name" in \#*) continue ;; esac
  wanted "$name" || continue

  dir="$VENDOR/$name"
  have="$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)"
  if [ "$have" = "$sha" ]; then
    echo "ok   $name @ $sha (cached)"
  elif [ "$LOCKED" = 1 ]; then
    # Keep going: report every drifted repo in one run. Skips the patch loop.
    echo "DRIFT $name: ${have:-none} != $sha" >&2; drift=1; continue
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

[ "${drift:-0}" = 0 ] || { echo "vendor/ is off repos.lock: run scripts/fetch-repos.sh" >&2; exit 1; }
