#!/usr/bin/env bash
# Materialize vendor/ from pinned, verified inputs:
#   - repos.lock ............. git repos fetched shallow at exact commits (--depth 1, single ref)
#   - patches/<name>.patch ... committed host-build fixes, applied right after checkout
#   - spl-pod ................ sha256-verified crates.io tarball + patches/spl-pod-<ver>.patch,
#                              materialized only alongside token-2022, whose patch points at it
#                              (that entry is commented out in repos.lock; see docs/ct/ct-m0.md)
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

got_token22=0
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
  [ -f "$ROOT/patches/$name.patch" ] && apply_patch "$dir" "$ROOT/patches/$name.patch"
  [ "$name" = token-2022 ] && got_token22=1
done < "$LOCK"

# spl-pod: not a git repo but a crates.io tarball, sha256-pinned here (rationale for the
# patched copy: docs/m0.md). Unpack + patch land in a temp dir moved into place at the
# end, so a present directory is always complete and patched.
POD_VERSION=0.7.3
POD_SHA256=2f9c6e142cdf1e7e77f480053ec9f0ce989890768ddf91f619b50f39d1b456f5
POD="$VENDOR/patched/spl-pod-$POD_VERSION"
if [ "$got_token22" = 1 ]; then
  if [ ! -d "$POD" ]; then
    echo "fetch spl-pod $POD_VERSION (crates.io)"
    crate="$(mktemp)"
    curl -sfL -o "$crate" "https://static.crates.io/crates/spl-pod/spl-pod-$POD_VERSION.crate"
    got="$(sha256 "$crate")"
    [ "$got" = "$POD_SHA256" ] || { echo "ERROR: spl-pod-$POD_VERSION.crate sha256 is $got, expected $POD_SHA256" >&2; exit 1; }
    mkdir -p "$VENDOR/patched"
    tmp="$(mktemp -d "$VENDOR/patched/.spl-pod-XXXXXX")"
    tar xzf "$crate" -C "$tmp" --strip-components 1
    rm -f "$crate"
    git -C "$tmp" apply "$ROOT/patches/spl-pod-$POD_VERSION.patch"
    mv "$tmp" "$POD"
  fi
  echo "ok   spl-pod $POD_VERSION (patched copy)"
fi
