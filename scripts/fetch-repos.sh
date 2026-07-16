#!/usr/bin/env bash
# Fetch vendored source repos at the exact commits pinned in repos.lock.
# Shallow (--depth 1), single commit, single ref: no deep history, no extra branches.
# Idempotent: a repo already at its pinned commit is skipped.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/repos.lock"
VENDOR="$ROOT/vendor"

mkdir -p "$VENDOR"

while read -r name url sha; do
  [ -z "${name:-}" ] && continue
  case "$name" in \#*) continue ;; esac

  dir="$VENDOR/$name"
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" = "$sha" ]; then
    echo "ok   $name @ $sha (cached)"
    continue
  fi

  echo "fetch $name @ $sha"
  rm -rf "$dir"
  git init -q "$dir"
  git -C "$dir" remote add origin "$url"
  git -C "$dir" fetch -q --depth 1 origin "$sha"
  git -C "$dir" checkout -q FETCH_HEAD

  got="$(git -C "$dir" rev-parse HEAD)"
  [ "$got" = "$sha" ] || { echo "ERROR: $name is at $got, expected $sha" >&2; exit 1; }
  echo "ok   $name @ $sha"
done < "$LOCK"
