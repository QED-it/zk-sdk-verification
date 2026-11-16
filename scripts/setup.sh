#!/usr/bin/env bash
# Set up from the pinned inputs, in two stages:
#   toolchain ... vendor/ (fetch-repos.sh), then the Charon + Aeneas binaries; all CI runs
#   lean ........ the Mathlib oleans (fetch-mathlib-cache.sh), every target extracted into
#                 libs/, then `lake build`: the Aeneas Lean library (the slow one-time compile),
#                 specs, extracted model and bridges, kernel-checked
#
# Usage: setup.sh [toolchain|lean] - with none, both; `lean` needs `toolchain`'s output.
# Re-run after a repos.lock change; otherwise a plain `lake build` is enough.
#
# Reproducibility comes from pinned inputs, all committed:
#   - source commits ............ repos.lock (fetched shallow by fetch-repos.sh, which verifies
#                                 each checkout is at its pinned commit and applies patches/pre/)
#   - crate graphs .............. upstream Cargo.locks (+ the patch delta), enforced by the
#                                 extract scripts passing --locked to cargo
#   - Lean version .............. lean-toolchain (== Aeneas backends/lean, v4.35.0)
#   - Charon's Rust nightly ..... vendor/charon/rust-toolchain (no .toml; it is the name
#                                 Charon itself reads, auto-installed by rustup)
#   - Aeneas's OCaml deps ....... exact versions below, resolved against the OPAM_REPO_SHA
#                                 commit of opam-repository (the whole universe is pinned)
#
# Prerequisites (install once, see README): rustup, elan, opam, and GNU make >= 4.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
OPAM_SWITCH=zk-sdk-verification
OPAM_REPO=git+https://github.com/ocaml/opam-repository
OPAM_REPO_SHA=a96ccebff2155819efe18265917ffa160567d44a   # master, 2026-11-05

# On macOS, make Homebrew's opam/gmake discoverable even on a non-login shell. Done
# first, so the rustup prepend below still wins over Homebrew's own cargo/rustc.
if [ "$(uname -s)" = Darwin ] && command -v brew >/dev/null 2>&1; then
  export PATH="$(brew --prefix)/bin:$(brew --prefix)/opt/make/libexec/gnubin:$PATH"
fi
# rustup shims MUST come first: Charon must build with rustup's pinned nightly (never a
# Homebrew/system cargo).
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"

setup_toolchain() {
  # GNU make: `gmake` on macOS/Homebrew; on Linux the default `make` is already GNU make.
  MAKE="$(command -v gmake || command -v make)"

  echo "==> toolchain 1/5: fetch pinned sources"
  scripts/fetch-repos.sh
  # Check that Charon is the version Aeneas expects (its charon-pin). Aeneas's own check, in
  # step 5, is skipped because step 4 makes vendor/aeneas/charon a symlink.
  want="$(tail -1 vendor/aeneas/charon-pin)"
  have="$(git -C vendor/charon rev-parse HEAD)"
  [ "$want" = "$have" ] || {
    echo "ERROR: charon is at $have, but aeneas's charon-pin wants $want: fix repos.lock" >&2
    exit 1
  }

  echo "==> toolchain 2/5: opam switch $OPAM_SWITCH (opam-repository @ ${OPAM_REPO_SHA:0:7}) + Aeneas deps"
  # The switch sees ONLY the pinned opam-repository commit, so dependency resolution
  # cannot drift with upstream publishes. Bumping the pin: update OPAM_REPO_SHA (set-url
  # below picks it up), remove the switch, re-run.
  opam repository add zk-sdk-pinned "$OPAM_REPO#$OPAM_REPO_SHA" --dont-select 2>/dev/null \
    || opam repository set-url zk-sdk-pinned "$OPAM_REPO#$OPAM_REPO_SHA"
  STAMP="$(opam var root)/$OPAM_SWITCH/.opam-repo-sha"  # the pin the switch was created from
  opam switch list --short 2>/dev/null | grep -qx "$OPAM_SWITCH" \
    || { opam switch create "$OPAM_SWITCH" ocaml-base-compiler.5.3.0 --repositories=zk-sdk-pinned \
         && echo "$OPAM_REPO_SHA" > "$STAMP"; }
  [ "$(cat "$STAMP" 2>/dev/null)" = "$OPAM_REPO_SHA" ] || {
    echo "ERROR: $OPAM_SWITCH is from another opam-repository pin: opam switch remove $OPAM_SWITCH" >&2
    exit 1
  }
  eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
  # --confirm-level=unsafe-yes runs non-interactively AND lets opam install system
  # dependencies (notably gmp for zarith) via the platform package manager
  # (brew/apt/dnf/pacman/zypper/...), so this works on macOS and Linux alike.
  # Direct deps carry exact versions; with the repository pinned above, the transitive
  # resolution is fixed too.
  opam install --confirm-level=unsafe-yes \
    calendar.3.0.0 core_unix.v0.17.1 domainslib.0.5.2 dune.3.24.0 easy_logging.0.8.2 \
    menhir.20260209 ocamlformat.0.27.0 ocamlgraph.2.2.0 odoc.3.2.1 ppx_deriving.6.1.3 \
    ppx_deriving_hash.0.1.5 ppx_deriving_yojson.3.10.0 progress.0.5.0 unionFind.20250818 \
    visitors.20260520 yojson.3.0.0 zarith.1.14

  echo "==> toolchain 3/5: build Charon (Rust; pulls its pinned nightly on first run)"
  # Charon's Makefile runs `cargo fmt`; cargo auto-installs the nightly, minus rustfmt.
  (cd vendor/charon && cargo --version >/dev/null && rustup component add rustfmt)
  "$MAKE" -C vendor/charon build-charon-rust

  echo "==> toolchain 4/5: point Aeneas at the pinned Charon (a symlink: check-charon skips its hash check)"
  ln -sfn ../charon vendor/aeneas/charon

  echo "==> toolchain 5/5: build Aeneas (OCaml)"
  "$MAKE" -C vendor/aeneas build-bin-dir
  echo "built vendor/charon/bin/charon and vendor/aeneas/bin/aeneas"
}

# CI's toolchain cache key hashes this file, so an edit here also rebuilds the toolchain (~25m).
setup_lean() {
  echo "==> lean 1/3: fetch the Mathlib oleans we and Aeneas import"
  scripts/fetch-mathlib-cache.sh
  # The bridges import the extracted model, so it is a build input. Leaves the gap report alone.
  echo "==> lean 2/3: extract every target into libs/"
  python3 scripts/extract.py --no-report
  echo "==> lean 3/3: lake build (the first compiles the Aeneas Lean library: the slow step)"
  lake build
}

case "${1:-}" in
  toolchain) setup_toolchain ;;
  lean) setup_lean ;;
  "") setup_toolchain; setup_lean ;;
  *) echo "usage: $0 [toolchain|lean]" >&2; exit 2 ;;
esac
