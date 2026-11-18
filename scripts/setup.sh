#!/usr/bin/env bash
# Usage: setup.sh [toolchain|lean] - with none, both. After a repos.lock change,
# rm -rf the bumped vendor/ repos, then re-run.
#   toolchain ... vendor/ and the Charon + Aeneas binaries; CI runs only this
#   lean ........ the Mathlib oleans, every target extracted into libs/, then `lake build`
# Every input is pinned: repos.lock, the upstream Cargo.locks (cargo --locked), lean-toolchain,
# vendor/charon/rust-toolchain and OPAM_REPO_SHA. Prerequisites: rustup, elan, opam, GNU make 4.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
OPAM_SWITCH=zk-sdk-verification
OPAM_REPO=git+https://github.com/ocaml/opam-repository
OPAM_REPO_SHA=a96ccebff2155819efe18265917ffa160567d44a   # master, 2026-11-05

# Homebrew's opam and gmake, even on a non-login shell; prepended first so rustup's wins below.
if [ "$(uname -s)" = Darwin ] && command -v brew >/dev/null 2>&1; then
  export PATH="$(brew --prefix)/bin:$(brew --prefix)/opt/make/libexec/gnubin:$PATH"
fi
# Charon must build with rustup's pinned nightly, never a Homebrew or system cargo.
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"

setup_toolchain() {
  MAKE="$(command -v gmake || command -v make)"

  echo "==> toolchain 1/5: fetch pinned sources"
  scripts/fetch.sh repos
  # Aeneas's own charon-pin check is skipped once step 4 makes vendor/aeneas/charon a symlink.
  want="$(tail -1 vendor/aeneas/charon-pin)"
  have="$(git -C vendor/charon rev-parse HEAD)"
  [ "$want" = "$have" ] || {
    echo "ERROR: charon is at $have, but aeneas's charon-pin wants $want: fix repos.lock" >&2
    exit 1
  }

  echo "==> toolchain 2/5: Aeneas deps in opam switch $OPAM_SWITCH @ ${OPAM_REPO_SHA:0:7}"
  # The switch sees only the pinned opam-repository commit. To bump it: update OPAM_REPO_SHA,
  # remove the switch, re-run.
  opam repository add zk-sdk-pinned "$OPAM_REPO#$OPAM_REPO_SHA" --dont-select 2>/dev/null \
    || opam repository set-url zk-sdk-pinned "$OPAM_REPO#$OPAM_REPO_SHA"
  STAMP="$(opam var root)/$OPAM_SWITCH/.opam-repo-sha"
  opam switch list --short 2>/dev/null | grep -qx "$OPAM_SWITCH" \
    || { opam switch create "$OPAM_SWITCH" ocaml-base-compiler.5.3.0 --repositories=zk-sdk-pinned \
         && echo "$OPAM_REPO_SHA" > "$STAMP"; }
  [ "$(cat "$STAMP" 2>/dev/null)" = "$OPAM_REPO_SHA" ] || {
    echo "ERROR: $OPAM_SWITCH is from another opam-repository pin: opam switch remove $OPAM_SWITCH" >&2
    exit 1
  }
  eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
  # unsafe-yes: non-interactive, and installs system deps (gmp for zarith) via brew, apt etc.
  opam install --confirm-level=unsafe-yes \
    calendar.3.0.0 core_unix.v0.17.1 domainslib.0.5.2 dune.3.24.0 easy_logging.0.8.2 \
    menhir.20260209 ocamlformat.0.27.0 ocamlgraph.2.2.0 odoc.3.2.1 ppx_deriving.6.1.3 \
    ppx_deriving_hash.0.1.5 ppx_deriving_yojson.3.10.0 progress.0.5.0 unionFind.20250818 \
    visitors.20260520 yojson.3.0.0 zarith.1.14

  echo "==> toolchain 3/5: build Charon"
  # Charon's Makefile runs `cargo fmt`, and the nightly cargo auto-installs lacks rustfmt.
  (cd vendor/charon && cargo --version >/dev/null && rustup component add rustfmt)
  "$MAKE" -C vendor/charon build-charon-rust

  echo "==> toolchain 4/5: symlink vendor/aeneas/charon to the pinned Charon"
  ln -sfn ../charon vendor/aeneas/charon

  echo "==> toolchain 5/5: build Aeneas"
  "$MAKE" -C vendor/aeneas build-bin-dir
  echo "built vendor/charon/bin/charon and vendor/aeneas/bin/aeneas"
}

setup_lean() {
  echo "==> lean 1/3: fetch the Mathlib oleans we and Aeneas import"
  scripts/fetch.sh mathlib
  echo "==> lean 2/3: extract every target into libs/"
  python3 scripts/extract.py --no-report
  echo "==> lean 3/3: lake build (slow the first time: it compiles the Aeneas Lean library)"
  lake build
}

case "${1:-}" in
  toolchain) setup_toolchain ;;
  lean) setup_lean ;;
  "") setup_toolchain; setup_lean ;;
  *) echo "usage: $0 [toolchain|lean]" >&2; exit 2 ;;
esac
