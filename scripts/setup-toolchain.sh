#!/usr/bin/env bash
# Build the Charon + Aeneas verification toolchain from the commits pinned in repos.lock.
# Reproducibility comes from pinned inputs, all committed:
#   - source commits ............ repos.lock (fetched shallow by fetch-repos.sh)
#   - Lean version .............. verification/lean-toolchain (== Aeneas backends/lean, v4.31.0)
#   - Charon's Rust nightly ..... vendor/charon/rust-toolchain.toml (auto-installed by rustup)
#   - Aeneas's OCaml deps ....... the "$OPAM_SWITCH" opam switch (deps installed below)
#
# Prerequisites (install once, see README): rustup, elan, opam, and GNU make >= 4.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VENDOR="$ROOT/vendor"
OPAM_SWITCH=5.3.0

# rustup shims must precede any other cargo so Charon gets its pinned nightly, not a
# system/Homebrew stable; elan provides lean/lake.
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
# Make Homebrew-installed opam/gmake discoverable even on a non-login shell.
if command -v brew >/dev/null 2>&1; then
  export PATH="$(brew --prefix)/bin:$(brew --prefix)/opt/make/libexec/gnubin:$PATH"
fi

MAKE="$(command -v gmake || command -v make)"

echo "==> 1/5 fetch pinned sources"
"$ROOT/scripts/fetch-repos.sh"

echo "==> 2/5 opam switch $OPAM_SWITCH + Aeneas deps"
# zarith needs system gmp; install it up front so the opam depext prompt is a no-op.
command -v brew >/dev/null 2>&1 && brew install gmp pkg-config
opam switch list --short 2>/dev/null | grep -qx "$OPAM_SWITCH" || opam switch create "$OPAM_SWITCH"
eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
opam install -y --assume-depexts dune calendar core_unix domainslib easy_logging menhir \
  ocamlformat.0.27.0 ocamlgraph odoc ppx_deriving ppx_deriving_yojson \
  progress unionFind visitors yojson zarith

echo "==> 3/5 build Charon (Rust; pulls its pinned nightly on first run)"
"$MAKE" -C "$VENDOR/charon" build-charon-rust

echo "==> 4/5 point Aeneas at the pinned Charon (symlink; check-charon skips hash check for symlinks)"
ln -sfn ../charon "$VENDOR/aeneas/charon"

echo "==> 5/5 build Aeneas (OCaml)"
"$MAKE" -C "$VENDOR/aeneas" build-bin-dir

echo
echo "done:"
echo "  charon -> $VENDOR/charon/bin/charon"
echo "  aeneas -> $VENDOR/aeneas/bin/aeneas"
