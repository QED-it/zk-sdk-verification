# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Edit `vendor/<repo>/...` only after `scripts/fetch-repos.sh` (extract.py runs this). Every
extract.py run resets `vendor/` to its pin + the committed pre-patches, discarding local
edits. While trying a strategy, extract with `--local`, which skips `fetch-repos.sh` so the
edit survives; such a run does not publish `docs/gaps/`, its report stays in
`extractions/<Scope>/GAPS.md`.

```sh
python scripts/extract.py --scope ZkSdk --only Transcript --local extractions
```

```sh
# in the crate, e.g. vendor/zk-elgamal-proof/zk-sdk
cargo test --locked
```

Zero failures required unless the heading documents each failure and why it is unavoidable.

Copy each file you are about to edit aside first; that copy is what you diff against.
`fetch-repos.sh` has already applied the committed pre-patches to the checkout, so a diff
taken this way contains only your delta.

```sh
R=vendor/zk-elgamal-proof; F=zk-sdk/src/range_proof/mod.rs
mkdir -p extractions/.control/$(dirname $F) && cp $R/$F extractions/.control/$F
# edit $R/$F
P=patches/pre/zk-elgamal-proof/<sorts-after-existing>.patch
# heading first, then the diff appended below it
diff -U1 -L a/$F -L b/$F extractions/.control/$F $R/$F >> $P
```

`-L` labels the sides so the result applies at `-p1`, which is how `fetch-repos.sh` applies
it (`git apply -p1` in `vendor/<repo>`). Several files: append one diff per file.

Hunks carry no leading context and one trailing line (`git apply`'s floor): delete each
hunk's leading context line and add one to both starts (not to a side whose count drops to 0).

Names: `[a-z0-9][a-z0-9._-]*`, lexicographic; patches apply in sorted order, so a new one
must sort after the existing ones if it builds on them.

Check the patch before paying for an extraction - seconds, no toolchain, also in CI. It
validates the layout (`patches/pre/<repo in repos.lock>/*.patch`) and that every patch, both
sides, carries a `Gap:` line:

```sh
python scripts/extract.py --scope ZkSdk --dry-run
```

Re-extract without `--local` so `fetch-repos.sh` resets the checkout and applies the new
pre-patch; the edit now lives only in the patch. It applies all-or-nothing: a patch
broken by upstream drift fails the run rather than half-patching a checkout that outlives it.
