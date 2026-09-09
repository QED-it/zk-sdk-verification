# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Edit `vendor/<repo>/...` only after `scripts/fetch-repos.sh` (extract.py runs this).

```sh
# in the crate, e.g. vendor/zk-elgamal-proof/zk-sdk
cargo test --locked
```

Zero failures required unless the heading documents each failure and why it is unavoidable.

```sh
python scripts/extraction_patch.py create-pre \
  --repo zk-elgamal-proof --name <sorts-after-existing>
```

Then edit `patches/pre/zk-elgamal-proof/<name>.patch` and replace the placeholder heading.
Names: `[a-z0-9][a-z0-9._-]*`, lexicographic, must sort after every existing patch in that dir.
Re-extract so `fetch-repos.sh` applies the new pre-patch (or apply it yourself and re-extract).
