# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Logs: `extractions/ZkSdk/charon-Transcript.log`, `extractions/ZkSdk/aeneas-Transcript.log`.
Virgin Aeneas: `extractions/ZkSdk/.patch-state/Transcript/raw/`.
Authoring baseline (post-patches already applied): `extractions/ZkSdk/.patch-state/Transcript/baseline/`.
Editable tree: `extractions/ZkSdk/Transcript/`.

## Pre (Rust)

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

## Post (Lean)

Edit `extractions/<Scope>/<Target>/Funs.lean` (or other generated names only).
Do not add/remove/rename files. Do not touch committed `TypesExternal.lean` / `FunsExternal.lean` via this script; write those by hand under `libs/`.

```sh
python scripts/extraction_patch.py create-post \
  --scope ZkSdk --target Transcript --name <sorts-after-existing> \
  extractions
```

Replace the placeholder heading in `patches/post/ZkSdk/Transcript/<name>.patch`.
Re-extract `--only` to confirm the post-patch applies and the function has a body.

## Scope-file only

Edit `scopes/ZkSdk.toml` (`start_from`, `opaque`, `exclude`, `include`, `*_extra`). No patch. Re-extract `--only`.

## Build

`lake build` sees `libs/`. A `stub` target is not synced. After a post-patch that still leaves other `sorry`s, do not expect `ZkSdk.<Target>` to be in `libs/` yet. Judge success on the staging `Funs.lean` and the Aeneas log.
