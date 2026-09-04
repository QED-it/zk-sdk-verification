# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Logs: `extractions/ZkSdk/charon-Transcript.log`, `extractions/ZkSdk/aeneas-Transcript.log`.
Virgin Aeneas: `extractions/ZkSdk/.patch-state/Transcript/raw/`.
Authoring baseline (post-patches already applied): `extractions/ZkSdk/.patch-state/Transcript/baseline/`.
Editable tree: `extractions/ZkSdk/Transcript/`.

## Find the pair

The extract names are mangled. Do not use `Spec/` as an index (`pubkeySep` is not a search key).

1. Start from the Rust item or from the Aeneas/Charon log (`Could not translate ...::name`, plus the `Source:` span).
2. In `OUT/<Target>/Funs.lean` and `Types.lean`, grep the Rust method name or the `Source: '.../<file>.rs', lines N` comment.
3. The last Lean path component is usually the Rust method name. The comment's `[crate::...::name]` is the id for the heading's `Gap:` line.

Traps:

- Aeneas sometimes emits a named `sorry` def and sometimes only a bare `sorry` in the trait-impl structure. No named def still means that Rust item; the log span is the join.
- `FunsExternal_Template` names opaque callees (`merlin::append_message`), not the sdk wrapper. Those are not the function under repair.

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

## Typecheck - required, not optional

Aeneas emitting Lean is not evidence that the Lean elaborates, and a `sorry` count is not
a typecheck. `lake build` will not cover you either: it sees `libs/`, and a `stub` target
is never synced there, so `ZkSdk.<Target>` does not exist yet. Typecheck the staging tree
directly. `lake env lean` only accepts files under the repo root, so stage under the
gitignored `extractions/.typecheck/`.

The `*External_Template.lean` files are the axiomatized boundary: rename them in the
scratch tree, do not fill them.

```sh
TC=extractions/.typecheck; T=Transcript; S=extractions/ZkSdk/$T
rm -rf $TC; mkdir -p $TC/$T $TC/out/$T
cp $S/Funs.lean $S/Types.lean $TC/$T/
cp $S/TypesExternal_Template.lean $TC/$T/TypesExternal.lean
cp $S/FunsExternal_Template.lean  $TC/$T/FunsExternal.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/$TC/out"
for m in TypesExternal Types FunsExternal Funs; do
  lake env lean -o $TC/out/$T/$m.olean $TC/$T/$m.lean || echo "FAILED $m"
done
```

Read it as:

- `declaration uses 'sorry'` at your function - the patch did not take.
- an error at your function - the body is wrong. Fix it; do not capture.
- errors anywhere else - re-run the same block with
  `S=extractions/ZkSdk/.patch-state/$T/raw` and diff the two. Only a diagnostic that is
  *new* against that control is yours.

Known pre-existing on every partial target: Aeneas emits unfilled trait-impl fields as
bare `sorry` structure entries (`{ sorry sorry field := ... }`). That is a *parse* error,
not a `sorry` warning, and it aborts the file there, hiding everything below. To see past
it, typecheck a copy truncated above the trait impl.

Then prove the body is real rather than merely parseable - append to that truncated copy
and run `lake env lean` on it:

```sh
#check @<full def name>
#print axioms <full def name>
```

`#check` must show the Aeneas signature. `#print axioms` must not list `sorryAx`; what it
does list is exactly the `Axioms:` line of your heading.
