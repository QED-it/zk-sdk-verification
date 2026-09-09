# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Logs: `extractions/ZkSdk/charon-Transcript.log`, `extractions/ZkSdk/aeneas-Transcript.log`.
Virgin Aeneas: `extractions/ZkSdk/.patch-state/Transcript/raw/`.
Authoring baseline (post-patches already applied): `extractions/ZkSdk/.patch-state/Transcript/baseline/`.
Editable tree: `extractions/ZkSdk/Transcript/`.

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
