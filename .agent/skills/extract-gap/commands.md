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

## Scope-file only

Edit `scopes/ZkSdk.toml` (`start_from`, `opaque`, `exclude`, `include`, `*_extra`). No patch. Re-extract `--only`.
