# Commands

Always `--only` the target. Always pass the same `OUT_ROOT` (use `extractions`).

```sh
python scripts/extract.py --scope ZkSdk --only Transcript extractions
```

Logs: `extractions/ZkSdk/charon-Transcript.log`, `extractions/ZkSdk/aeneas-Transcript.log`.
Editable tree: `extractions/ZkSdk/Transcript/` - what `patches/post/ZkSdk/Transcript/*.patch`
was applied to, and what gets scanned and synced.

## Keep a control

`extract.py` applies post-patches in place, so the unpatched Aeneas output is
gone once you re-run. Take a copy *before* you add a patch; it is what "no new
diagnostic" is measured against, and what you diff to author the patch.

```sh
T=Transcript
python scripts/extract.py --scope ZkSdk --only $T extractions
mkdir -p extractions/.control && cp -r extractions/ZkSdk/$T extractions/.control/$T
```

`extractions/` is gitignored, so the control never lands in a commit.

## Find the pair

The extract names are mangled. Do not use `Spec/` as an index (`pubkeySep` is not a search key).

1. Start from the Rust item or from the Aeneas/Charon log (`Could not translate ...::name`, plus the `Source:` span).
2. In `OUT/<Target>/Funs.lean` and `Types.lean`, grep the Rust method name or the `Source: '.../<file>.rs', lines N` comment.
3. The last Lean path component is usually the Rust method name.

The heading's `Gap:` on a post-patch is neither that comment's `[crate::...::name]` nor the
log's `Name pattern:` line - both are spelled differently. It is the name in the Aeneas
`... '<name>' because of previous error` line, copied exactly, so the inventory's patch list
greps straight back to the log. Nothing checks it - `gap_report` prints `Gap:` but reads no
logs - so a near-miss is silent. Copy it, do not retype it.

```sh
grep "because of previous error" extractions/ZkSdk/aeneas-$T.log
```

Traps:

- Aeneas sometimes emits a named `sorry` def and sometimes only a bare `sorry` in the trait-impl structure. No named def still means that Rust item; the log span is the join.
- `FunsExternal_Template` names opaque callees (`merlin::append_message`), not the sdk wrapper. Those are not the function under repair.

## Check before you re-extract

Seconds, no toolchain, both in CI. Run them on any patch before paying for an extraction:

```sh
python scripts/extract.py --scope ZkSdk --dry-run   # layout, and a `Gap:` line on every patch
python scripts/check_post_patches.py                # `Ops:` vs the Lean literals
```

## Scope-file only

Edit `scopes/ZkSdk.toml` (`start_from`, `opaque`, `exclude`, `include`, `*_extra`). No patch. Re-extract `--only`.
