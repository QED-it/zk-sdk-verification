# Scope files

One file per extraction. `scopes/<name>.toml` is run with:

```sh
scripts/extract.py --scope <name> [OUT_DIR]   # OUT_DIR defaults to a temp dir
scripts/extract.py --list-scopes              # what exists
```

`repos.lock` pins **which** repos and commits. A scope file pins **which** crates, modules and items inside them are translated and proven. Anything not reachable from a target's `start_from` - dependencies, std, curve arithmetic, out-of-scope extensions - stays opaque or external and lands in the trusted surface.

Each file is self-contained: there is no inheritance between scope files, so `[defaults]` is duplicated across them on purpose. Changing a default in one file is not a decision about the others.

**WARNING:** Each scope file must be named in CamelCase because the name is used as a Lean module (same as targets' `name` field documentation below)

## Top level

| Key | Type | Meaning |
| --- | --- | --- |
| `description` | string | One line, shown by `--list-scopes` and in `GAPS.md`. |
| `claims_theorems` | bool | Default `true`. `false` says this scope pins no theorem, so `GAPS.md` states that instead of warning about targets with no `proves`. |
| `[defaults]` | table | `opaque` / `exclude` / `include` applied to every target in this file that does not set its own. |
| `[[target]]` | array of tables | The units of extraction. One Charon + Aeneas run each. |

## Per target

| Key | Type | Meaning |
| --- | --- | --- |
| `repo` | string | Repo from `repos.lock`. Charon runs in `vendor/<repo>/<crate>`. |
| `crate` | string | Cargo crate path within the repo. |
| `name` | string | Unique output id - <name>.llbc, <name>/, every log and every report row. Also becomes the Lean module prefix in the generated imports - Aeneas camel-cases the llbc basename, capitalising the first letter and stripping underscores -, so it must be a valid Lean module name that camel-casing leaves unchanged: `[A-Z][A-Za-z0-9]*` - see [Lean Documentation](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#keywords-and-identifiers). Format expected: CamelCase. |
| `status` | string | `extracting` (run it), `blocked` (in scope, not yet extractable), `out-of-scope`. Only `extracting` is run; the others still appear in the report, because they are states, not omissions. |
| `start_from` | list | Charon `--start-from`: exactly the items to translate. |
| `opaque` | list | Charon `--opaque`. Replaces `[defaults].opaque` entirely, including `opaque = []`. |
| `exclude` | list | Charon `--exclude`, same override semantics. |
| `include` | list | Charon `--include`, same override semantics. Forces items back to transparent under a wider `opaque` pattern (most specific wins). |
| `opaque_extra`<br>`exclude_extra`<br>`include_extra` | list | Appended to whichever of the two above applies. Use these to add without restating. |
| `proves` | list of tables | `{ theorem = "A2.1", item = "..." }` - theorem ids from `docs/zk-sdk-scope.md` mapped to the source item. Used in the GAPS-generating script |
| `track` | string | Documentation only, not read by the scripts. For targets with no `proves` mapping yet. |
| `reason` | string | Documentation only. Why a target is `blocked` or `out-of-scope`. |