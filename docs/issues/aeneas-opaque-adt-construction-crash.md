# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** Bug: uncaught `Invalid_argument` ("Can't get the list of fields of this adt")
when a translated function constructs a value of an opaque ADT - aborts the whole run
with no output

---

**Code snippet to reproduce the bug**:

```rust
pub fn make() -> Result<u64, u64> {
    Ok(5)
}
```

**Versions**: Aeneas `c2d2343`, Charon 0.1.308 (`a58d159`)

**Commands**:

```
charon cargo --preset=aeneas --opaque 'core::_' --dest-file r.llbc
aeneas -backend lean -split-files r.llbc -dest out/
```

(Charon completes with exit code 0.)

**Aeneas output** (exit code 2, `out/` not created):

```
Fatal error: exception Invalid_argument("Can't get the list of fields of this adt:
{ Generated_Types.def_id = 6;
  item_meta =
  { Generated_Types.name =
    [(Generated_Types.PeIdent (\"core\", 0));
      (Generated_Types.PeIdent (\"result\", 0));
      (Generated_Types.PeIdent (\"Result\", 0))];
  ...
Raised at Charon__TypesUtils.type_decl_get_fields in file "charon/charon-ml/src/TypesUtils.ml"
Called from Charon__Substitute.type_decl_get_instantiated_field_types
Called from Aeneas__Contexts.ctx_type_get_instantiated_field_types
Called from Aeneas__InterpExpressions.eval_rvalue_aggregate
Called from Aeneas__InterpStatements.eval_statement_raw
...
```

raised from `type_decl_get_fields` (charon-ml `TypesUtils.ml`) while evaluating the
aggregate `Ok(5)` (`InterpExpressions.eval_rvalue_aggregate`). Because it is a raw OCaml
`Invalid_argument` rather than a `CFailure`, the per-function error recovery does not
catch it, so one bad function kills the entire crate translation: no `.lean` files, no
`FunsExternal`/`TypesExternal` templates.

**Expected behavior**: the same graceful degradation as other unsupported-feature
cases - e.g. reading the *discriminant* of an opaque enum is a per-function
`[Error] error reading the discriminant of this type` and the run continues and emits
output for everything else. Constructing an aggregate of an opaque ADT should be an
error of the same kind, not a process abort.

**Notes**:

- Any opaque ADT construction triggers it, not just enums: with `core::_` opaque,
  `for i in 0..n` (constructs `core::ops::range::Range`), `&slice[pos..]`
  (`RangeFrom`), and tuple-struct constructions of opaque third-party types
  (e.g. `curve25519_dalek::ristretto::CompressedRistretto(bytes)`) all abort the run
  the same way.
- Workaround at the Charon level: `--include` each constructed type so its fields are
  translated (e.g. `--include core::option::Option --include core::result::Result
  --include core::ops::range::_`). Finding the full list is one crash at a time,
  since only the first construction is reported.

**Real-world hit**: `solana-zk-sdk`'s bulletproofs `range_proof` module, extracted
with the curve/runtime crates `--opaque`d, produces no Lean output at all because of
this (each fix of one constructed type surfaces the next one).
