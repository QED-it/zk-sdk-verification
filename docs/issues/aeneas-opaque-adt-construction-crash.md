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

**Versions**: Aeneas bc2eb6f, Charon 0.1.223 (cb50ff1)

**Commands**:

```
charon cargo --preset=aeneas --opaque 'core::_' --dest-file r.llbc
aeneas -backend lean -split-files r.llbc -dest out/
```

(Charon completes with no errors, only the "reading the discriminant of an opaque
enum" warning class.)

**Aeneas output** (exit code 2, `out/` left completely empty):

```
Uncaught exception:

  (Invalid_argument
    "Can't get the list of fields of this adt:\
   \n{ Generated_Types.def_id = 0;\
   \n  item_meta =\
   \n  { Generated_Types.name =\
   \n    [(Generated_Types.PeIdent (\"core\", 0));\
   \n      (Generated_Types.PeIdent (\"result\", 0));\
   \n      (Generated_Types.PeIdent (\"Result\", 0))];\
   ...
```

raised from `type_decl_get_fields` (charon-ml `TypesUtils.ml`) during
`evaluate_function_symbolic` (`Interp.ml` -> `InterpStatements.ml`), reached via
`Translate.translate_function_to_symbolics`. Because it is a raw OCaml
`Invalid_argument` rather than a `CFailure`, the per-function error recovery does not
catch it (`Parallel.catch_reraise` re-raises), so one bad function kills the entire
crate translation: no `.lean` files, no `FunsExternal`/`TypesExternal` templates.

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
