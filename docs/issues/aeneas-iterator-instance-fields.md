# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** Bug: generated `Iterator` instances set fields the Lean library's
`core.iter.traits.iterator.Iterator` structure lacks - the emitted Lean does not elaborate

---

**Code snippet to reproduce the bug**:

```rust
pub fn sum(v: &[u32]) -> u32 {
    v.iter().map(|x| *x).sum()
}
```

**Versions**: Aeneas `c2d2343`, Charon 0.1.308 (`a58d159`)

**Commands**:

```
charon cargo --preset=aeneas --opaque 'core::_' --dest-file r.llbc
aeneas -backend lean -split-files r.llbc -dest out/
```

(Both complete with exit code 0.)

**Aeneas output** (exit code 0):

```
[Warn ] When retrieving the builtin information for trait decl
'core::iter::traits::iterator::Iterator', could not find the information for item 'map'. The
model defined in the Lean library seems to be missing the corresponding field.
[Warn ] ... could not find the information for item 'sum'. ...
```

and `out/Funs.lean` defines the instance for `core::iter::adapters::map::Map` with those items
as fields:

```lean
impl_def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator ... :
  core.iter.traits.iterator.Iterator (core.iter.adapters.map.Map I F) B := {
  next := ...
  map := fun {B1 : Type} {F1 : Type} ... => core.iter.traits.iterator.Iterator.map.default ...
  sum := fun {S : Type} ... => core.iter.traits.iterator.Iterator.sum.default ...
}
```

The library's structure (`Aeneas/Std/Core/Iter.lean`) has only `next`, `step_by`, `enumerate`
and `take`, so Lean rejects each instance:

```
error: `map` is not a field of structure `core.iter.traits.iterator.Iterator`
```

**Expected behavior**: either the structure carries the fields Aeneas emits, or Aeneas emits
only the fields the structure has. The function bodies do not need them: they call the methods'
`default` functions directly.

**Notes**:

- Every `Iterator` method the crate reaches becomes a field of every `Iterator` instance it
  reaches: the library's own instances for external types (`Map`, `Zip`, `Rev`, ...) and the
  crate's.
- The warning is the only signal; the run is reported clean.
- Workaround: delete the extra fields from the generated instances.

**Real-world hit**: `solana-zk-sdk`'s bulletproofs `RangeProof::verify` and its batched entry
points. 10 instances with 11 extra fields each (`size_hint`, `chain`, `zip`, `map`,
`take_while`, `flat_map`, `collect`, `all`, `any`, `rev`, `sum`): 639 lines deleted by
`patches/post/range-proof-iterator-fields.patch`.
