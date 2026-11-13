# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** Bug: `CFailure` in `translate_fun_sigs` on the `Iterator` trait when
`Iterator::cloned` is reachable and an `impl Iterator` has a non-reference `Item`

---

**Code snippet to reproduce the bug**:

```rust
pub struct Nums(pub u64);

impl Iterator for Nums {
    type Item = u64;
    fn next(&mut self) -> Option<u64> {
        self.0 += 1;
        Some(self.0)
    }
}

pub fn use_cloned(v: &[u64]) -> Vec<u64> {
    v.iter().cloned().collect()
}

pub fn use_nums() -> Option<u64> {
    Nums(0).next()
}
```

Both functions are needed: deleting `use_cloned` (so `Iterator::cloned` is unreachable)
makes Aeneas emit Lean.

**Versions**: Charon `a58d159`, Aeneas `c2d2343`

**Commands**: `charon cargo --preset=aeneas` (exit 0), then `aeneas -backend lean`

**Aeneas output** (exit 2, no Lean):

```
[Error] Internal error, please file an issue
Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 42:0-42:24
Fatal error: exception Aeneas.Errors.CFailure(_)
Called from Aeneas__SymbolicToPureTypes.translate_fun_sigs in file
  "symbolic/SymbolicToPureTypes.ml", lines 1005-1006, characters 4-57
Called from Aeneas__Translate.translate_crate_to_pure.translate_method_sig in file
  "Translate.ml", lines 405-406, characters 10-45
```

**What seems to happen**: `Iterator::cloned`/`copied` are provided methods with the
where-clause `Self: Iterator<Item = &'a T>`. rustc checks that bound only at call sites,
so an `impl Iterator` whose `Item` is not a shared reference is fine - the method just
isn't callable on it. When `cloned` is reachable, every translated `impl Iterator` gets
an entry for it in its method table, with `Self` substituted. For a non-reference `Item`
the method's clause is unsatisfiable, and Aeneas fails translating that method's
signature.

**Real-world hit**: `solana-zk-sdk`'s bulletproofs module (`range_proof`, extracted with
`--start-from 'crate::range_proof::range'` plus `--opaque` for the curve/runtime crates)
uses `.cloned()` on reference iterators; its value-item `Iterator` impls (`ChunksMut`,
`Zip`, and two local generator/scalar-exponent iterators) make Aeneas abort, and the
target yields no Lean.
