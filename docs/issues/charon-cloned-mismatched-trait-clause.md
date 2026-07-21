# Charon issue (to file at AeneasVerif/charon)

**Title:** Bug: "Mismatched trait clause" type errors when `Iterator::cloned` is reachable
and an `impl Iterator` has a non-reference `Item`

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
makes the error disappear.

**Charon version**: 0.1.223 (commit cb50ff1; also reproduced on current main, 6bd9163)

**Charon command**: `charon cargo --preset=aeneas`

**Charon output**:

```
error: Type error after transformations:
       Mismatched trait clause:
       expected: TraitClause0_1: (Nums: Iterator<&'a T>)
            got: impl_Iterator_for_Nums: Iterator<Nums, u64>
       Visitor stack:
         charon_lib::ast::gast::FunDeclRef
         charon_lib::ast::types::Binder<charon_lib::ast::gast::FunDeclRef>
         charon_lib::ids::index_map::IndexMap<charon_lib::ast::gast::TraitMethodId, charon_lib::ast::types::Binder<charon_lib::ast::gast::FunDeclRef>>
         charon_lib::ast::gast::TraitImpl
       Binding stack (depth 2):
         0: <'a, T, Clause1_Item, TraitClause0: (missing(@TypeBound(1, 0)): @TraitDecl4), TraitClause1: (@Adt0: @TraitDecl0<missing(@TypeBound(1, 1))>), TypeOutlives0: missing(@TypeBound(1, 0)): missing('_Bound(1, 0)), TypeConstraint0: @TraitImpl0::@AssocType0 = &missing('_Bound(1, 0)) missing(@TypeBound(1, 0))>
         1:
  --> src/lib.rs:5:1
   |
 5 | / impl Iterator for Nums {
...
   | |_^
```

An llbc file is still emitted (the error is from the post-transformation typecheck).

**What seems to happen**: `Iterator::cloned`/`copied` are provided methods with the
where-clause `Self: Iterator<Item = &'a T>`. rustc checks that bound only at call
sites, so an `impl Iterator` whose `Item` is not a shared reference is fine — the
method just isn't callable on it. When `cloned` is reachable, Charon populates the
method table of every translated `impl Iterator` with an entry for it
("Reuse the default method from the trait declaration",
`translate_items.rs`), substituting `Self`. For a non-reference `Item` the method's
clause is unsatisfiable, and after associated-type lifting the typecheck pass
(`typecheck_and_unify.rs`, `assert_clause_matches`) reports the mismatch: it expects
`Nums: Iterator<&'a T>` but the only impl provides `Iterator<Nums, u64>`.

One error is emitted per reachable `impl Iterator` with a non-reference `Item`
(concrete iterators over values, `Zip`, `ChunksMut`, ...).

**Downstream impact**: on the emitted llbc, Aeneas (bc2eb6f) fails with an uncaught
`CFailure` in `translate_fun_sigs`/`translate_method_sig` on the `Iterator` trait and
aborts, producing no output at all.

**Real-world hit**: `solana-zk-sdk`'s bulletproofs module
(`range_proof`, Charon'd with `--start-from 'crate::range_proof::range'` plus
`--opaque` for the curve/runtime crates) uses `.cloned()` on reference iterators in 7
places; 4 reachable value-item `Iterator` impls (`ChunksMut`, `Zip`, and two local
generator/scalar-exponent iterators) each produce this error, and the target then
yields no Lean.
