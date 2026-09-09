# Examples

## `equiv-rewrite`: `cloned`

`patches/pre/zk-elgamal-proof/range-proof-cloned.patch`

Reachable `.cloned()` broke Charon `Iterator` clauses. `.map(|x| *x)` is the same on `Copy` items. Four call sites, no API change, crate tests green, upstreamable. That is a pre-patch. Do not hand-model `RangeProof::verify` for this.

The committed heading is the thoroughness bar: the Charon bug, why `.copied()` is not an alternative, which sites (and that the test-only ones are out of graph), why it is the same function. Do not shrink that to "cloned broke Charon."
