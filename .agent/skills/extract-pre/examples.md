# Examples

## `equiv-rewrite`: `cloned`

`patches/pre/zk-elgamal-proof/range-proof-cloned.patch`

Reachable `.cloned()` broke Charon `Iterator` clauses. `.map(|x| *x)` is the same on `Copy` items. Four call sites, no API change, crate tests green, upstreamable. That is a pre-patch. Do not hand-model `RangeProof::verify` for this.
