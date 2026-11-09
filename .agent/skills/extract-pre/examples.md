# Examples

## `equiv-rewrite`: `cloned`

`patches/pre/zk-elgamal-proof/range-proof-cloned.patch`

Reachable `.cloned()` makes Aeneas die on `Iterator` clauses. `.map(|x| *x)` is the same on `Copy` items. Four call sites, no API change, crate tests green, upstreamable. That is a pre-patch. Do not hand-model `RangeProof::verify` for this.

The committed heading is the thoroughness bar: the Aeneas bug, why `.copied()` is not an alternative, which sites (and that the test-only ones are out of graph), why it is the same function. Do not shrink that to "cloned broke Aeneas."

On evidence, this is the easy end of the scale, and the heading should say so
rather than leave it implied. `.map(|x| *x)` on `Copy` items has no branches and
no failure mode, so there is no negative case to write; the mutation check is
`.map(|x| x.clone())` on a non-`Copy` item, which does not compile. Four call
sites of a one-token rewrite is also *not* the shared-helper case - see
[SKILL.md](SKILL.md#the-shared-helper-exception-to-5-and-6).
