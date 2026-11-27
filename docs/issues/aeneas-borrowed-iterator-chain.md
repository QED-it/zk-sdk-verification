# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** Bug: "Internal error, please file an issue" (`InterpBorrows.ml`) on an iterator
chain with two segments borrowed from an opaque value

---

**Not reduced.** Two attempts at a minimal crate (a chain of `once`, `slice::iter().map(..)` and
two `impl Iterator<Item = &T>` segments returned by methods of an opaque type, passed to an
opaque generic function) translate with exit code 0. The trigger below is the sdk's.

**Code that triggers the bug** (`zk-sdk/src/range_proof/range.rs`, `RangeProof::verify`, with
`core`, `curve25519_dalek` and `range_proof::generators` opaque):

```rust
let mega_check = RistrettoPoint::optional_multiscalar_mul(
    iter::once(Scalar::ONE)
        .chain(iter::once(x))
        // ... 9 more segments
        .chain(value_commitment_scalars),
    iter::once(self.A.decompress())
        .chain(iter::once(self.S.decompress()))
        .chain(iter::once(self.T_1.decompress()))
        .chain(iter::once(self.T_2.decompress()))
        .chain(iter::once(Some(pedersen_h())))
        .chain(iter::once(Some(G)))
        .chain(self.ipp_proof.L_vec.iter().map(|L| L.decompress()))
        .chain(self.ipp_proof.R_vec.iter().map(|R| R.decompress()))
        .chain(bp_gens.G(nm).map(|&x| Some(x)))
        .chain(bp_gens.H(nm).map(|&x| Some(x)))
        .chain(comms.iter().map(|V| Some(*V.get_point()))),
)
```

where `bp_gens.G(nm)` and `bp_gens.H(nm)` return `impl Iterator<Item = &RistrettoPoint>`
borrowing `bp_gens`.

**Versions**: Aeneas `c2d2343`, Charon 0.1.308 (`a58d159`)

**Aeneas output** (exit code 1):

```
[Error] Internal error, please file an issue
Compiler source: interp/InterpBorrows.ml, line 1561
[Warn ] Could not translate the body of function
'solana_zk_sdk::range_proof::range::{solana_zk_sdk::range_proof::range::RangeProof}::verify
because of previous error
```

`verify` is emitted as a `sorry`.

**Notes**:

- Workaround: collect the two borrowed segments into owned vectors before the chain
  (`let G_points: Vec<_> = bp_gens.G(nm).map(|&x| Some(x)).collect();`, and so for `H`), and
  chain those. With it, `verify` translates.
- To reproduce on the sdk: `scripts/extract.py --only RangeProof` without
  `patches/pre/zk-elgamal-proof/range-proof-verify-generators.patch`.
