//! The range proof's generator table against its hand model (`Model/RangeProof/FunsExternal.lean`):
//! `new(c)` fails above `u32::MAX` and otherwise holds capacity `c`; `G(n)` and `H(n)` yield the
//! first `n` points and panic past the capacity; generator `i` is the same at every capacity.
//! `range_proof` is crate-private: its `errors.rs` and `generators.rs` are compiled here as is.
use {
    range_proof::generators::RangeProofGens,
    solana_zk_sdk::errors, // `crate::errors` in `range_proof/errors.rs`
    std::panic::catch_unwind,
};

#[allow(dead_code)]
#[path = "../src/range_proof"]
mod range_proof {
    pub mod errors;
    pub mod generators;
}

#[test]
fn generators_match_model() {
    assert!(RangeProofGens::new(u32::MAX as usize + 1).is_err());
    let points = |gens: &RangeProofGens, n| {
        let g: Vec<_> = gens.G(n).copied().collect();
        (g, gens.H(n).copied().collect::<Vec<_>>())
    };
    let all = RangeProofGens::new(256).unwrap();
    for c in [0, 1, 2, 64, 255] {
        let gens = RangeProofGens::new(c).unwrap();
        assert_eq!(gens.gens_capacity, c);
        for n in 0..=c {
            assert_eq!(points(&gens, n), points(&all, n), "c = {c}, n = {n}");
        }
        assert!(catch_unwind(|| gens.G(c + 1).count()).is_err(), "c = {c}");
        assert!(catch_unwind(|| gens.H(c + 1).count()).is_err(), "c = {c}");
        let mut grown = gens.clone();
        grown.increase_capacity(256).unwrap();
        assert_eq!(points(&grown, 256), points(&all, 256), "c = {c}");
    }
}
