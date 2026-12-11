//! A2.8 differential test, Rust half (`sigma.rs`): the sdk's pubkey validity `verify_proof`.
use solana_zk_sdk::{
    encryption::elgamal::ElGamalKeypair,
    zk_elgamal_proof_program::build_pubkey_validity_proof_data as build,
};

fn main() {
    let instance = ["P"];
    let proof = ["Y", "z"];
    let honest = |_| build(&ElGamalKeypair::new_rand()).unwrap();
    difftest::sigma::main("a2_8", &instance, &proof, || [(); 3].map(honest).to_vec())
}
