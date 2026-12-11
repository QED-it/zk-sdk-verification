//! A2.3 differential test, Rust half (`sigma.rs`): the sdk's zero-ciphertext `verify_proof`.
use solana_zk_sdk::{
    encryption::elgamal::ElGamalKeypair,
    zk_elgamal_proof_program::build_zero_ciphertext_proof_data as build,
};

fn main() {
    let instance = ["P", "C", "D"];
    let proof = ["Y_P", "Y_D", "z"];
    let honest = |_| {
        let kp = ElGamalKeypair::new_rand();
        build(&kp, &kp.pubkey().encrypt(0u64)).unwrap()
    };
    difftest::sigma::main("a2_3", &instance, &proof, || [(); 3].map(honest).to_vec())
}
