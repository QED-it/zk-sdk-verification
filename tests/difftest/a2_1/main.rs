//! A2.1 differential test, Rust half (`sigma.rs`): the sdk's ciphertext-commitment equality
//! `verify_proof`.
use solana_zk_sdk::{
    encryption::{elgamal::ElGamalKeypair, pedersen::Pedersen},
    zk_elgamal_proof_program::build_ciphertext_commitment_equality_proof_data,
};

fn main() {
    let instance = ["P", "C", "D", "C'"];
    let proof = ["Y_0", "Y_1", "Y_2", "z_s", "z_x", "z_r"];
    let honest = |amount: u64| {
        let kp = ElGamalKeypair::new_rand();
        let (ct, (cm, op)) = (kp.pubkey().encrypt(amount), Pedersen::new(amount));
        build_ciphertext_commitment_equality_proof_data(&kp, &ct, &cm, &op, amount).unwrap()
    };
    difftest::sigma::main("a2_1", &instance, &proof, || [55, 0, u64::MAX].map(honest).to_vec())
}
