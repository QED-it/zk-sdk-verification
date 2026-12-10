//! A2.2 differential test, Rust half (`sigma.rs`): the sdk's ciphertext-ciphertext equality
//! `verify_proof`.
use solana_zk_sdk::{
    encryption::{elgamal::ElGamalKeypair, pedersen::PedersenOpening},
    zk_elgamal_proof_program::build_ciphertext_ciphertext_equality_proof_data as build,
};

fn main() {
    let fields = ["P_1", "P_2", "C_1", "D_1", "C_2", "D_2"];
    let proof = ["Y_0", "Y_1", "Y_2", "Y_3", "z_s", "z_x", "z_r"];
    let honest = |amount: u64| {
        let (kp, kp_2) = (ElGamalKeypair::new_rand(), ElGamalKeypair::new_rand());
        let op = PedersenOpening::new_rand();
        let (ct, ct_2) = (kp.pubkey().encrypt(amount), kp_2.pubkey().encrypt_with(amount, &op));
        build(&kp, kp_2.pubkey(), &ct, &ct_2, &op, amount).unwrap()
    };
    let honest = || [55, 0, u64::MAX].map(honest).to_vec();
    difftest::sigma::main("a2_2", &[&fields[..], &proof].concat(), fields.len(), honest)
}
