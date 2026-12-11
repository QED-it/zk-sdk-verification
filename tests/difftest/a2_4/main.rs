//! A2.4 differential test, Rust half (`sigma.rs`): the sdk's grouped-ciphertext validity
//! `verify_proof`, 2 handles.
use solana_zk_sdk::{
    encryption::{
        elgamal::{ElGamalKeypair, ElGamalPubkey},
        grouped_elgamal::GroupedElGamal,
        pedersen::PedersenOpening,
    },
    zk_elgamal_proof_program::build_grouped_ciphertext_2_handles_validity_proof_data as build,
};

fn main() {
    let instance = ["P_1", "P_2", "C", "D_1", "D_2"];
    let proof = ["Y_0", "Y_1", "Y_2", "z_r", "z_x"];
    let key = || *ElGamalKeypair::new_rand().pubkey();
    let honest = |amount: u64, p_2: ElGamalPubkey| {
        let (p, op) = (key(), PedersenOpening::new_rand());
        let ct = GroupedElGamal::encrypt_with([&p, &p_2], amount, &op);
        build(&p, &p_2, &ct, amount, &op).unwrap()
    };
    // The last: the identity as `P_2`, a Token-2022 auditor's, so `D_2 = Y_2 = 0`.
    let zero = ElGamalPubkey::default();
    difftest::sigma::main("a2_4", &instance, &proof, || {
        vec![honest(55, key()), honest(0, key()), honest(u64::MAX, key()), honest(55, zero)]
    })
}
