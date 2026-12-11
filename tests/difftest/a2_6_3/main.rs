//! A2.6 differential test, Rust half (`sigma.rs`): the sdk's batched grouped-ciphertext
//! validity `verify_proof`, 3 handles.
use solana_zk_sdk::{
    encryption::{
        elgamal::{ElGamalKeypair, ElGamalPubkey},
        grouped_elgamal::GroupedElGamal,
        pedersen::PedersenOpening,
    },
    zk_elgamal_proof_program::{
        build_batched_grouped_ciphertext_3_handles_validity_proof_data as build,
    },
};

fn main() {
    let instance = [
        "P_1", "P_2", "P_3", "C_lo", "D_1_lo", "D_2_lo", "D_3_lo", "C_hi", "D_1_hi", "D_2_hi",
        "D_3_hi",
    ];
    let proof = ["Y_0", "Y_1", "Y_2", "Y_3", "z_r", "z_x"];
    let honest = |lo: u64, hi: u64, p_3: Option<ElGamalPubkey>| {
        let [p, p_2] = [(); 2].map(|_| *ElGamalKeypair::new_rand().pubkey());
        let p_3 = p_3.unwrap_or(*ElGamalKeypair::new_rand().pubkey());
        let [op_lo, op_hi] = [(); 2].map(|_| PedersenOpening::new_rand());
        let ct_lo = GroupedElGamal::encrypt_with([&p, &p_2, &p_3], lo, &op_lo);
        let ct_hi = GroupedElGamal::encrypt_with([&p, &p_2, &p_3], hi, &op_hi);
        build(&p, &p_2, &p_3, &ct_lo, &ct_hi, lo, hi, &op_lo, &op_hi).unwrap()
    };
    // The last: the identity as `P_3`, a Token-2022 auditor's, so `D_3_lo = D_3_hi = Y_3 = 0`.
    let zero = ElGamalPubkey::try_from([0u8; 32].as_slice()).unwrap();
    difftest::sigma::main("a2_6_3", &instance, &proof, || {
        vec![
            honest(55, 77, None),
            honest(0, 0, None),
            honest(u64::MAX, u64::MAX, None),
            honest(55, 77, Some(zero)),
        ]
    })
}
