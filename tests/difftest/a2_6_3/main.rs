//! A2.6 differential test, Rust half (`sigma.rs`): the sdk's batched grouped-ciphertext
//! validity `verify_proof`, 3 handles.
use solana_zk_sdk::zk_elgamal_proof_program::{
    build_batched_grouped_ciphertext_3_handles_validity_proof_data as build,
};

fn main() {
    let instance = [
        "P_1", "P_2", "P_3", "C_lo", "D_1_lo", "D_2_lo", "D_3_lo", "C_hi", "D_1_hi", "D_2_hi",
        "D_3_hi",
    ];
    let proof = ["Y_0", "Y_1", "Y_2", "Y_3", "z_r", "z_x"];
    difftest::sigma::grouped(
        "a2_6_3",
        &instance,
        &proof,
        |[p, p_2, p_3], [lo, hi], [x_lo, x_hi], [op_lo, op_hi]| {
            build(p, p_2, p_3, lo, hi, x_lo, x_hi, op_lo, op_hi).unwrap()
        },
    )
}
