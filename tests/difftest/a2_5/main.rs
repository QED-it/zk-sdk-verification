//! A2.5 differential test, Rust half (`sigma.rs`): the sdk's grouped-ciphertext validity
//! `verify_proof`, 3 handles.
use solana_zk_sdk::zk_elgamal_proof_program::{
    build_grouped_ciphertext_3_handles_validity_proof_data as build,
};

fn main() {
    let instance = ["P_1", "P_2", "P_3", "C", "D_1", "D_2", "D_3"];
    let proof = ["Y_0", "Y_1", "Y_2", "Y_3", "z_r", "z_x"];
    difftest::sigma::grouped("a2_5", &instance, &proof, |[p, p_2, p_3], [ct], [x], [op]| {
        build(p, p_2, p_3, ct, x, op).unwrap()
    })
}
