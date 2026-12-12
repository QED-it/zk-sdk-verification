//! A2.4 differential test, Rust half (`sigma.rs`): the sdk's grouped-ciphertext validity
//! `verify_proof`, 2 handles.
use solana_zk_sdk::zk_elgamal_proof_program::{
    build_grouped_ciphertext_2_handles_validity_proof_data as build,
};

fn main() {
    let instance = ["P_1", "P_2", "C", "D_1", "D_2"];
    let proof = ["Y_0", "Y_1", "Y_2", "z_r", "z_x"];
    difftest::sigma::grouped("a2_4", &instance, &proof, |[p, p_2], [ct], [x], [op]| {
        build(p, p_2, ct, x, op).unwrap()
    })
}
