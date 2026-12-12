//! A2.7 differential test, Rust half (`sigma.rs`): the sdk's percentage-with-cap `verify_proof`.
use solana_zk_sdk::{
    encryption::pedersen::Pedersen,
    zk_elgamal_proof_program::build_percentage_with_cap_proof_data as build,
};

fn main() {
    let instance = ["C_fee", "C_delta", "C_claimed", "m"];
    let proof = ["Y_max", "z_max", "c_max", "Y_delta", "Y_claimed", "z_x", "z_delta", "z_claimed"];
    let honest = |fee: u64, m: u64, delta: u64, claimed: u64| {
        let [(c_fee, o_fee), (c_delta, o_delta), (c_claimed, o_claimed)] =
            [fee, delta, claimed].map(Pedersen::new);
        build(&c_fee, &o_fee, fee, &c_delta, &o_delta, claimed, &c_claimed, &o_claimed, m).unwrap()
    };
    // A fee under the cap `m` proves the equality branch (`delta = claimed`); a fee at it, the max
    // branch, here with `delta != claimed`.
    difftest::sigma::main("a2_7", &instance, &proof, || {
        vec![
            honest(1, 3, 9600, 9600),
            honest(5, 5, 77, 100),
            honest(0, u64::MAX, 0, 0),
            honest(0, 0, u64::MAX, 1),
        ]
    })
}
