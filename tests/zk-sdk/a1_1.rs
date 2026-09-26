//! A1.1 on the patched sdk: `Pedersen::with(x, r) == x*G + r*H`, `G` and `H` rebuilt per
//! `Interface/Curve.lean`. CI copies it into `zk-sdk/tests/`.
use {
    curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT as G, ristretto::RistrettoPoint, scalar::Scalar,
    },
    rand::rngs::OsRng,
    sha3::Sha3_512,
    solana_zk_sdk::encryption::pedersen::{Pedersen, PedersenOpening},
};

#[test]
fn with_eq_commit() {
    let h = RistrettoPoint::hash_from_bytes::<Sha3_512>(G.compress().as_bytes());
    let edges = [0, 1, u64::MAX]
        .into_iter()
        .flat_map(|x| [Scalar::ZERO, Scalar::ONE, -Scalar::ONE].map(|r| (x, r)));
    let random = (0..64).map(|_| (rand::random(), Scalar::random(&mut OsRng)));
    for (x, r) in edges.chain(random) {
        let c = Pedersen::with(x, &PedersenOpening::new(r));
        assert_eq!(*c.get_point(), Scalar::from(x) * G + r * h, "x = {x}, r = {r:?}");
    }
}
