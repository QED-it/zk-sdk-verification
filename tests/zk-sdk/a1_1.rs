//! A1.1 on the sdk: `Pedersen::with(x, r)` and `Pedersen::new(x)` commit to `x*G + r*H`, `G`
//! and `H` rebuilt per `Interface/Curve.lean` and nonzero. CI copies it into `zk-sdk/tests/`
//! and runs it with and without the pre-patches.
use {
    curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT as G, ristretto::RistrettoPoint, scalar::Scalar,
        traits::IsIdentity,
    },
    rand::rngs::OsRng,
    sha3::Sha3_512,
    solana_zk_sdk::encryption::pedersen::{Pedersen, PedersenOpening},
};

#[test]
fn with_and_new_eq_commit() {
    let h = RistrettoPoint::hash_from_bytes::<Sha3_512>(G.compress().as_bytes());
    assert!(!G.is_identity() && !h.is_identity(), "G_ne_zero, H_ne_zero");
    let commit = |x: u64, r: &Scalar| Scalar::from(x) * G + r * h;
    let edges = [0, 1, u64::MAX]
        .into_iter()
        .flat_map(|x| [Scalar::ZERO, Scalar::ONE, -Scalar::ONE].map(|r| (x, r)));
    let random = (0..64).map(|_| (rand::random(), Scalar::random(&mut OsRng)));
    for (x, r) in edges.chain(random) {
        let c = Pedersen::with(x, &PedersenOpening::new(r));
        assert_eq!(*c.get_point(), commit(x, &r), "x = {x}, r = {r:?}");
        let (c, o) = Pedersen::new(x);
        assert_eq!(*c.get_point(), commit(x, o.get_scalar()), "x = {x}");
    }
}
