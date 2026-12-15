//! The inner-product prover against its hand model (`Model/RangeProof/FunsExternal.lean`): the
//! length and power-of-two errors; else the factors on the generators, then `rounds`, which
//! halves and folds until one item is left. The same result and transcript as `new`.
//! `range_proof` is crate-private: the files `inner_product.rs` and its tests read are compiled
//! here as is.
#![allow(non_snake_case)]
use {
    curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar, traits::MultiscalarMul},
    merlin::Transcript,
    rand::rngs::OsRng,
    range_proof::{errors::RangeProofGenerationError, inner_product::InnerProductProof},
    solana_zk_sdk::{
        errors,     // `crate::errors` in `range_proof/errors.rs`
        transcript, // `crate::transcript` in `range_proof/inner_product.rs`
        transcript::TranscriptProtocol,
    },
};

#[allow(dead_code)]
#[path = "../src/range_proof"]
mod range_proof {
    pub mod errors;
    pub mod generators;
    pub mod inner_product;
    pub mod util;
    /// The labels `inner_product.rs` reads (range-proof-transcript-labels.patch).
    mod labels {
        pub const L: &[u8] = b"L";
        pub const R: &[u8] = b"R";
        pub const U: &[u8] = b"u";
    }
}

/// `Model/RangeProof/FunsExternal.lean`'s `InnerProductProof.new`, line by line.
fn model(
    Q: &RistrettoPoint,
    G_factors: &[Scalar],
    H_factors: &[Scalar],
    G: Vec<RistrettoPoint>,
    H: Vec<RistrettoPoint>,
    mut a: Vec<Scalar>,
    mut b: Vec<Scalar>,
    transcript: &mut Transcript,
) -> Result<InnerProductProof, RangeProofGenerationError> {
    let n = G.len();
    if [H.len(), a.len(), b.len(), G_factors.len(), H_factors.len()]
        .iter()
        .any(|&l| l != n)
    {
        return Err(RangeProofGenerationError::GeneratorLengthMismatch);
    }
    if !n.is_power_of_two() {
        return Err(RangeProofGenerationError::InvalidBitSize);
    }
    transcript.inner_product_proof_domain_separator(n as u64);
    let scale =
        |f: &[Scalar], P: Vec<_>| -> Vec<_> { f.iter().zip(P).map(|(f, P)| f * P).collect() };
    let (mut G, mut H) = (scale(G_factors, G), scale(H_factors, H));
    let (mut L_vec, mut R_vec) = (vec![], vec![]);
    for _ in 0..n.ilog2() {
        let k = a.len() / 2;
        let ((aL, aR), (bL, bR)) = (a.split_at(k), b.split_at(k));
        let ((GL, GR), (HL, HR)) = (G.split_at(k), H.split_at(k));
        let ip = |x: &[Scalar], y: &[Scalar]| x.iter().zip(y).map(|(x, y)| x * y).sum::<Scalar>();
        let msm = |s: &[&[Scalar]], P: &[&[RistrettoPoint]]| {
            RistrettoPoint::multiscalar_mul(s.concat(), P.concat()).compress()
        };
        let L = msm(&[aL, bR, &[ip(aL, bR)]], &[GR, HL, &[*Q]]);
        let R = msm(&[aR, bL, &[ip(aR, bL)]], &[GL, HR, &[*Q]]);
        L_vec.push(L);
        R_vec.push(R);
        transcript.append_point(b"L", &L);
        transcript.append_point(b"R", &R);
        let u = transcript.challenge_scalar(b"u");
        let v = u.invert();
        (a, b) = (
            fold(aL, aR, |l, r| l * u + v * r),
            fold(bL, bR, |l, r| l * v + u * r),
        );
        (G, H) = (
            fold(GL, GR, |l, r| v * l + u * r),
            fold(HL, HR, |l, r| u * l + v * r),
        );
    }
    Ok(InnerProductProof {
        L_vec,
        R_vec,
        a: a[0],
        b: b[0],
    })
}

fn fold<T: Copy>(x: &[T], y: &[T], f: impl Fn(T, T) -> T) -> Vec<T> {
    x.iter().zip(y).map(|(x, y)| f(*x, *y)).collect()
}

fn scalars(n: usize) -> Vec<Scalar> {
    (0..n).map(|_| Scalar::random(&mut OsRng)).collect()
}

#[test]
fn inner_product_prover_matches_model() {
    // (n, length of `b`): accepted, then each error
    for (n, m) in [
        (1, 1),
        (2, 2),
        (4, 4),
        (8, 8),
        (64, 64),
        (4, 2),
        (0, 0),
        (3, 3),
    ] {
        let Q = RistrettoPoint::random(&mut OsRng);
        let (G_factors, H_factors, a, b) = (scalars(n), scalars(n), scalars(n), scalars(m));
        let points = || {
            (0..n)
                .map(|_| RistrettoPoint::random(&mut OsRng))
                .collect::<Vec<_>>()
        };
        let (G, H) = (points(), points());
        let (mut t_rust, mut t_model) = (Transcript::new(b"test"), Transcript::new(b"test"));
        let proof = |p: Result<InnerProductProof, _>| p.map(|p| p.to_bytes());
        assert_eq!(
            proof(InnerProductProof::new(
                &Q,
                &G_factors,
                &H_factors,
                G.clone(),
                H.clone(),
                a.clone(),
                b.clone(),
                &mut t_rust
            )),
            proof(model(&Q, &G_factors, &H_factors, G, H, a, b, &mut t_model)),
            "n = {n}, m = {m}"
        );
        let end = |t: &mut Transcript| t.challenge_scalar(b"end");
        assert_eq!(end(&mut t_rust), end(&mut t_model), "n = {n}, m = {m}");
    }
}
