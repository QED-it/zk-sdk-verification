//! The sigma tests' `msm` evaluator: a Lean half's output on stdin, with each block of `msm`
//! lines replaced by `verify`'s outcome: `ok` if the multiscalar multiplication is the identity,
//! else `msm`. A line is `msm <scalar> <point>`: the scalar's 32 bytes in hex, the point's
//! compressed bytes in hex, or `G` or `H`. A point that does not decompress gives
//! `deserialization`, as `verify`'s `Deserialization` error. The Lean cannot evaluate points
//! (`Interface/Curve.lean`'s axioms), so dalek evaluates the `msm` it builds.
use {
    curve25519_dalek::{
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::{IsIdentity, VartimeMultiscalarMul},
    },
    solana_zk_sdk::encryption::pedersen::{G, H},
    std::io::BufRead,
};

fn unhex(s: &str) -> [u8; 32] {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

/// The `msm`'s point, or `None` if it does not decompress.
fn point(s: &str) -> Option<RistrettoPoint> {
    match s {
        "G" => Some(G),
        "H" => Some(*H),
        _ => CompressedRistretto(unhex(s)).decompress(),
    }
}

/// `verify`'s outcome on the `msm` of `terms`.
fn eval(terms: &[(Scalar, Option<RistrettoPoint>)]) -> &'static str {
    let Some(points) = terms.iter().map(|t| t.1).collect::<Option<Vec<_>>>() else {
        return "deserialization";
    };
    let check = RistrettoPoint::vartime_multiscalar_mul(terms.iter().map(|t| t.0), points);
    if check.is_identity() { "ok" } else { "msm" }
}

fn main() {
    let mut terms = vec![];
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        if let Some([s, p]) = line.strip_prefix("msm ").map(|t| {
            <[&str; 2]>::try_from(t.split(' ').collect::<Vec<_>>()).unwrap()
        }) {
            terms.push((Scalar::from_canonical_bytes(unhex(s)).unwrap(), point(p)));
            continue;
        }
        if !terms.is_empty() {
            println!("{}", eval(&terms));
            terms.clear();
        }
        println!("{line}");
    }
    if !terms.is_empty() {
        println!("{}", eval(&terms));
    }
}
