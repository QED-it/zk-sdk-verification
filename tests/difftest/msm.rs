//! The sigma tests' `msm` evaluator: a Lean half's output on stdin, each block of
//! `msm <scalar> <point>` lines (hex, or `G`/`H`) replaced by `verify`'s outcome on it: `ok` if
//! the sum is the identity, else `msm`, or `deserialization` if a point (a `Y`) does not decompress.
use {
    curve25519_dalek::{
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::{IsIdentity, VartimeMultiscalarMul},
    },
    difftest::unhex,
    solana_zk_sdk::encryption::pedersen::{G, H},
    std::io::BufRead,
};

/// The `msm`'s point, or `None` if it does not decompress.
fn point(s: &str) -> Option<RistrettoPoint> {
    match s {
        "G" => Some(G),
        "H" => Some(*H),
        _ => CompressedRistretto::from_slice(&unhex(s)).unwrap().decompress(),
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
            let s = Scalar::from_canonical_bytes(unhex(s).try_into().unwrap()).unwrap();
            terms.push((s, point(p)));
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
