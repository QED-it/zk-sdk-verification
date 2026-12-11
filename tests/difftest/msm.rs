//! The sigma tests' `msm` evaluator: a Lean half's output on stdin, each block of
//! `msm <scalar> <point>` lines (hex, or `G`/`H`) replaced by `verify`'s outcome on it: `accept`
//! if the multiscalar multiplication is the identity, `reject: msm` if not, or
//! `reject: deserialization` if a point (a `Y`) does not decompress.
use {
    curve25519_dalek::{
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::{IsIdentity, VartimeMultiscalarMul},
    },
    difftest::unhex,
    solana_zk_sdk::encryption::pedersen::{G, H},
    std::{io::BufRead, mem},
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
        return "reject: deserialization";
    };
    let check = RistrettoPoint::vartime_multiscalar_mul(terms.iter().map(|t| t.0), points);
    if check.is_identity() { "accept" } else { "reject: msm" }
}

fn main() {
    let mut terms = vec![];
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        if let Some(t) = line.strip_prefix("msm ") {
            let [s, p] = t.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            let s = Scalar::from_canonical_bytes(unhex(s).try_into().unwrap()).unwrap();
            terms.push((s, point(p)));
            continue;
        }
        if !terms.is_empty() {
            println!("{}", eval(&mem::take(&mut terms)));
        }
        println!("{line}");
    }
    if !terms.is_empty() {
        println!("{}", eval(&terms));
    }
}
