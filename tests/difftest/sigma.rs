//! The sigma tests' shared Rust half: the sdk's `verify_proof` (`vendor/`, pre-patched) on a
//! test's vectors, printing each one's transcript (merlin's) and outcome. `-- generate` writes the
//! vectors from a fixed seed (`getrandom/`), which `ci_checks.py difftest` checks against
//! `vectors.sha256` (`sha256sum target/a2_*.vectors`).
use {
    crate::{hex, unhex},
    bytemuck::{bytes_of, pod_read_unaligned, Pod},
    solana_zk_sdk::{
        encryption::{
            elgamal::{ElGamalKeypair, ElGamalPubkey},
            grouped_elgamal::{GroupedElGamal, GroupedElGamalCiphertext},
            pedersen::PedersenOpening,
        },
        zk_elgamal_proof_program::{errors::ProofVerificationError, VerifyZkProof},
    },
    std::{array, env, fs, process::Command},
};

/// `verify_proof`'s outcome: `accept`, or `reject:` `input guard` / `commitment guard` (the
/// identity in `X` / `Y`), `deserialization` (a bad `z` or `Y`) or `msm` (the batched check).
fn outcome(result: Result<(), ProofVerificationError>) -> &'static str {
    let Err(error) = result else { return "accept" };
    let ProofVerificationError::SigmaProof(_, kind) = error else { panic!("{error:?}") };
    match format!("{kind:?}").as_str() {
        "IdentityPoint" => "reject: input guard",
        "Transcript(ValidationError)" => "reject: commitment guard",
        "Deserialization" => "reject: deserialization",
        "AlgebraicRelation" => "reject: msm",
        other => panic!("{other}"),
    }
}

/// `ell` in hex (little-endian): the least non-canonical scalar, and no point's encoding (odd).
const ELL: &str = "edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010";

/// The vectors, each a name and the data in hex: the `honest` ones, then the first with one field
/// replaced by zeros, by the second's and, in `proof`, by `ELL`. Fields are 32 bytes, but
/// `instance`'s last fills the rest (A2.7's 8-byte cap).
fn vectors<T: Pod>(instance: &[&str], proof: &[&str], honest: &[T]) -> Vec<String> {
    let line = |name: String, v: &[u8]| format!("{name} {}", hex(v));
    let mut lines: Vec<String> =
        honest.iter().enumerate().map(|(i, d)| line(format!("honest_{i}"), bytes_of(d))).collect();
    let (last, mut start) = (size_of::<T>() - 32 * (instance.len() + proof.len() - 1), 0);
    for (i, field) in instance.iter().chain(proof).enumerate() {
        let range = start..start + if i + 1 == instance.len() { last } else { 32 };
        start = range.end;
        let mut replace = |how: &str, by: &[u8]| {
            let mut v = bytes_of(&honest[0]).to_vec();
            v[range.clone()].copy_from_slice(by);
            lines.push(line(format!("{field}_{how}"), &v));
        };
        replace("zero", &[0; 32][..range.len()]);
        replace("other", &bytes_of(&honest[1])[range.clone()]);
        if i >= instance.len() {
            replace("invalid", &unhex(ELL));
        }
    }
    lines
}

/// `vectors`, each followed by its challenges, `oracle`'s for the Lean half: the bytes merlin
/// squeezes in a run on them (its `PRF` lines).
fn with_challenges(path: &str, vectors: &[String]) -> String {
    fs::write(path, vectors.join("\n")).unwrap();
    let run = Command::new(env::current_exe().unwrap()).output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let trace = String::from_utf8(run.stdout).unwrap();
    let lines = vectors.iter().zip(trace.split("vector ").skip(1)).map(|(vector, run)| {
        let prfs = run.lines().filter_map(|ln| ln.trim().strip_prefix("PRF: "));
        format!("{vector}{}\n", prfs.map(|prf| format!(" {prf}")).collect::<String>())
    });
    lines.collect()
}

/// Prints per vector of `path` its name, its transcript (merlin's) and `verify_proof`'s outcome.
fn verify_vectors<T: Pod + VerifyZkProof>(path: &str) {
    for line in fs::read_to_string(path).unwrap().lines() {
        let words: Vec<&str> = line.split(' ').collect();
        println!("vector {}", words[0]);
        println!("{}", outcome(pod_read_unaligned::<T>(&unhex(words[1])).verify_proof()));
    }
}

/// A test's Rust half on the proof data `T`: `generate` its vectors, or verify them.
pub fn main<T: Pod + VerifyZkProof>(
    test: &str,
    instance: &[&str],
    proof: &[&str],
    honest: impl Fn() -> Vec<T>,
) {
    let path = format!("{}/target/{test}.vectors", env!("CARGO_MANIFEST_DIR"));
    if env::args().nth(1).as_deref() == Some("generate") {
        let vectors = vectors(instance, proof, &honest());
        return fs::write(&path, with_challenges(&path, &vectors)).unwrap();
    }
    verify_vectors::<T>(&path);
}

/// `main` for a grouped-validity test (A2.4 to A2.6): `build` on `M` amounts under `N` keys.
/// Honest at 55 (77), 0 and `u64::MAX`, then at 55 (77) with the identity as the last key, which
/// the verifier allows, so its handles and `Y` are `0`.
pub fn grouped<T: Pod + VerifyZkProof, const N: usize, const M: usize>(
    test: &str,
    instance: &[&str],
    proof: &[&str],
    build: impl Fn(
        [&ElGamalPubkey; N],
        [&GroupedElGamalCiphertext<N>; M],
        [u64; M],
        [&PedersenOpening; M],
    ) -> T,
) {
    let key = || *ElGamalKeypair::new_rand().pubkey();
    let honest = |x: [u64; M], last: ElGamalPubkey| {
        let keys: [_; N] = array::from_fn(|i| if i + 1 < N { key() } else { last });
        let ops: [_; M] = array::from_fn(|_| PedersenOpening::new_rand());
        let cts = array::from_fn(|j| GroupedElGamal::encrypt_with(keys.each_ref(), x[j], &ops[j]));
        build(keys.each_ref(), cts.each_ref(), x, ops.each_ref())
    };
    let x = array::from_fn(|j| [55, 77][j]);
    main(test, instance, proof, || {
        let zero = ElGamalPubkey::default();
        vec![honest(x, key()), honest([0; M], key()), honest([u64::MAX; M], key()), honest(x, zero)]
    })
}
