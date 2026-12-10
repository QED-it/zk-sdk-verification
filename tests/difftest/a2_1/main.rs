//! A2.1 differential test, Rust half: the sdk's `verify_proof` (`vendor/`, so with our
//! pre-patches) on `vectors.txt`, printing per vector its transcript (merlin's
//! `debug-transcript`), then its outcome. `cargo run --bin a2_1 -- generate` regenerates them.
use {
    curve25519_dalek::scalar::Scalar,
    difftest::{hex, unhex},
    merlin::Transcript,
    solana_zk_elgamal_proof_interface::proof_data::{
        CiphertextCommitmentEqualityProofContext, CiphertextCommitmentEqualityProofData,
    },
    solana_zk_sdk::{
        encryption::{elgamal::ElGamalKeypair, pedersen::Pedersen},
        transcript::TranscriptProtocol,
        zk_elgamal_proof_program::{
            build_ciphertext_commitment_equality_proof_data, errors::ProofVerificationError,
            VerifyZkProof,
        },
    },
    solana_zk_sdk_pod::{
        encryption::{
            elgamal::{PodElGamalCiphertext, PodElGamalPubkey},
            pedersen::PodPedersenCommitment,
        },
        sigma_proofs::PodCiphertextCommitmentEqualityProof,
    },
};

/// `verify_proof`'s transcript label.
const LABEL: &[u8] = b"ciphertext-commitment-equality-instruction";

/// The instance and the proof, ten 32-byte chunks: `P, C, D, C', Y_0, Y_1, Y_2, z_s, z_x, z_r`.
type Vector = [u8; 320];

/// The challenges `c` and `w` on `v`: the 64 bytes merlin squeezes for each, which the Lean half
/// takes as `oracle`'s outputs.
fn challenges(v: &Vector) -> ([u8; 64], [u8; 64]) {
    let chunk = |i: usize| &v[32 * i..32 * (i + 1)];
    let mut t = Transcript::new_zk_elgamal_transcript(LABEL);
    t.append_message(b"pubkey", chunk(0));
    t.append_message(b"ciphertext", &v[32..96]);
    t.append_message(b"commitment", chunk(3));
    t.ciphertext_commitment_equality_proof_domain_separator();
    for (i, label) in [b"Y_0", b"Y_1", b"Y_2"].into_iter().enumerate() {
        t.append_message(label, chunk(4 + i));
    }
    let (mut c, mut w) = ([0; 64], [0; 64]);
    t.challenge_bytes(b"c", &mut c);
    for (i, label) in [b"z_s", b"z_x", b"z_r"].into_iter().enumerate() {
        t.append_message(label, chunk(7 + i));
    }
    t.challenge_bytes(b"w", &mut w);
    (c, w)
}

/// The vectors' lines: name, `P`, `C ‖ D`, `C'`, the proof, then `c`'s and `w`'s bytes, in hex.
/// Honest proofs from the sdk's prover, then one-chunk mutations of the first, one per rejection.
fn generate() -> String {
    let kp = ElGamalKeypair::new_rand();
    let honest = |amount: u64| -> Vector {
        let (ct, (cm, op)) = (kp.pubkey().encrypt(amount), Pedersen::new(amount));
        let data = build_ciphertext_commitment_equality_proof_data(&kp, &ct, &cm, &op, amount);
        let (ctx, proof) = data.map(|d| (d.context, d.proof)).unwrap();
        let parts = [&ctx.pubkey.0[..], &ctx.ciphertext.0, &ctx.commitment.0, &proof.0];
        parts.concat().try_into().unwrap()
    };
    let mut lines = String::new();
    let mut push = |name: &str, v: Vector| {
        let (c, w) = challenges(&v);
        let fields = [&v[..32], &v[32..96], &v[96..128], &v[128..], &c, &w].map(hex);
        lines += &format!("{name} {}\n", fields.join(" "));
    };
    let first = honest(55);
    push("honest", first);
    push("honest_0", honest(0));
    push("honest_max", honest(u64::MAX));
    let mutate = |i: usize, f: &dyn Fn(&mut [u8])| {
        let mut v = first;
        f(&mut v[32 * i..32 * (i + 1)]);
        v
    };
    let zero = |b: &mut [u8]| b.fill(0);
    // Not a valid encoding (`Y`: the guard passes, `decompress` fails) or not canonical (`z`).
    let invalid = |b: &mut [u8]| b.fill(0xff);
    // The identity in the instance: the input guard.
    for (i, name) in ["P", "C", "D", "C'"].into_iter().enumerate() {
        push(&format!("identity_{name}"), mutate(i, &zero));
    }
    // A commitment to another amount as `C'`: the batched check.
    let other = Pedersen::new(77u64).0.to_bytes();
    push("other_amount", mutate(3, &|b| b.copy_from_slice(&other)));
    // The identity as `Y_0`, as the nonces `y = 0` give (`completeness_iff`), and as `Y_2`, after
    // the sdk has absorbed `Y_0` and `Y_1`.
    push("Y_0_identity", mutate(4, &zero));
    push("Y_1_invalid", mutate(5, &invalid));
    push("Y_2_identity", mutate(6, &zero));
    let plus_one = |b: &mut [u8]| {
        let z = Scalar::from_canonical_bytes(b.try_into().unwrap()).unwrap() + Scalar::ONE;
        b.copy_from_slice(z.as_bytes());
    };
    push("z_s_plus_one", mutate(7, &plus_one));
    push("z_x_not_canonical", mutate(8, &invalid));
    lines
}

/// `verify_proof`'s outcome: `ok`, or where it rejects, from its error. `input guard` and
/// `commitment guard` are `verify`'s identity checks on `X` and on `Y`; `deserialization` a `z`
/// that is not canonical (`from_bytes`) or a `Y` that does not decompress; `msm` the batched check.
fn outcome(result: Result<(), ProofVerificationError>) -> &'static str {
    let Err(error) = result else { return "ok" };
    let ProofVerificationError::SigmaProof(_, kind) = error else { panic!("{error:?}") };
    match format!("{kind:?}").as_str() {
        "IdentityPoint" => "input guard",
        "Transcript(ValidationError)" => "commitment guard",
        "Deserialization" => "deserialization",
        "AlgebraicRelation" => "msm",
        other => panic!("{other}"),
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("generate") {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/a2_1/vectors.txt");
        return std::fs::write(path, generate()).unwrap();
    }
    for line in include_str!("vectors.txt").lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        println!("vector {}", fields[0]);
        let data = CiphertextCommitmentEqualityProofData {
            context: CiphertextCommitmentEqualityProofContext {
                pubkey: PodElGamalPubkey(unhex(fields[1])),
                ciphertext: PodElGamalCiphertext(unhex(fields[2])),
                commitment: PodPedersenCommitment(unhex(fields[3])),
            },
            proof: PodCiphertextCommitmentEqualityProof(unhex(fields[4])),
        };
        println!("{}", outcome(data.verify_proof()));
    }
}
