//! A2.1 differential test, Rust half: the sdk's ciphertext-commitment equality verifier from
//! `vendor/`, so with our pre-patches, on `vectors.txt`. Its public entry is the program's
//! `CiphertextCommitmentEqualityProofData::verify_proof`, which parses the proof, then calls
//! `CiphertextCommitmentEqualityProof::verify`. Per vector: `verify`'s transcript (merlin's
//! `debug-transcript`), then its outcome (`outcome`).
//!
//! `cargo run --bin a2_1 -- generate` regenerates `vectors.txt` (fresh `OsRng` draws).
use {
    curve25519_dalek::scalar::Scalar,
    difftest::hex,
    merlin::Transcript,
    rand::rngs::OsRng,
    solana_zk_elgamal_proof_interface::proof_data::{
        CiphertextCommitmentEqualityProofContext, CiphertextCommitmentEqualityProofData,
    },
    solana_zk_sdk::{
        encryption::{
            elgamal::{ElGamalCiphertext, ElGamalKeypair, ElGamalPubkey, ElGamalSecretKey},
            pedersen::{Pedersen, PedersenCommitment, PedersenOpening, G, H},
        },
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

/// The challenges `c` and `w` on the instance and the proof: the 64 bytes merlin squeezes for
/// each, which the Lean half takes as `oracle`'s outputs.
fn challenges(pk: &[u8], ct: &[u8], cm: &[u8], proof: &[u8; 192]) -> ([u8; 64], [u8; 64]) {
    let mut t = Transcript::new_zk_elgamal_transcript(LABEL);
    t.append_message(b"pubkey", pk);
    t.append_message(b"ciphertext", ct);
    t.append_message(b"commitment", cm);
    t.ciphertext_commitment_equality_proof_domain_separator();
    let chunk = |i: usize| &proof[32 * i..32 * (i + 1)];
    for (i, label) in [b"Y_0", b"Y_1", b"Y_2"].into_iter().enumerate() {
        t.append_message(label, chunk(i));
    }
    let (mut c, mut w) = ([0; 64], [0; 64]);
    t.challenge_bytes(b"c", &mut c);
    for (i, label) in [b"z_s", b"z_x", b"z_r"].into_iter().enumerate() {
        t.append_message(label, chunk(3 + i));
    }
    t.challenge_bytes(b"w", &mut w);
    (c, w)
}

/// A proof on the nonces `y = [y_s, y_x, y_r]`, as `new` computes it for `amount`: the sdk's
/// prover draws `y` itself and rejects an inconsistent input.
fn prove_with(
    kp: &ElGamalKeypair,
    ct: &ElGamalCiphertext,
    cm: &PedersenCommitment,
    op: &PedersenOpening,
    amount: u64,
    [y_s, y_x, y_r]: [Scalar; 3],
) -> [u8; 192] {
    let (p, d) = (kp.pubkey().get_point(), ct.handle.get_point());
    let ys = [y_s * p, y_x * G + y_s * d, y_x * G + y_r * *H].map(|y| y.compress().to_bytes());
    let mut proof = [0; 192];
    proof[..96].copy_from_slice(&ys.concat());
    let (c, _) = challenges(&kp.pubkey().to_bytes(), &ct.to_bytes(), &cm.to_bytes(), &proof);
    let c = Scalar::from_bytes_mod_order_wide(&c);
    let s = kp.secret().get_scalar();
    let z = [c * s + y_s, c * Scalar::from(amount) + y_x, c * op.get_scalar() + y_r];
    proof[96..].copy_from_slice(&z.map(|z| z.to_bytes()).concat());
    proof
}

/// The vectors' lines: name, `P`, `(C, D)`, `C'`, the proof, then `c`'s and `w`'s bytes, in hex.
/// The cases of the crate's tests (`test_ciphertext_commitment_equality_proof_*`), proofs whose
/// nonces fail the commitment guard (`completeness_iff`), and mutations of an honest proof.
fn generate() -> String {
    let random = || std::array::from_fn(|_| Scalar::random(&mut OsRng));
    let mut lines = String::new();
    let mut push = |name: &str,
                    kp: &ElGamalKeypair,
                    ct: &ElGamalCiphertext,
                    cm: &PedersenCommitment,
                    proof: [u8; 192]| {
        let (pk, ct, cm) = (kp.pubkey().to_bytes(), ct.to_bytes(), cm.to_bytes());
        let (c, w) = challenges(&pk, &ct, &cm, &proof);
        let fields = [hex(&pk), hex(&ct), hex(&cm), hex(&proof), hex(&c), hex(&w)];
        lines += &format!("{name} {}\n", fields.join(" "));
    };
    let kp = ElGamalKeypair::new_rand();
    // Honest proofs, from the sdk's prover. The first, `honest`, is kept with its instance for
    // the mutations below.
    let mut honest = None;
    for (name, amount) in [("honest", 55), ("honest_0", 0), ("honest_max", u64::MAX)] {
        let (ct, (cm, op)) = (kp.pubkey().encrypt(amount), Pedersen::new(amount));
        let data = build_ciphertext_commitment_equality_proof_data(&kp, &ct, &cm, &op, amount);
        let proof = data.unwrap().proof.0;
        push(name, &kp, &ct, &cm, proof);
        honest.get_or_insert((ct, cm, proof));
    }
    let (honest_ct, honest_cm, honest) = honest.unwrap();
    // A commitment to another amount.
    let ct = kp.pubkey().encrypt(55u64);
    let (cm, op) = Pedersen::new(77u64);
    push("other_amount", &kp, &ct, &cm, prove_with(&kp, &ct, &cm, &op, 55, random()));
    // The identity in the instance: as `P`, then as `C'`, then as `C`.
    let zero_pk = ElGamalPubkey::try_from([0u8; 32].as_slice()).unwrap();
    let kp0 = ElGamalKeypair::new_for_tests(zero_pk, ElGamalSecretKey::new_rand());
    let ct0 = kp0.pubkey().encrypt(55u64);
    let (cm, op) = Pedersen::new(55u64);
    push("identity_pubkey", &kp0, &ct0, &cm, prove_with(&kp0, &ct0, &cm, &op, 55, random()));
    let zero_cm = PedersenCommitment::from_bytes(&[0; 32]).unwrap();
    let zero_op = PedersenOpening::from_bytes(&[0; 32]).unwrap();
    let ct_0 = kp.pubkey().encrypt(0u64);
    let proof = prove_with(&kp, &ct_0, &zero_cm, &zero_op, 0, random());
    push("identity_commitment", &kp, &ct_0, &zero_cm, proof);
    let mut ct_bytes = honest_ct.to_bytes();
    ct_bytes[..32].fill(0);
    let zero_c = ElGamalCiphertext::from_bytes(&ct_bytes).unwrap();
    push("identity_ciphertext_commitment", &kp, &zero_c, &honest_cm, honest);
    // Nonces failing the commitment guard: `y = 0` gives `Y_0 = 0`.
    let proof = prove_with(&kp, &ct, &cm, &op, 55, [Scalar::ZERO; 3]);
    push("nonces_zero", &kp, &ct, &cm, proof);
    // Mutations of the honest proof `(Y_0, Y_1, Y_2, z_s, z_x, z_r)`, on its instance.
    let mutate = |i: usize, f: &dyn Fn(&mut [u8])| {
        let mut proof = honest;
        f(&mut proof[32 * i..32 * (i + 1)]);
        proof
    };
    // Not a valid encoding: the guard passes, `decompress` fails.
    push("Y_1_invalid", &kp, &honest_ct, &honest_cm, mutate(1, &|b| b.fill(0xff)));
    // The identity as `Y_2`: the sdk has absorbed `Y_0` and `Y_1` when it rejects it.
    push("Y_2_identity", &kp, &honest_ct, &honest_cm, mutate(2, &|b| b.fill(0)));
    let plus_one = |b: &mut [u8]| {
        let z = Scalar::from_canonical_bytes(b.try_into().unwrap()).unwrap() + Scalar::ONE;
        b.copy_from_slice(z.as_bytes());
    };
    push("z_s_plus_one", &kp, &honest_ct, &honest_cm, mutate(3, &plus_one));
    // Not canonical: `from_bytes` rejects it.
    push("z_x_not_canonical", &kp, &honest_ct, &honest_cm, mutate(4, &|b| b.fill(0xff)));
    lines
}

fn unhex<const N: usize>(s: &str) -> [u8; N] {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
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

/// Runs `verify_proof` on each vector of `vectors.txt`: its transcript (merlin's
/// `debug-transcript`), then its outcome.
fn verify_vectors() {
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

fn main() {
    if std::env::args().nth(1).as_deref() == Some("generate") {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/a2_1/vectors.txt");
        return std::fs::write(path, generate()).unwrap();
    }
    verify_vectors();
}
