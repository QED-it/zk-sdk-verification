//! Transcript differential test, Rust half: the sdk's `transcript.rs` from `vendor/`, so with
//! our pre-patches, on edge inputs; merlin's `debug-transcript` prints each operation
//! (`scripts/differential_testing.py`).
use {
    curve25519_dalek::{ristretto::CompressedRistretto, scalar::Scalar},
    merlin::Transcript,
    transcript::TranscriptProtocol,
};

#[path = "../../../vendor/zk-elgamal-proof/zk-sdk/src/transcript.rs"]
mod transcript;

// `transcript.rs`'s crate imports. The diff checks this domain against the Lean's, which
// `TRANSCRIPT_DOMAIN_eq_transcriptDomain` ties to the sdk's.
const TRANSCRIPT_DOMAIN: &[u8] = b"solana-zk-elgamal-proof-program-v1";
mod errors {
    pub enum TranscriptError {
        ValidationError,
    }
}

fn main() {
    let mut oks = vec![];
    for label in [b"".as_slice(), b"label"] {
        let mut t = Transcript::new_zk_elgamal_transcript(label);
        for n in [0, 1, u64::MAX] {
            t.range_proof_domain_separator(n);
            t.inner_product_proof_domain_separator(n);
            t.grouped_ciphertext_validity_proof_domain_separator(n);
            t.batched_grouped_ciphertext_validity_proof_domain_separator(n);
        }
        t.ciphertext_ciphertext_equality_proof_domain_separator();
        t.ciphertext_commitment_equality_proof_domain_separator();
        t.zero_ciphertext_proof_domain_separator();
        t.percentage_with_cap_proof_domain_separator();
        t.pubkey_proof_domain_separator();
        for s in [Scalar::ZERO, Scalar::ONE, -Scalar::ONE] {
            t.append_scalar(b"s", &s);
        }
        // [0, ..., 0, 1]: one bit off the identity
        let near_identity = std::array::from_fn(|i| (i == 31) as u8);
        // Only the identity encoding is rejected: [0xff; 32], not a valid point, is still accepted.
        for p in [[0; 32], near_identity, [0xff; 32]].map(CompressedRistretto) {
            t.append_point(b"P", &p);
            oks.push(t.validate_and_append_point(b"V", &p).is_ok());
        }
        // Absorb between two challenges: the transcript continues after a squeeze.
        t.challenge_scalar(b"c");
        t.append_scalar(b"s", &Scalar::ONE);
        t.challenge_scalar(b"c");
    }
    println!("validate {oks:?}");
}
