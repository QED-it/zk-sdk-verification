# Upstream findings

Findings in the upstream sdk (`solana-program/zk-elgamal-proof`), by milestone, client-side
unless marked on-chain.

## A1

- `ElGamalKeypair::try_from(&[u8])` panics on a zero secret (e.g. 64 zero bytes) instead of
  returning `Err(KeypairDeserialization)`.

- `ElGamalKeypair::new_for_tests` (public) builds a keypair without the `s != 0` check.

- serde `Deserialize` builds a keypair without the `s != 0` check.

- HKDF version separation: HMAC zero-pads its key, the salt, to a 128-byte block, so versions
  `v1` and `v1 || 0x00` derive the same keys (`versionsSeparated_iff`,
  `Kdf.hkdf_eq_of_hmacKey_eq`). A future version must not differ from `v1` only by trailing
  `0x00` bytes.

- `derive_confidential_keys_from_ikm` panics instead of returning `Err` if the derived ElGamal
  secret is zero (the 64 HKDF bytes are a multiple of `ell`, probability about 2^-252):
  `ElGamalKeypair::new` asserts `s != 0` (`derive_confidential_keys_from_ikm_eq_deriveKeys`).
  Negligible, but the same shape as `try_from`'s zero-secret panic.

## A2

- Imperfect completeness: the provers do not avoid an identity commitment `Y`, which most
  verifiers reject, so an honest proof fails with negligible probability (e.g. all-zero random
  scalars). (A2.1-A2.8)

- Inconsistent input guards (on-chain): some verifiers reject an identity decrypt handle `D`,
  others (grouped-ciphertext validity, the second ciphertext of ciphertext-ciphertext equality)
  do not. `D = 0` gives `C = x·G`, so a small amount `x` is found by trial: a confidentiality
  issue, not a soundness one. It arises not only from `r = 0` but from the default ciphertext
  plus `add_amount`. Fix: reject `D = 0` when `P, C ≠ 0`. (A2.1-A2.6)

- Inconsistent keypair relation: the pubkey validity prover proves knowledge of `s⁻¹` with
  `s⁻¹·H = P`, the other provers of `s` with `s·P = H`. Using `s·P = H` would be consistent and
  remove its `s ≠ 0` assertion. (A2.1-A2.3, A2.8)

- Inconsistent check order (on-chain): the pubkey validity verifier checks `P ≠ 0` after
  updating the transcript, the others before. It accepts the same proofs. (A2.8)

- Doc errors: the batched 3-handles validity proof is documented with two handles and a
  randomized verifier (the prover is); the percentage-with-cap prover comments mislabel some
  commitments and proofs. (A2.6, A2.7)

## A3

- `RangeProof::verify` leaves absorbing the commitments and bit lengths to its caller, unlike
  the sigma verifiers; a caller that skips it is open to Frozen Heart forgeries. (A3.1 and A3.4)
