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

- Imperfect completeness: no sigma prover (`new`) checks its commitments `Y`, but every verifier
  rejects an identity `Y`, except the last `Y` of `ZeroCiphertextProof` and of the
  grouped-ciphertext validity proofs (2 or 3 handles, batched or not). So an honest proof is
  rejected iff a checked `Y` is the identity, as when the scalars `new` draws are all zero, which
  happens with negligible probability (`completeness_iff`, `new_verify_fails`,
  `completeness_prob`, `new_verify_prob`). (A2.1-A2.8)
- Inconsistent input guards (on-chain): the verifiers of `ZeroCiphertextProof` and
  `CiphertextCommitmentEqualityProof` reject an identity handle `D`, and that of
  `CiphertextCiphertextEqualityProof` rejects one in its first ciphertext only; the
  grouped-ciphertext validity verifiers do not check their handles. For
  `(C, D) = (r·H + x·G, r·P)` with `P ≠ 0`, `D = 0` means `r = 0`, so `C = x·G`: `x` is then
  the discrete logarithm of `C`, and a small `x`, or one in a known set, is found by trying
  candidates. This is a confidentiality issue, not a soundness one. `encrypt` draws `r = 0`
  with probability `1/ell`, but `D = 0` also arises deterministically:
  `ElGamalCiphertext::default()` is `(0, 0)`, and `add_amount` keeps `D`. The checks on `D`
  are by design (`CiphertextCiphertextEqualityProof::verify` documents them; `completeness_*`
  assume them). Fix: reject `D = 0` when `P, C ≠ 0`. This still accepts `D = 0` when `P = 0`,
  where `D = 0` for every `r`, and `(C, D) = (0, 0)` where `C = 0` is allowed
  (`CiphertextCiphertextEqualityProof`'s second ciphertext). (A2.1-A2.6)
- Inconsistent keypair relation: `PubkeyValidityProof::new` asserts `s ≠ 0`, inverts `s` and
  proves knowledge of `s⁻¹` with `s⁻¹·H = P`. The `new` of `ZeroCiphertextProof`,
  `CiphertextCommitmentEqualityProof` and `CiphertextCiphertextEqualityProof` proves knowledge of
  `s` with `s·P = H` instead (`new_eq_prove` in each). Switching `PubkeyValidityProof` to
  `s·P = H` would make it consistent with them, and `new` would no longer need the assertion:
  `s·P = H` already implies `s ≠ 0`, as `H ≠ 0`. (A2.1-A2.3, A2.8)
- Inconsistent check order (on-chain): unlike the other verifiers, `PubkeyValidityProof::verify`
  checks that `P` is not the identity after absorbing `P` and the domain separator, not before.
  This does not change what it accepts (`verify_eq_verify`). (A2.8)
- Doc errors: `BatchedGroupedCiphertext3HandlesValidityProof` is documented as having two
  handles, and its `verify`, not `new`, as randomized (`OsRng`). `PercentageWithCapProof`'s
  prover comments swap `Y_max_proof` and `Y_claimed` when appending them, and name
  `proof_above_max` for `proof_below_max` (`new`) and `c_max_proof` for `c_equality`
  (`create_proof_percentage_below_max`). (A2.6, A2.7)
