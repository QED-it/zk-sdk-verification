-- Each `TranscriptProtocol` method equals its `Spec/Transcript.lean` counterpart, so spec
-- theorems hold on the Rust by rewriting; the methods the sigma targets call are stated against
-- their binding, `Bridge/TranscriptProtocol.lean`. Every method is extracted; its opaque merlin and
-- dalek calls are bound in `Model/{Common,Transcript/}FunsExternal.lean`, and diffed against
-- the Rust by the difftest in `tests/difftest/transcript/` (all but the challenge scalar).
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Transcript.Funs
import ZkSdk.Bridge.TranscriptProtocol

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Bridge ZkSdk.Transcript
open merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

/-! ### Core methods: each is its spec counterpart. -/

/-- The extracted `TRANSCRIPT_DOMAIN` is the domain `new_zk_elgamal_transcript` absorbs. -/
theorem ZkSdk.Transcript.TRANSCRIPT_DOMAIN_eq_transcriptDomain :
    bytesOf TRANSCRIPT_DOMAIN.val = transcriptDomain := by
  unfold TRANSCRIPT_DOMAIN
  decide

/-- Refinement: `new_zk_elgamal_transcript` is `newZkElgamal`. -/
theorem ZkSdk.Transcript.new_zk_elgamal_transcript_eq_newZkElgamal (label : Slice Std.U8) :
    new_zk_elgamal_transcript label = ok (newZkElgamal (bytesOf label.val)) := by
  simp [new_zk_elgamal_transcript, merlin.transcript.Transcript.new, transcript.DOM_SEP,
    merlin.transcript.Transcript.append_message, newZkElgamal, domSep,
    TRANSCRIPT_DOMAIN_eq_transcriptDomain]
  rfl

/-- Refinement: `append_scalar` is `appendScalar`. -/
theorem ZkSdk.Transcript.append_scalar_eq_appendScalar :
    append_scalar = TranscriptProtocol.append_scalar := by
  funext t label s
  simp [append_scalar, curve25519_dalek.scalar.Scalar.as_bytes,
    curve25519_dalek.scalar.Scalar.to_bytes, liftFun1, scalarArray, arrayOf, Array.to_slice, lift,
    merlin.transcript.Transcript.append_message, appendScalar]

/-- Refinement: `append_point` is `appendPoint`. -/
theorem ZkSdk.Transcript.append_point_eq_appendPoint :
    append_point = TranscriptProtocol.append_point := by
  funext t label p
  simp [append_point, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1,
    cpArray, arrayOf, Array.to_slice, lift, merlin.transcript.Transcript.append_message,
    appendPoint, Curve.cpBytes]

/-- Refinement: `validate_and_append_point` is `validateAndAppendPoint`; `none` is
    `Err(ValidationError)` with `t` unchanged, `some t'` is `Ok(())` with `t'`. -/
theorem ZkSdk.Transcript.validate_and_append_point_eq_validateAndAppendPoint :
    validate_and_append_point =
      TranscriptProtocol.validate_and_append_point errors.TranscriptError.ValidationError := by
  funext t label p
  simp only [validate_and_append_point, TranscriptProtocol.validate_and_append_point,
    validateAndAppendPoint, Curve.isIdentity,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq, liftFun2,
    curve25519_dalek.traits.IsIdentity.Blanket.is_identity]
  by_cases h : p = Curve.compressedZero <;>
    simp [h, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1, cpArray, arrayOf,
      Array.to_slice, lift, merlin.transcript.Transcript.append_message, appendPoint,
      Curve.cpBytes]

/-- Refinement: `challenge_scalar` is `challengeScalar`. -/
theorem ZkSdk.Transcript.challenge_scalar_eq_challengeScalar :
    challenge_scalar = TranscriptProtocol.challenge_scalar := by
  funext t label
  simp [challenge_scalar, merlin.transcript.Transcript.challenge_bytes, lift,
    Array.to_slice_mut, Array.from_slice, curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide,
    challengeScalar, Curve.wideLen, List.take_of_length_le, bytesOf_map_u8]

/-! ### Extracted domain separators: each is its `*Sep`. -/

attribute [local simp] merlin.transcript.Transcript.append_message
  merlin.transcript.Transcript.append_u64 transcript.DOM_SEP transcript.N transcript.HANDLES
  transcript.RANGE_PROOF transcript.INNER_PRODUCT transcript.CIPHERTEXT_CIPHERTEXT_EQUALITY_PROOF
  transcript.CIPHERTEXT_COMMITMENT_EQUALITY_PROOF transcript.ZERO_CIPHERTEXT_PROOF
  transcript.VALIDITY_PROOF transcript.BATCHED_VALIDITY_PROOF transcript.PERCENTAGE_WITH_CAP_PROOF
  transcript.PUBKEY_PROOF appendDomSep absorbU64 domSep nLabel handlesLabel
  rangeProof innerProduct ciphertextCiphertextEquality ciphertextCommitmentEquality
  zeroCiphertext validity batchedValidity percentageWithCap pubkey bytesOf

/-- Refinement: `range_proof_domain_separator` is `rangeProofSep`. -/
theorem ZkSdk.Transcript.range_proof_domain_separator_eq_rangeProofSep (t : State) (n : Std.U64) :
    range_proof_domain_separator t n =
      ok (rangeProofSep t n.val) := by
  simp [range_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `inner_product_proof_domain_separator` is `innerProductSep`. -/
theorem ZkSdk.Transcript.inner_product_proof_domain_separator_eq_innerProductSep (t : State)
    (n : Std.U64) :
    inner_product_proof_domain_separator t n =
      ok (innerProductSep t n.val) := by
  simp [inner_product_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `ciphertext_ciphertext_equality_proof_domain_separator` is
    `ciphertextCiphertextEqualitySep`. -/
theorem ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq_ciphertextCiphertextEqualitySep :
    ciphertext_ciphertext_equality_proof_domain_separator =
      TranscriptProtocol.ciphertext_ciphertext_equality_proof_domain_separator := by
  funext t
  simp [ciphertext_ciphertext_equality_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `ciphertext_commitment_equality_proof_domain_separator` is
    `ciphertextCommitmentEqualitySep`. -/
theorem ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq_ciphertextCommitmentEqualitySep :
    ciphertext_commitment_equality_proof_domain_separator =
      TranscriptProtocol.ciphertext_commitment_equality_proof_domain_separator := by
  funext t
  simp [ciphertext_commitment_equality_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `zero_ciphertext_proof_domain_separator` is `zeroCiphertextSep`. -/
theorem ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep :
    zero_ciphertext_proof_domain_separator =
      TranscriptProtocol.zero_ciphertext_proof_domain_separator := by
  funext t
  simp [zero_ciphertext_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `grouped_ciphertext_validity_proof_domain_separator` is `validitySep`. -/
theorem ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq_validitySep :
    grouped_ciphertext_validity_proof_domain_separator =
      TranscriptProtocol.grouped_ciphertext_validity_proof_domain_separator := by
  funext t handles
  simp [grouped_ciphertext_validity_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `batched_grouped_ciphertext_validity_proof_domain_separator` is
    `batchedValiditySep`. -/
theorem ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq_batchedValiditySep :
    batched_grouped_ciphertext_validity_proof_domain_separator =
      TranscriptProtocol.batched_grouped_ciphertext_validity_proof_domain_separator := by
  funext t handles
  simp [batched_grouped_ciphertext_validity_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `percentage_with_cap_proof_domain_separator` is `percentageWithCapSep`. -/
theorem ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq_percentageWithCapSep :
    percentage_with_cap_proof_domain_separator =
      TranscriptProtocol.percentage_with_cap_proof_domain_separator := by
  funext t
  simp [percentage_with_cap_proof_domain_separator, Array.to_slice]; rfl

/-- Refinement: `pubkey_proof_domain_separator` is `pubkeySep`. -/
theorem ZkSdk.Transcript.pubkey_proof_domain_separator_eq_pubkeySep :
    pubkey_proof_domain_separator = TranscriptProtocol.pubkey_proof_domain_separator := by
  funext t
  simp [pubkey_proof_domain_separator, Array.to_slice]; rfl

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.

/--
info: 'ZkSdk.Transcript.TRANSCRIPT_DOMAIN_eq_transcriptDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.TRANSCRIPT_DOMAIN_eq_transcriptDomain

/--
info: 'ZkSdk.Transcript.new_zk_elgamal_transcript_eq_newZkElgamal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.new_zk_elgamal_transcript_eq_newZkElgamal

/--
info: 'ZkSdk.Transcript.append_scalar_eq_appendScalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.append_scalar_eq_appendScalar

/--
info: 'ZkSdk.Transcript.append_point_eq_appendPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.append_point_eq_appendPoint

/--
info: 'ZkSdk.Transcript.validate_and_append_point_eq_validateAndAppendPoint'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.validate_and_append_point_eq_validateAndAppendPoint

/--
info: 'ZkSdk.Transcript.challenge_scalar_eq_challengeScalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.challenge_scalar_eq_challengeScalar

/--
info: 'ZkSdk.Transcript.range_proof_domain_separator_eq_rangeProofSep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.range_proof_domain_separator_eq_rangeProofSep

/--
info: 'ZkSdk.Transcript.inner_product_proof_domain_separator_eq_innerProductSep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.inner_product_proof_domain_separator_eq_innerProductSep

/--
info: 'ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq_ciphertextCiphertextEqualitySep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq_ciphertextCiphertextEqualitySep

/--
info: 'ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq_ciphertextCommitmentEqualitySep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq_ciphertextCommitmentEqualitySep

/--
info: 'ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep

/--
info: 'ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq_validitySep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq_validitySep

/--
info: 'ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq_batchedValiditySep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq_batchedValiditySep

/--
info: 'ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq_percentageWithCapSep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq_percentageWithCapSep

/--
info: 'ZkSdk.Transcript.pubkey_proof_domain_separator_eq_pubkeySep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.pubkey_proof_domain_separator_eq_pubkeySep
