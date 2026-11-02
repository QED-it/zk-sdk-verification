-- A1.6-A1.8 on the extracted code: each `TranscriptProtocol` method computes its
-- `Spec/Transcript.lean` counterpart over the merlin interface.
-- Only refinements are proven here: each Rust function equals its spec counterpart. A1.7 is
-- stated once, on the spec, and holds on the Rust by rewriting with these equalities;
-- A1.6 and A1.8 have no theorem yet.
-- The five core methods are not extracted: Aeneas cannot translate their `&'static [u8]`
-- labels, so `Model/*FunsExternal.lean` supplies hand-written Lean models, to be differentially
-- tested against the Rust. The domain-separator methods are extracted after the source pre-patch.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Transcript.Funs
import ZkSdk.Spec.Transcript

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Bridge ZkSdk.Transcript
open merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol
open solana_zk_sdk.merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

/-! ### `TranscriptProtocol` methods (A1.6-A1.8)

The five methods with a `&'static [u8]` label, as hand-written models. -/

/-- The extracted `TRANSCRIPT_DOMAIN` is `transcriptDomain`, the domain the
    `new_zk_elgamal_transcript` model absorbs. -/
theorem ZkSdk.Transcript.TRANSCRIPT_DOMAIN_eq_transcriptDomain :
    bytesOf TRANSCRIPT_DOMAIN.val = transcriptDomain := by
  unfold TRANSCRIPT_DOMAIN
  decide

/-- A1.6, refinement: `new_zk_elgamal_transcript` is `newZkElgamal`. -/
theorem ZkSdk.Transcript.new_zk_elgamal_transcript_eq_newZkElgamal (label : Slice Std.U8) :
    new_zk_elgamal_transcript label = ok (newZkElgamal (bytesOf label.val)) := by
  simp [new_zk_elgamal_transcript, merlin.transcript.Transcript.new,
    merlin.transcript.Transcript.append_message, newZkElgamal, transcriptDomain, domSep]

/-- A1.6, refinement: `append_scalar` is `appendScalar`. -/
theorem ZkSdk.Transcript.append_scalar_eq_appendScalar (t : State) (label : Slice Std.U8)
    (s : Curve.Scalar) :
    append_scalar t label s = ok (appendScalar t (bytesOf label.val) s) := by
  simp [append_scalar, curve25519_dalek.scalar.Scalar.as_bytes,
    curve25519_dalek.scalar.Scalar.to_bytes, liftFun1, scalarArray, arrayOf, Array.to_slice,
    merlin.transcript.Transcript.append_message, appendScalar]

/-- A1.6, refinement: `append_point` is `appendPoint`. -/
theorem ZkSdk.Transcript.append_point_eq_appendPoint (t : State) (label : Slice Std.U8)
    (p : Curve.CompressedPoint) :
    append_point t label p = ok (appendPoint t (bytesOf label.val) p) := by
  simp [append_point, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1,
    cpArray, arrayOf, Array.to_slice, merlin.transcript.Transcript.append_message, appendPoint,
    Curve.cpBytes]

/-- A1.7, refinement: `validate_and_append_point` is `validateAndAppendPoint`, with `none` as
    `Err(ValidationError)` and the unchanged transcript, and `some t'` as `Ok(())` and `t'`. -/
theorem ZkSdk.Transcript.validate_and_append_point_eq_validateAndAppendPoint (t : State)
    (label : Slice Std.U8) (p : Curve.CompressedPoint) :
    validate_and_append_point t label p =
      ok (match validateAndAppendPoint t (bytesOf label.val) p with
        | none => (.Err .ValidationError, t)
        | some t' => (.Ok (), t')) := by
  simp only [validate_and_append_point, validateAndAppendPoint, Curve.isIdentity]
  by_cases h : p = Curve.compressedZero <;>
    simp [h, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1, cpArray, arrayOf,
      Array.to_slice, merlin.transcript.Transcript.append_message, appendPoint, Curve.cpBytes]

/-- A1.8, refinement: `challenge_scalar` is `challengeScalar`. -/
theorem ZkSdk.Transcript.challenge_scalar_eq_challengeScalar (t : State) (label : Slice Std.U8) :
    challenge_scalar t label =
      ok (challengeScalar t (bytesOf label.val)) := by
  -- `challengeOf`'s result type depends on the length, so generalize it before rewriting.
  have key : ∀ n, n = 64 → Curve.ofBytesWide (bytesOf (List.take 64
      (List.map u8 (challengeOf t (bytesOf label.val) n).1))) =
      Curve.ofBytesWide (challengeOf t (bytesOf label.val) 64).1 := by
    rintro n rfl
    rw [List.take_of_length_le (by simp [(challengeOf t (bytesOf label.val) 64).2]),
      bytesOf_map_u8]
  simp [challenge_scalar, merlin.transcript.Transcript.challenge_bytes, squeeze, lift,
    Array.to_slice_mut, Array.from_slice, curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide,
    challengeScalar, Curve.wideLen]
  exact key _ (by simp [Array.to_slice])

/-! ### Extracted domain separators: each is its `*Sep`. -/

attribute [local simp] merlin.transcript.Transcript.append_message
  merlin.transcript.Transcript.append_u64 transcript.append_dom_sep transcript.append_u64_n
  transcript.append_u64_handles appendDomSep absorbU64 domSep nLabel handlesLabel
  rangeProof innerProduct ciphertextCiphertextEquality ciphertextCommitmentEquality
  zeroCiphertext validity batchedValidity percentageWithCap pubkey bytesOf

/-- Refinement: `range_proof_domain_separator` is `rangeProofSep`. -/
theorem ZkSdk.Transcript.range_proof_domain_separator_eq_rangeProofSep (t : State) (n : Std.U64) :
    range_proof_domain_separator t n =
      ok (rangeProofSep t n.val) := by
  simp [range_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `inner_product_proof_domain_separator` is `innerProductSep`. -/
theorem ZkSdk.Transcript.inner_product_proof_domain_separator_eq_innerProductSep (t : State)
    (n : Std.U64) :
    inner_product_proof_domain_separator t n =
      ok (innerProductSep t n.val) := by
  simp [inner_product_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `ciphertext_ciphertext_equality_proof_domain_separator` is
    `ciphertextCiphertextEqualitySep`. -/
theorem ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq_ciphertextCiphertextEqualitySep
    (t : State) :
    ciphertext_ciphertext_equality_proof_domain_separator t =
      ok (ciphertextCiphertextEqualitySep t) := by
  simp [ciphertext_ciphertext_equality_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `ciphertext_commitment_equality_proof_domain_separator` is
    `ciphertextCommitmentEqualitySep`. -/
theorem ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq_ciphertextCommitmentEqualitySep
    (t : State) :
    ciphertext_commitment_equality_proof_domain_separator t =
      ok (ciphertextCommitmentEqualitySep t) := by
  simp [ciphertext_commitment_equality_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `zero_ciphertext_proof_domain_separator` is `zeroCiphertextSep`. -/
theorem ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep (t : State) :
    zero_ciphertext_proof_domain_separator t =
      ok (zeroCiphertextSep t) := by
  simp [zero_ciphertext_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `grouped_ciphertext_validity_proof_domain_separator` is `validitySep`. -/
theorem ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq_validitySep
    (t : State) (handles : Std.U64) :
    grouped_ciphertext_validity_proof_domain_separator t handles =
      ok (validitySep t handles.val) := by
  simp [grouped_ciphertext_validity_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `batched_grouped_ciphertext_validity_proof_domain_separator` is
    `batchedValiditySep`. -/
theorem ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq_batchedValiditySep
    (t : State) (handles : Std.U64) :
    batched_grouped_ciphertext_validity_proof_domain_separator t handles =
      ok (batchedValiditySep t handles.val) := by
  simp [batched_grouped_ciphertext_validity_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `percentage_with_cap_proof_domain_separator` is `percentageWithCapSep`. -/
theorem ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq_percentageWithCapSep
    (t : State) :
    percentage_with_cap_proof_domain_separator t =
      ok (percentageWithCapSep t) := by
  simp [percentage_with_cap_proof_domain_separator, Array.to_slice, lift]; rfl

/-- Refinement: `pubkey_proof_domain_separator` is `pubkeySep`. -/
theorem ZkSdk.Transcript.pubkey_proof_domain_separator_eq_pubkeySep (t : State) :
    pubkey_proof_domain_separator t =
      ok (pubkeySep t) := by
  simp [pubkey_proof_domain_separator, Array.to_slice, lift]; rfl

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
 challengeOf]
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
