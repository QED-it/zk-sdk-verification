-- A1.6-A1.8 on the extracted code: each `TranscriptProtocol` method computes its
-- `Spec/Transcript.lean` counterpart over the merlin interface.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Transcript.Funs
import ZkSdk.Spec.Transcript

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Bridge ZkSdk.Transcript
open merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol
open solana_zk_sdk.merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

namespace ZkSdk.Transcript

/-- `new_zk_elgamal_transcript` is `newZkElgamal`. -/
theorem new_zk_elgamal_transcript_eq (label : Slice Std.U8) :
    new_zk_elgamal_transcript label = ok (newZkElgamal (bytesOf label.val)) := by
  simp [new_zk_elgamal_transcript, merlin.transcript.Transcript.new,
    merlin.transcript.Transcript.append_message, newZkElgamal, transcriptDomain, domSep]

/-- `append_scalar` is `appendScalar`. -/
theorem append_scalar_eq (t : State) (label : Slice Std.U8) (s : Curve.Scalar) :
    append_scalar t label s = ok (appendScalar t (bytesOf label.val) s) := by
  simp [append_scalar, curve25519_dalek.scalar.Scalar.as_bytes,
    curve25519_dalek.scalar.Scalar.to_bytes, liftFun1, scalarArray, arrayOf, Array.to_slice,
    merlin.transcript.Transcript.append_message, appendScalar]

/-- `append_point` is `appendPoint`. -/
theorem append_point_eq (t : State) (label : Slice Std.U8) (p : Curve.CompressedPoint) :
    append_point t label p = ok (appendPoint t (bytesOf label.val) p) := by
  simp [append_point, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1,
    cpArray, arrayOf, Array.to_slice, merlin.transcript.Transcript.append_message, appendPoint,
    Curve.cpBytes]

/-- A1.7 on the extracted code: the identity is rejected with `ValidationError` and the
    transcript unchanged; any other point is absorbed as `appendPoint`. -/
theorem validate_and_append_point_eq (t : State) (label : Slice Std.U8)
    (p : Curve.CompressedPoint) :
    validate_and_append_point t label p =
      ok (match validateAndAppendPoint t (bytesOf label.val) p with
        | none => (.Err .ValidationError, t)
        | some t' => (.Ok (), t')) := by
  simp only [validate_and_append_point, validateAndAppendPoint,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq, liftFun2,
    Curve.isIdentity, bind_tc_ok]
  by_cases h : p = Curve.compressedZero <;>
    simp [h, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1, cpArray, arrayOf,
      Array.to_slice, merlin.transcript.Transcript.append_message, appendPoint, Curve.cpBytes]

/-- A1.6 and A1.8, structural half: `challenge_scalar` squeezes `wideLen` (64) bytes from the
    absorbed history and reduces them wide; the challenge is `challengeOf` of that history. -/
theorem challenge_scalar_eq (t : State) (label : Slice Std.U8) :
    challenge_scalar t label =
      ok ((challengeScalar t (bytesOf label.val)).2,
        (challengeScalar t (bytesOf label.val)).1) := by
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

/-! ### Domain separators (post-patched: `patches/post/ZkSdk/Transcript/`): each is its
    `*Sep`. -/

attribute [local simp] merlin.transcript.Transcript.append_message
  merlin.transcript.Transcript.append_u64 appendDomSep absorbU64 domSep nLabel handlesLabel
  rangeProof innerProduct ciphertextCiphertextEquality ciphertextCommitmentEquality
  zeroCiphertext validity batchedValidity percentageWithCap pubkey bytesOf

theorem range_proof_domain_separator_eq (t : State) (n : Std.U64) :
    range_proof_domain_separator t n =
      ok (rangeProofSep t n.val) := by
  simp [range_proof_domain_separator, Array.to_slice]; rfl

theorem inner_product_proof_domain_separator_eq (t : State) (n : Std.U64) :
    inner_product_proof_domain_separator t n =
      ok (innerProductSep t n.val) := by
  simp [inner_product_proof_domain_separator, Array.to_slice]; rfl

theorem ciphertext_ciphertext_equality_proof_domain_separator_eq (t : State) :
    ciphertext_ciphertext_equality_proof_domain_separator t =
      ok (ciphertextCiphertextEqualitySep t) := by
  simp [ciphertext_ciphertext_equality_proof_domain_separator, Array.to_slice]; rfl

theorem ciphertext_commitment_equality_proof_domain_separator_eq (t : State) :
    ciphertext_commitment_equality_proof_domain_separator t =
      ok (ciphertextCommitmentEqualitySep t) := by
  simp [ciphertext_commitment_equality_proof_domain_separator, Array.to_slice]; rfl

theorem zero_ciphertext_proof_domain_separator_eq (t : State) :
    zero_ciphertext_proof_domain_separator t =
      ok (zeroCiphertextSep t) := by
  simp [zero_ciphertext_proof_domain_separator, Array.to_slice]; rfl

theorem grouped_ciphertext_validity_proof_domain_separator_eq (t : State) (handles : Std.U64) :
    grouped_ciphertext_validity_proof_domain_separator t handles =
      ok (validitySep t handles.val) := by
  simp [grouped_ciphertext_validity_proof_domain_separator, Array.to_slice]; rfl

theorem batched_grouped_ciphertext_validity_proof_domain_separator_eq (t : State)
    (handles : Std.U64) :
    batched_grouped_ciphertext_validity_proof_domain_separator t handles =
      ok (batchedValiditySep t handles.val) := by
  simp [batched_grouped_ciphertext_validity_proof_domain_separator, Array.to_slice]; rfl

theorem percentage_with_cap_proof_domain_separator_eq (t : State) :
    percentage_with_cap_proof_domain_separator t =
      ok (percentageWithCapSep t) := by
  simp [percentage_with_cap_proof_domain_separator, Array.to_slice]; rfl

theorem pubkey_proof_domain_separator_eq (t : State) :
    pubkey_proof_domain_separator t =
      ok (pubkeySep t) := by
  simp [pubkey_proof_domain_separator, Array.to_slice]; rfl

end ZkSdk.Transcript

-- Axiom pins: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Transcript.new_zk_elgamal_transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.new_zk_elgamal_transcript_eq

/--
info: 'ZkSdk.Transcript.append_scalar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.append_scalar_eq

/--
info: 'ZkSdk.Transcript.append_point_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.append_point_eq

/--
info: 'ZkSdk.Transcript.validate_and_append_point_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.validate_and_append_point_eq

/--
info: 'ZkSdk.Transcript.challenge_scalar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 challengeOf]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.challenge_scalar_eq

/--
info: 'ZkSdk.Transcript.range_proof_domain_separator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.range_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.inner_product_proof_domain_separator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.inner_product_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.ciphertext_ciphertext_equality_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.ciphertext_commitment_equality_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.zero_ciphertext_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.grouped_ciphertext_validity_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.batched_grouped_ciphertext_validity_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.percentage_with_cap_proof_domain_separator_eq

/--
info: 'ZkSdk.Transcript.pubkey_proof_domain_separator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.pubkey_proof_domain_separator_eq
