/-
`Model/TranscriptProtocol.lean` - the sdk's `TranscriptProtocol` methods the proofs call,
over Aeneas types, as their `Spec/Transcript.lean` counterparts. `Bridge/Transcript.lean` proves
the extracted methods are these; `Model/TranscriptFunsExternal.lean` binds the `Sigma` and
`RangeProof` targets' to them.
-/
import ZkSdk.Model.Common
import ZkSdk.Spec.Transcript

open Aeneas Aeneas.Std Result ZkSdk.Model ZkSdk.Curve ZkSdk.Transcript

noncomputable section

namespace ZkSdk.TranscriptProtocol

@[simp] def new_zk_elgamal_transcript (label : Slice Std.U8) : Result State :=
  ok (newZkElgamal (bytesOf label.val))

@[simp] def append_scalar (t : State) (label : Slice Std.U8) (s : Scalar) : Result State :=
  ok (appendScalar t (bytesOf label.val) s)

@[simp] def append_point (t : State) (label : Slice Std.U8) (p : CompressedPoint) :
    Result State :=
  ok (appendPoint t (bytesOf label.val) p)

/-- `err` is the target's `TranscriptError::ValidationError`. -/
@[simp] def validate_and_append_point {E : Type} (err : E) (t : State) (label : Slice Std.U8)
    (p : CompressedPoint) : Result (core.result.Result Unit E × State) :=
  ok (match validateAndAppendPoint t (bytesOf label.val) p with
    | none => (.Err err, t)
    | some t' => (.Ok (), t'))

/-- An explicit pair, so a caller's `let (c, t) := ...` reduces under `simp [-Prod.mk.eta]`. -/
@[simp] def challenge_scalar (t : State) (label : Slice Std.U8) : Result (Scalar × State) :=
  ok ((challengeScalar t (bytesOf label.val)).1, (challengeScalar t (bytesOf label.val)).2)

@[simp] def ciphertext_ciphertext_equality_proof_domain_separator (t : State) : Result State :=
  ok (ciphertextCiphertextEqualitySep t)

@[simp] def ciphertext_commitment_equality_proof_domain_separator (t : State) : Result State :=
  ok (ciphertextCommitmentEqualitySep t)

@[simp] def zero_ciphertext_proof_domain_separator (t : State) : Result State :=
  ok (zeroCiphertextSep t)

@[simp] def grouped_ciphertext_validity_proof_domain_separator (t : State) (handles : Std.U64) :
    Result State :=
  ok (validitySep t handles.val)

@[simp] def batched_grouped_ciphertext_validity_proof_domain_separator (t : State)
    (handles : Std.U64) : Result State :=
  ok (batchedValiditySep t handles.val)

@[simp] def percentage_with_cap_proof_domain_separator (t : State) : Result State :=
  ok (percentageWithCapSep t)

@[simp] def pubkey_proof_domain_separator (t : State) : Result State :=
  ok (pubkeySep t)

@[simp] def range_proof_domain_separator (t : State) (n : Std.U64) : Result State :=
  ok (rangeProofSep t n.val)

@[simp] def inner_product_proof_domain_separator (t : State) (n : Std.U64) : Result State :=
  ok (innerProductSep t n.val)

end ZkSdk.TranscriptProtocol
