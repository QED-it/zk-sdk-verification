/-
`Spec/Sigma.lean` - shared by the sigma verifiers (A2.1-A2.8): the error type and the
context-absorption helpers behind `hash_context_into_transcript`. The domain separators
live in `Spec/Transcript.lean`, with DS1 (`sepNames_pairwise_distinct`). Kept minimal
until more verifiers are stated; `Spec/Sigma/ZeroCiphertext.lean` (A2.3) is the template.
-/
import ZkSdk.Spec.Transcript
import ZkSdk.Spec.ElGamal

noncomputable section
open Classical

namespace ZkSdk.Sigma

open ZkSdk.Curve ZkSdk.Transcript

/-- `SigmaProofVerificationError`; `transcript` is `validate_and_append_point`'s
    `TranscriptError::ValidationError`. -/
inductive Error
  | algebraicRelation | deserialization | multiscalarMul | transcript | identityPoint
  deriving DecidableEq

/-- `append_message(label, p.to_bytes())` for a point-valued context item. -/
def absorbPoint (t : State) (label : String) (p : Point) : State :=
  absorb t (ofString label) (pointBytes p)

/-- `append_message(label, ct.to_bytes())`. -/
def absorbCiphertext (t : State) (label : String) (ct : ElGamal.Ciphertext) : State :=
  absorb t (ofString label) ct.toBytes

/-! ### Transcript wrappers, on `String` labels and decoded points

The sdk labels are `b"..."` literals, and its proof structs hold compressed points while the
statements are at the decoded level (A1.4's convention). Every verifier needs both shifts. -/

/-- `append_point`. -/
def appendPoint' (t : State) (label : String) (p : Point) : State :=
  appendPoint t (ofString label) (compress p)

/-- `validate_and_append_point`. -/
def validateAndAppendPoint' (t : State) (label : String) (p : Point) : Option State :=
  validateAndAppendPoint t (ofString label) (compress p)

/-- `append_scalar`. -/
def appendScalar' (t : State) (label : String) (s : Scalar) : State :=
  appendScalar t (ofString label) s

/-- `challenge_scalar`. -/
def challengeScalar' (t : State) (label : String) : State × Scalar :=
  challengeScalar t (ofString label)

/-! ### Wire level - computable, for the differential harness

The wrappers above go through axioms (`cpBytes`, `scalarBytes`, `challengeOf`) and cannot
run. Given the encodings, a `State` is pure data; each verifier's `wireState` is its absorbed
sequence over those, tied to the `Point`-level definition by `rfl`. -/

def absorbBytes (t : State) (label : String) (b : Bytes) : State := absorb t (ofString label) b

/-- The state half of `challenge_scalar`. -/
def recordChallenge (t : State) (label : String) : State := t ++ [.challenge (ofString label)]

/-- A1.7 at the decoded level, and the workhorse of every `verify_accepts_iff`: the wire
    guard rejects exactly the identity point, absorbing nothing when it fires. -/
theorem validateAndAppendPoint'_eq (t : State) (label : String) (p : Point) :
    validateAndAppendPoint' t label p =
      if p = 0 then none else some (appendPoint' t label p) := by
  unfold validateAndAppendPoint' appendPoint' validateAndAppendPoint
  by_cases h : p = 0
  · simp [h, isIdentity, compress_zero]
  · simp [h, (not_congr (isIdentity_compress p)).mpr h]

end ZkSdk.Sigma
