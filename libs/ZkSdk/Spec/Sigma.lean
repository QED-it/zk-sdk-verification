/-
`Spec/Sigma.lean` - shared by the sigma verifiers (A2.1-A2.8): the error type, the context
absorption behind `hash_context_into_transcript`, and the transcript operations on decoded
points. The domain separators live in `Spec/Transcript.lean`, under DS1.
`Spec/Sigma/ZeroCiphertext.lean` (A2.3) is the template.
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

/-- `append_message(label, p.to_bytes())`. -/
def absorbPoint (t : State) (label : Label) (p : Point) : State :=
  absorb t label (pointBytes p)

/-- `append_message(label, ct.to_bytes())`. -/
def absorbCiphertext (t : State) (label : Label) (ct : ElGamal.Ciphertext) : State :=
  absorb t label ct.toBytes

/-! ### Decoded points

The proof structs hold compressed points and the statements are at the decoded level, so
the point operations take `compress` here. -/

/-- `append_point`. -/
def appendPoint' (t : State) (label : Label) (p : Point) : State :=
  appendPoint t label (compress p)

/-- `validate_and_append_point`. -/
def validateAndAppendPoint' (t : State) (label : Label) (p : Point) : Option State :=
  validateAndAppendPoint t label (compress p)

/-- A1.7 at the decoded level: the guard rejects exactly the identity, absorbing nothing. -/
theorem validateAndAppendPoint'_eq (t : State) (label : Label) (p : Point) :
    validateAndAppendPoint' t label p = if p = 0 then none else some (appendPoint' t label p) := by
  simp [validateAndAppendPoint', appendPoint', validateAndAppendPoint, isIdentity_compress]

/-- The state half of `challenge_scalar`, computable. Each verifier's `wireState` is its
    absorbed sequence over the input encodings, for the differential harness, tied to the
    `Point`-level definition by `rfl`. -/
def recordChallenge (t : State) (label : Label) : State := t ++ [.challenge label]

end ZkSdk.Sigma
