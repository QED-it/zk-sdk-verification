/-
`Spec/Sigma/PubkeyValidity.lean` - the pubkey-validity verifier (A2.8), the smallest, and
the first reuse of the A2.3 template. The prover shows knowledge of the `s` behind
`P = s⁻¹·H` via `Y = y·H, z = c·s⁻¹ + y`; the documented check is `z·H = c·P + Y`, one MSM.
One commitment and one challenge, so no `w` batching: the accept condition *is* the
documented equation.

Two differences from `zero_ciphertext.rs`, both mirrored: the identity guard on `P` fires
*after* the context and domain separator are absorbed (unobservable here, since a rejected
transcript is discarded), and `z` is not absorbed, since nothing is squeezed after it. The
A2.3 residue otherwise applies verbatim.
-/
import ZkSdk.Spec.Sigma

noncomputable section
open Classical

namespace ZkSdk.Sigma.PubkeyValidity

open ZkSdk.Curve ZkSdk.Transcript ZkSdk.ElGamal

structure Proof where
  Y : Point
  z : Scalar

/-- The MSM `verify` tests: `z·H - c·P - Y`. -/
def check (P : Point) (pf : Proof) (c : Scalar) : Point := pf.z • H - c • P - pf.Y

/-- `hash_context_into_transcript`, then the domain separator. -/
def context (t : State) (P : Point) : State := pubkeySep (absorbPoint t b!"pubkey" P)

/-- The state `c` is squeezed from: context, `Y`. -/
def stateC (t : State) (P Y : Point) : State := appendPoint' (context t P) b!"Y" Y

def challengeC (t : State) (P Y : Point) : Scalar := (challengeScalar (stateC t P Y) b!"c").2

/-- `PubkeyValidityProof::verify`, in the Rust order; returns the advanced transcript. -/
def verify (t : State) (P : Point) (pf : Proof) : Except Error State :=
  let t := context t P
  if P = 0 then .error .identityPoint else
  match validateAndAppendPoint' t b!"Y" pf.Y with
  | none => .error .transcript
  | some t =>
    let (t, c) := challengeScalar t b!"c"
    if check P pf c = 0 then .ok t else .error .algebraicRelation

/-- `PubkeyValidityProof::new`, nonce `y` explicit. -/
def prove (t : State) (P : Point) (s y : Scalar) : Proof :=
  ⟨y • H, challengeC t P (y • H) * s⁻¹ + y⟩

/-- The absorbed sequence over the input encodings; what the harness replays. -/
def wireState (t : State) (pubkeyBytes yBytes : Bytes) : State :=
  absorb t b!"pubkey" pubkeyBytes
  |> pubkeySep
  |> (absorb · b!"Y" yBytes)
  |> (recordChallenge · b!"c")

/-- The harness tests the definition the theorems use. -/
theorem wireState_eq (t : State) (P : Point) (pf : Proof) :
    wireState t (pointBytes P) (pointBytes pf.Y) = (challengeScalar (stateC t P pf.Y) b!"c").1 :=
  rfl

/-- **A2.8 correctness**: accepted iff the identity guards pass and the documented equation
    holds at the transcript-derived challenge. Definitional in content, as in A2.3. -/
theorem verify_accepts_iff (t : State) (P : Point) (pf : Proof) :
    (∃ t', verify t P pf = .ok t') ↔ P ≠ 0 ∧ pf.Y ≠ 0 ∧ check P pf (challengeC t P pf.Y) = 0 := by
  simp only [verify, validateAndAppendPoint'_eq, challengeC, stateC, challengeScalar, squeeze]
  split_ifs <;> simp_all [ite_eq_iff]

/-- **A2.8 completeness**: an honest proof of knowledge of `s` is accepted. The one side
    condition is `y ≠ 0`, for the guard on `Y = y·H`; the guard on `P` is `IsKeypair`'s. -/
theorem completeness {P : Point} {s : Scalar} (hk : IsKeypair P s) {y : Scalar} (hy : y ≠ 0)
    (t : State) : ∃ t', verify t P (prove t P s y) = .ok t' := by
  rw [verify_accepts_iff]
  refine ⟨hk.pubkey_ne_zero, smul_ne_zero hy H_ne_zero, ?_⟩
  simp only [check, prove, hk.pubkey_eq, pubkeyOf, add_smul, mul_smul]
  abel

end ZkSdk.Sigma.PubkeyValidity
