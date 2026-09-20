/-
`Spec/Sigma/PubkeyValidity.lean` - pubkey validity (A2.8), the smallest sigma verifier and
the first reuse of the A2.3 template. The prover shows knowledge of the `s` behind
`P = s⁻¹·H` via `Y = y·H, z = c·s⁻¹ + y`; the documented check is `z·H = c·P + Y`, tested as
one MSM. One commitment point and one challenge, so there is no `w` batching: unlike A2.3
the accept condition *is* the documented equation, with no gap to record.

Two differences from `zero_ciphertext.rs`, both mirrored below:

  * the identity guard on `P` fires *after* the context and domain separator are absorbed,
    where A2.3 guards first (harmless either way - a rejected transcript is discarded);
  * `z` is never absorbed, since nothing is squeezed after it.

Otherwise the A2.3 residue applies verbatim (see that header): no link to the Rust until the
differential harness exists, `Error.deserialization` and `Error.multiscalarMul` unreachable
at the decoded level, and no prover/verifier transcript-sync statement.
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

/-- Transcript state `c` is squeezed from: context, domain separator, `Y`. -/
def stateC (t : State) (P Y : Point) : State :=
  appendPoint' (pubkeySep (absorbPoint t b!"pubkey" P)) b!"Y" Y

def challengeC (t : State) (P Y : Point) : Scalar := (challengeScalar' (stateC t P Y) b!"c").2

/-- `PubkeyValidityProof::verify`, in the Rust order; returns the advanced transcript. -/
def verify (t : State) (P : Point) (pf : Proof) : Except Error State :=
  let t := pubkeySep (absorbPoint t b!"pubkey" P)
  if P = 0 then .error .identityPoint else
  match validateAndAppendPoint' t b!"Y" pf.Y with
  | none => .error .transcript
  | some t =>
    let (t, c) := challengeScalar' t b!"c"
    if check P pf c = 0 then .ok t else .error .algebraicRelation

/-- `PubkeyValidityProof::new`, nonce `y` explicit. -/
def prove (t : State) (P : Point) (s y : Scalar) : Proof :=
  ⟨y • H, challengeC t P (y • H) * s⁻¹ + y⟩

/-- The absorbed sequence over the input encodings; what the harness runs. -/
def wireState (t : State) (pubkeyBytes yBytes : Bytes) : State :=
  absorbBytes t b!"pubkey" pubkeyBytes
  |> pubkeySep
  |> (absorbBytes · b!"Y" yBytes)
  |> (recordChallenge · b!"c")

/-- The harness tests the definition the theorems use. -/
theorem wireState_eq (t : State) (P : Point) (pf : Proof) :
    wireState t (pointBytes P) (pointBytes pf.Y) = (challengeScalar' (stateC t P pf.Y) b!"c").1 :=
  rfl

/-- **A2.8 correctness**: accepted iff the identity guards pass and the documented equation
    holds at the transcript-derived challenge. Definitional in content, as in A2.3. -/
theorem verify_accepts_iff (t : State) (P : Point) (pf : Proof) :
    (∃ t', verify t P pf = .ok t') ↔
      P ≠ 0 ∧ pf.Y ≠ 0 ∧ check P pf (challengeC t P pf.Y) = 0 := by
  simp only [verify, validateAndAppendPoint'_eq, challengeC, stateC, challengeScalar',
    challengeScalar, squeeze]
  split_ifs <;> first | tauto | simp_all [ite_eq_iff]

/-- **A2.8 completeness**: an honest proof of knowledge of `s` is accepted. Only one side
    condition, `y ≠ 0`, since the sole commitment point is `Y = y·H`; the pubkey guard comes
    free from `IsKeypair`, and there is no ciphertext to constrain. -/
theorem completeness {P : Point} {s : Scalar} (hk : IsKeypair P s) {y : Scalar} (hy : y ≠ 0)
    (t : State) : ∃ t', verify t P (prove t P s y) = .ok t' := by
  rw [verify_accepts_iff]
  refine ⟨hk.pubkey_ne_zero, smul_ne_zero hy H_ne_zero, ?_⟩
  simp only [check, prove, hk.pubkey_eq, pubkeyOf, add_smul, mul_smul]
  abel

end ZkSdk.Sigma.PubkeyValidity
