-- A2.1 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.CiphertextCommitmentEquality
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.CiphertextCommitmentEquality

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 3 3 := (Transcript.ciphertextCommitmentEquality, none,
  ![b!"Y_0", b!"Y_1", b!"Y_2"], ![b!"z_s", b!"z_x", b!"z_r"])

example : labels = protocol.labels := rfl

/-- The indices of the points of `X` that `inputGuard` checks: all. -/
def inputGuardIdx : List (Fin 4) := [0, 1, 2, 3]

/-- The indices of the points of `Y` that `commitmentGuard` checks: all. -/
def commitmentGuardIdx : List (Fin 3) := [0, 1, 2]

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 4 → α) (Y : Fin 3 → α) (G H : α) (c w : Scalar)
    (z : ScalarVec 3) : List (Scalar × α) :=
  [(z 0, X 0), (-c, H), (-1, Y 0),
    (w * z 1, G), (w * z 0, X 2), (-w * c, X 1), (-w, Y 1),
    (w * w * z 1, G), (w * w * z 2, H), (-w * w * c, X 3), (-w * w, Y 2)]

/-- The spec's `verify` is the guards on the encodings, then the sum of `msmTerms` at the
    challenges `c` and `w` (their transcript: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 4) (π : Proof 3 3) :
    verify t X π ↔
      noIdentity ((inputGuardIdx.map X).map pointBytes) ∧
      noIdentity ((commitmentGuardIdx.map π.Y).map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      evalMsm (msmTerms X π.Y G H c w π.z) = 0 := by
  have hmsm (c w : Scalar) : evalMsm (msmTerms X π.Y G H c w π.z) =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [evalMsm, msm, msmTerms, batch, protocol, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, inputGuardIdx, commitmentGuardIdx, Protocol.verify,
    hmsm]

-- The vectors' chunks: `P, C, D, C'`, then `Y_0, Y_1, Y_2`, then `z_s, z_x, z_r`.
#eval sigmaTest "a2_1" context labels b!"ciphertext-commitment-equality-instruction"
  inputGuardIdx commitmentGuardIdx (msmTerms · · "G" "H")
