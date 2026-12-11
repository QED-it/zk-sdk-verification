-- A2.4 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.GroupedValidity2
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.GroupedValidity2

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 2 3 :=
  (Transcript.validity, some 2, ![b!"Y_0", b!"Y_1", b!"Y_2"], ![b!"z_r", b!"z_x"])

example : labels = protocol.labels := rfl

/-- The indices of the points of `X` that `inputGuard` checks: `P₁`, `C`. -/
def inputGuardIdx : List (Fin 5) := [0, 2]

/-- The indices of the points of `Y` that `commitmentGuard` checks: `Y_0`, `Y_1`. -/
def commitmentGuardIdx : List (Fin 3) := [0, 1]

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 5 → α) (Y : Fin 3 → α) (G H : α) (c w : Scalar)
    (z : ScalarVec 2) : List (Scalar × α) :=
  [(z 0, H), (z 1, G), (-c, X 2), (-1, Y 0),
    (w * z 0, X 0), (-w * c, X 3), (-w, Y 1),
    (w * w * z 0, X 1), (-w * w * c, X 4), (-w * w, Y 2)]

/-- The spec's `verify` is the guards on the encodings (not `P₂`, `Y_2`), then the sum of
    `msmTerms` at the challenges `c` and `w` (their transcript: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 5) (π : Proof 2 3) :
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

-- The vectors' chunks: `P₁, P₂, C, D₁, D₂`, then `Y_0, Y_1, Y_2`, then `z_r, z_x`.
#eval sigmaTest "a2_4" context labels b!"grouped-ciphertext-validity-2-handles-instruction"
  inputGuardIdx commitmentGuardIdx (msmTerms · · "G" "H")
