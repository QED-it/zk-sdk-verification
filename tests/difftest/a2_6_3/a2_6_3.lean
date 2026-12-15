-- A2.6 differential test, 3 handles, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.BatchedGroupedValidity3
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.BatchedGroupedValidity3

/-- `challengeT`'s step after the instance: the batched separator, then the draw of `t`. -/
def drawT (t : State) : State := appendChallenge (batchedValiditySep t 3) b!"t" wideLen

example (t : State) (X : PointVec 11) :
    (challengeT t X).2 = drawT (absorbContext context X t) := rfl

/-- The guarded points: `P₁`, `P₂`, `C_lo`, `C_hi`; `Y_0`, `Y_1`, `Y_2` (A2.5's). -/
def guardIdx : List (Fin 11) × List (Fin 4) := ([0, 1, 3, 7], [0, 1, 2])

/-- A2.5's terms on `batchInstance τ X`, each batched point `lo + τ·hi` split in two. -/
def msmTerms {α : Type} (X : Fin 11 → α) (Y : Fin 4 → α) (G H : α) (τ c w : Scalar)
    (z : ScalarVec 2) : List (Scalar × α) :=
  [(z 0, H), (z 1, G), (-c, X 3), (-c * τ, X 7), (-1, Y 0),
    (w * z 0, X 0), (-w * c, X 4), (-w * c * τ, X 8), (-w, Y 1),
    (w * w * z 0, X 1), (-w * w * c, X 5), (-w * w * c * τ, X 9), (-w * w, Y 2),
    (w * w * w * z 0, X 2), (-w * w * w * c, X 6), (-w * w * w * c * τ, X 10), (-w * w * w, Y 3)]

/-- `verify` is the guards, then `msmTerms` summing to `0` (challenges: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 11) (π : Proof 2 4) :
    verify t X π ↔
      noIdentity ((guardIdx.1.map X).map pointBytes) ∧
      noIdentity ((guardIdx.2.map π.Y).map pointBytes) ∧
      let (τ, t) := challengeT t X
      let (c, w, _) := GroupedValidity3.protocol.challengeCAndW t π.Y π.z
      evalMsm (msmTerms X π.Y G H τ c w π.z) = 0 := by
  have hmsm (τ c w : Scalar) : evalMsm (msmTerms X π.Y G H τ c w π.z) =
      batch w (GroupedValidity3.protocol.lhs (batchInstance τ X) π.z -
        (c • GroupedValidity3.protocol.rhs (batchInstance τ X) + π.Y)) := by
    simp [evalMsm, msm, msmTerms, batch, GroupedValidity3.protocol, batchInstance,
      Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, GroupedValidity3.commitmentGuard, guardIdx, Protocol.verify, hmsm]

-- Chunks: `P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi`;
-- `Y_0, ..., Y_3`; `z_r, z_x`.
#eval batchedSigmaTest "a2_6_3" context GroupedValidity3.labels
  b!"batched-grouped-ciphertext-validity-3-handles-instruction" guardIdx (msmTerms · · "G" "H")
  (batch := some drawT)
