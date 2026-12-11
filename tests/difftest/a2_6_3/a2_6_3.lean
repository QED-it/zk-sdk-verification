-- A2.6 differential test, 3 handles, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.BatchedGroupedValidity3
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.BatchedGroupedValidity3

/-- A2.5's `protocol`'s separator and labels (`transcript_batch_eq`). -/
def labels : Labels 2 4 :=
  (Transcript.validity, some 3, ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"], ![b!"z_r", b!"z_x"])

example : labels = GroupedValidity3.protocol.labels := rfl

/-- The batched separator, as `challengeT` absorbs it before `t` (`transcript_batch_eq`). -/
def batchSep (t : State) : State := batchedValiditySep t 3

example (t : State) (X : PointVec 11) :
    challengeT t X = challengeScalar (batchSep (absorbContext context X t)) b!"t" := rfl

/-- The indices of the points of `X` that `inputGuard` checks: `P₁`, `P₂`, `C_lo`, `C_hi`. -/
def inputGuardIdx : List (Fin 11) := [0, 1, 3, 7]

/-- The indices of the points of `Y` that A2.5's `commitmentGuard` checks: `Y_0`, `Y_1`, `Y_2`. -/
def commitmentGuardIdx : List (Fin 4) := [0, 1, 2]

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`: A2.5's on `batchInstance τ X`,
    each batched point `lo + τ·hi` split into its two terms. -/
def msmTerms {α : Type} (X : Fin 11 → α) (Y : Fin 4 → α) (G H : α) (τ c w : Scalar)
    (z : ScalarVec 2) : List (Scalar × α) :=
  [(z 0, H), (z 1, G), (-c, X 3), (-c * τ, X 7), (-1, Y 0),
    (w * z 0, X 0), (-w * c, X 4), (-w * c * τ, X 8), (-w, Y 1),
    (w * w * z 0, X 1), (-w * w * c, X 5), (-w * w * c * τ, X 9), (-w * w, Y 2),
    (w * w * w * z 0, X 2), (-w * w * w * c, X 6), (-w * w * w * c * τ, X 10), (-w * w * w, Y 3)]

/-- The spec's `verify` is the guards on the encodings (not `P₃`, `Y_3`), then the sum of
    `msmTerms` at the challenges `τ`, `c` and `w` (their transcript: `transcript_batch_eq`). -/
theorem verify_iff (t : State) (X : PointVec 11) (π : Proof 2 4) :
    verify t X π ↔
      noIdentity ((inputGuardIdx.map X).map pointBytes) ∧
      noIdentity ((commitmentGuardIdx.map π.Y).map pointBytes) ∧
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
  simp [verify, inputGuard, GroupedValidity3.commitmentGuard, inputGuardIdx, commitmentGuardIdx,
    Protocol.verify, hmsm]

-- The vectors' chunks: `P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi`, then
-- `Y_0, ..., Y_3`, then `z_r, z_x`.
#eval batchedSigmaTest "a2_6_3" context labels
  b!"batched-grouped-ciphertext-validity-3-handles-instruction" inputGuardIdx commitmentGuardIdx
  (msmTerms · · "G" "H") (batch := some batchSep)
