-- A2.6 differential test, 2 handles, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.BatchedGroupedValidity2
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.BatchedGroupedValidity2

/-- A2.4's `protocol`'s separator and labels (`transcript_batch_eq`). -/
def labels : Labels 2 3 :=
  (Transcript.validity, some 2, ![b!"Y_0", b!"Y_1", b!"Y_2"], ![b!"z_r", b!"z_x"])

example : labels = GroupedValidity2.protocol.labels := rfl

/-- The batched separator, as `challengeT` absorbs it before `t` (`transcript_batch_eq`). -/
def batchSep (t : State) : State := batchedValiditySep t 2

example (t : State) (X : PointVec 8) :
    challengeT t X = challengeScalar (batchSep (absorbContext context X t)) b!"t" := rfl

/-- The indices of the points of `X` that `inputGuard` checks: `P₁`, `C_lo`, `C_hi`. -/
def inputGuardIdx : List (Fin 8) := [0, 2, 5]

/-- The indices of the points of `Y` that A2.4's `commitmentGuard` checks: `Y_0`, `Y_1`. -/
def commitmentGuardIdx : List (Fin 3) := [0, 1]

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`: A2.4's on `batchInstance τ X`,
    each batched point `lo + τ·hi` split into its two terms. -/
def msmTerms {α : Type} (X : Fin 8 → α) (Y : Fin 3 → α) (G H : α) (τ c w : Scalar)
    (z : ScalarVec 2) : List (Scalar × α) :=
  [(z 0, H), (z 1, G), (-c, X 2), (-c * τ, X 5), (-1, Y 0),
    (w * z 0, X 0), (-w * c, X 3), (-w * c * τ, X 6), (-w, Y 1),
    (w * w * z 0, X 1), (-w * w * c, X 4), (-w * w * c * τ, X 7), (-w * w, Y 2)]

/-- The spec's `verify` is the guards on the encodings (not `P₂`, `Y_2`), then the sum of
    `msmTerms` at the challenges `τ`, `c` and `w` (their transcript: `transcript_batch_eq`). -/
theorem verify_iff (t : State) (X : PointVec 8) (π : Proof 2 3) :
    verify t X π ↔
      noIdentity ((inputGuardIdx.map X).map pointBytes) ∧
      noIdentity ((commitmentGuardIdx.map π.Y).map pointBytes) ∧
      let (τ, t) := challengeT t X
      let (c, w, _) := GroupedValidity2.protocol.challengeCAndW t π.Y π.z
      evalMsm (msmTerms X π.Y G H τ c w π.z) = 0 := by
  have hmsm (τ c w : Scalar) : evalMsm (msmTerms X π.Y G H τ c w π.z) =
      batch w (GroupedValidity2.protocol.lhs (batchInstance τ X) π.z -
        (c • GroupedValidity2.protocol.rhs (batchInstance τ X) + π.Y)) := by
    simp [evalMsm, msm, msmTerms, batch, GroupedValidity2.protocol, batchInstance,
      Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, GroupedValidity2.commitmentGuard, inputGuardIdx, commitmentGuardIdx,
    Protocol.verify, hmsm]

-- The vectors' chunks: `P₁, P₂, C_lo, D₁_lo, D₂_lo, C_hi, D₁_hi, D₂_hi`, then `Y_0, Y_1, Y_2`,
-- then `z_r, z_x`.
#eval batchedSigmaTest "a2_6_2" context labels
  b!"batched-grouped-ciphertext-validity-2-handles-instruction" inputGuardIdx commitmentGuardIdx
  (msmTerms · · "G" "H") (batch := some batchSep)
