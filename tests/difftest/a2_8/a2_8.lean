-- A2.8 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.PubkeyValidity
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.PubkeyValidity

/-- The points `inputGuard` and `commitmentGuard` check, by index: `P`; `Y`. -/
def guardIdx : List (Fin 1) × List (Fin 1) := ([0], [0])

/-- The check's terms on the points `X`, `Y`, `H`, in the sdk's `msm` order. One constraint, so
    no `w`. -/
def msmTerms {α : Type} (X : Fin 1 → α) (Y : Fin 1 → α) (H : α) (c _w : Scalar)
    (z : ScalarVec 1) : List (Scalar × α) :=
  [(z 0, H), (-c, X 0), (-1, Y 0)]

/-- The spec's `verify` is the guards on the encodings, then the sum of `msmTerms` at the
    challenges `c` and `w` of `challengeCAndW`. With one constraint, the sum does not depend on
    `w`, so the test checks the transcript up to `c` only (`transcriptC_eq`). -/
theorem verify_iff (t : State) (X : PointVec 1) (π : Proof 1 1) :
    verify t X π ↔
      noIdentity ((guardIdx.1.map X).map pointBytes) ∧
      noIdentity ((guardIdx.2.map π.Y).map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      evalMsm (msmTerms X π.Y H c w π.z) = 0 := by
  have hmsm (c w : Scalar) : evalMsm (msmTerms X π.Y H c w π.z) =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [evalMsm, msm, msmTerms, batch, protocol, Matrix.vecHead]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, guardIdx, Protocol.verify, hmsm]

-- The vectors' chunks: `P`, then `Y`, then `z`. The sdk stops the transcript at `c`.
#eval sigmaTest "a2_8" context labels b!"pubkey-validity-instruction"
  guardIdx (msmTerms · · "H") (drawsW := false)
