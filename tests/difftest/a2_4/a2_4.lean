-- A2.4 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.GroupedValidity2
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.GroupedValidity2

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 2 3 :=
  (Transcript.validity, some 2, ![b!"Y_0", b!"Y_1", b!"Y_2"], ![b!"z_r", b!"z_x"])

example : labels =
    (protocol.sep, protocol.handles, protocol.commitmentLabels, protocol.responseLabels) := rfl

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
      noIdentity ([X 0, X 2].map pointBytes) ∧ noIdentity ([π.Y 0, π.Y 1].map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have hmsm (c w : Scalar) : ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, hmsm]

-- The vectors' chunks: `P₁, P₂, C, D₁, D₂`, then `Y_0, Y_1, Y_2`, then `z_r, z_x`.
#eval sigmaTest "a2_4" [8, 9] [0, 2] [5, 6] fun v ch =>
  let (x, y, z) : (Fin 5 → Bytes) × (Fin 3 → Bytes) × ScalarVec 2 :=
    (fun i => v i, fun i => v (5 + i), fun j => ofBytesWide (v (8 + j)))
  let t := newZkElgamal b!"grouped-ciphertext-validity-2-handles-instruction"
  (transcript context labels t x y z, msmTerms (hex ∘ x) (hex ∘ y) "G" "H" (ch 0) (ch 1) z)
