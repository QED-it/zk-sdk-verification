-- A2.5 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.GroupedValidity3
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.GroupedValidity3

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 2 4 :=
  (Transcript.validity, some 3, ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"], ![b!"z_r", b!"z_x"])

example : labels =
    (protocol.sep, protocol.handles, protocol.commitmentLabels, protocol.responseLabels) := rfl

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 7 → α) (Y : Fin 4 → α) (G H : α) (c w : Scalar)
    (z : ScalarVec 2) : List (Scalar × α) :=
  [(z 0, H), (z 1, G), (-c, X 3), (-1, Y 0),
    (w * z 0, X 0), (-w * c, X 4), (-w, Y 1),
    (w * w * z 0, X 1), (-w * w * c, X 5), (-w * w, Y 2),
    (w * w * w * z 0, X 2), (-w * w * w * c, X 6), (-w * w * w, Y 3)]

/-- The spec's `verify` is the guards on the encodings (not `P₃`, `Y_3`), then the sum of
    `msmTerms` at the challenges `c` and `w` (their transcript: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 7) (π : Proof 2 4) :
    verify t X π ↔
      noIdentity ([X 0, X 1, X 3].map pointBytes) ∧
      noIdentity ([π.Y 0, π.Y 1, π.Y 2].map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have hmsm (c w : Scalar) : ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, hmsm]

-- The vectors' chunks: `P₁, P₂, P₃, C, D₁, D₂, D₃`, then `Y_0, ..., Y_3`, then `z_r, z_x`.
#eval sigmaTest "a2_5" [11, 12] [0, 1, 3] [7, 8, 9] fun v ch =>
  let (x, y, z) : (Fin 7 → Bytes) × (Fin 4 → Bytes) × ScalarVec 2 :=
    (fun i => v i, fun i => v (7 + i), fun j => ofBytesWide (v (11 + j)))
  let t := newZkElgamal b!"grouped-ciphertext-validity-3-handles-instruction"
  (transcript context labels t x y z, msmTerms (hex ∘ x) (hex ∘ y) "G" "H" (ch 0) (ch 1) z)
