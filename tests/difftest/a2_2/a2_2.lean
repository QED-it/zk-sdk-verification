-- A2.2 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.CiphertextCiphertextEquality
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.CiphertextCiphertextEquality

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 3 4 := (Transcript.ciphertextCiphertextEquality, none,
  ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"], ![b!"z_s", b!"z_x", b!"z_r"])

example : labels =
    (protocol.sep, protocol.handles, protocol.commitmentLabels, protocol.responseLabels) := rfl

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 6 → α) (Y : Fin 4 → α) (G H : α) (c w : Scalar)
    (z : ScalarVec 3) : List (Scalar × α) :=
  [(z 0, X 0), (-c, H), (-1, Y 0),
    (w * z 1, G), (w * z 0, X 2), (-w * c, X 1), (-w, Y 1),
    (w * w * z 1, G), (w * w * z 2, H), (-w * w * c, X 4), (-w * w, Y 2),
    (w * w * w * z 2, X 3), (-w * w * w * c, X 5), (-w * w * w, Y 3)]

/-- The spec's `verify` is the guards on the encodings, then the sum of `msmTerms` at the
    challenges `c` and `w` (their transcript: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 6) (π : Proof 3 4) :
    verify t X π ↔
      noIdentity ([X 0, X 1, X 2, X 3].map pointBytes) ∧
      noIdentity ([π.Y 0, π.Y 1, π.Y 2, π.Y 3].map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have hmsm (c w : Scalar) : ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, hmsm]

-- The vectors' chunks: `P₁, P₂, C₁, D₁, C₂, D₂`, then `Y_0, ..., Y_3`, then `z_s, z_x, z_r`.
#eval sigmaTest "a2_2" [10, 11, 12] [0, 1, 2, 3] [6, 7, 8, 9] fun v ch =>
  let (x, y, z) : (Fin 6 → Bytes) × (Fin 4 → Bytes) × ScalarVec 3 :=
    (![v 0, v 2, v 3, v 1, v 4, v 5], fun i => v (6 + i), fun j => ofBytesWide (v (10 + j)))
  (transcript context labels (newZkElgamal b!"ciphertext-ciphertext-equality-instruction") x y z,
    msmTerms (hex ∘ x) (hex ∘ y) "G" "H" (ch 0) (ch 1) z)
