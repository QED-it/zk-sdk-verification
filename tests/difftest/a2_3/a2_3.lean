-- A2.3 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.ZeroCiphertext
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.ZeroCiphertext

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 1 2 := (Transcript.zeroCiphertext, none, ![b!"Y_P", b!"Y_D"], ![b!"z"])

example : labels =
    (protocol.sep, protocol.handles, protocol.commitmentLabels, protocol.responseLabels) := rfl

/-- The batched check's terms on the points `X`, `Y`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 3 → α) (Y : Fin 2 → α) (H : α) (c w : Scalar)
    (z : ScalarVec 1) : List (Scalar × α) :=
  [(z 0, X 0), (-c, H), (-1, Y 0), (w * z 0, X 2), (-w * c, X 1), (-w, Y 1)]

/-- The spec's `verify` is the guards on the encodings (`Y_D` is not checked), then the sum of
    `msmTerms` at the challenges `c` and `w` (their transcript: `transcript_eq`). -/
theorem verify_iff (t : State) (X : PointVec 3) (π : Proof 1 2) :
    verify t X π ↔
      noIdentity ([X 0, X 1, X 2].map pointBytes) ∧ noIdentity ([π.Y 0].map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have hmsm (c w : Scalar) : ((msmTerms X π.Y H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, Protocol.verify, hmsm, and_assoc]

-- The vectors' chunks: `P, C, D`, then `Y_P, Y_D`, then `z`.
#eval sigmaTest "a2_3" [5] [0, 1, 2] [3] fun v ch =>
  let (x, y, z) : (Fin 3 → Bytes) × (Fin 2 → Bytes) × ScalarVec 1 :=
    (fun i => v i, fun i => v (3 + i), fun _ => ofBytesWide (v 5))
  (transcript context labels (newZkElgamal b!"zero-ciphertext-instruction") x y z,
    msmTerms (hex ∘ x) (hex ∘ y) "H" (ch 0) (ch 1) z)
