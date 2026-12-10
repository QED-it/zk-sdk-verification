-- A2.1 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.CiphertextCommitmentEquality
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.CiphertextCommitmentEquality

/-- `protocol`'s separator and labels (`transcript_eq`). -/
def labels : Labels 3 3 := (Transcript.ciphertextCommitmentEquality, none,
  ![b!"Y_0", b!"Y_1", b!"Y_2"], ![b!"z_s", b!"z_x", b!"z_r"])

example : labels =
    (protocol.sep, protocol.handles, protocol.commitmentLabels, protocol.responseLabels) := rfl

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
      noIdentity ([X 0, X 1, X 2, X 3].map pointBytes) ∧
      noIdentity ([π.Y 0, π.Y 1, π.Y 2].map pointBytes) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have hmsm (c w : Scalar) : ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, hmsm]

-- The vectors' chunks: `P, C, D, C'`, then `Y_0, Y_1, Y_2`, then `z_s, z_x, z_r`.
#eval sigmaTest "a2_1" [7, 8, 9] [0, 1, 2, 3] [4, 5, 6] fun v ch =>
  let (x, y, z) : (Fin 4 → Bytes) × (Fin 3 → Bytes) × ScalarVec 3 :=
    (fun i => v i, fun i => v (4 + i), fun j => ofBytesWide (v (7 + j)))
  (transcript context labels (newZkElgamal b!"ciphertext-commitment-equality-instruction") x y z,
    msmTerms (hex ∘ x) (hex ∘ y) "G" "H" (ch 0) (ch 1) z)
