-- A2.7 differential test, Lean half (`DiffTest/Sigma.lean`): the spec's `verify`.
import ZkSdk.Spec.Sigma.PercentageWithCap
import DiffTest.Sigma
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.PercentageWithCap

/-- `challengeCAndW`'s separator and labels as `Labels`, with `c_max` among the responses. -/
def labels : Labels 5 3 where
  sep := Transcript.percentageWithCap
  commitmentLabels := ![b!"Y_max_proof", b!"Y_delta", b!"Y_claimed"]
  responseLabels := ![b!"z_max", b!"c_max_proof", b!"z_x", b!"z_delta_real", b!"z_claimed"]

/-- A proof's points, in the transcript's order. -/
def Y (π : PercentageWithCap.Proof) : PointVec 3 := ![π.Y_max, π.Y_delta, π.Y_claimed]

/-- A proof's scalars, in the transcript's order. -/
def z (π : PercentageWithCap.Proof) : ScalarVec 5 :=
  ![π.z_max, π.c_max, π.z_x, π.z_delta, π.z_claimed]

/-- `challengeC`'s step after the instance: the cap `m`. -/
def absorbCap (m : ℕ) (t : State) : State := absorbU64 t b!"max-value" m

example (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (π : PercentageWithCap.Proof) :
    transcript context labels t (fun i => pointBytes (X i)) (fun i => pointBytes (Y π i)) (z π)
      (absorbCap m) = (challengeCAndW t X m π).2.2 := rfl

/-- The indices of the points of `X` that `inputGuard` checks: all. -/
def inputGuardIdx : List (Fin 3) := [0, 1, 2]

/-- The indices of the points of `Y` that `commitmentGuard` checks: all. -/
def commitmentGuardIdx : List (Fin 3) := [0, 1, 2]

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order, at the
    cap `m` and `c_eq = c - c_max`. -/
def msmTerms {α : Type} (X : Fin 3 → α) (Y : Fin 3 → α) (G H : α) (m c w : Scalar)
    (z : ScalarVec 5) : List (Scalar × α) :=
  let c_eq := c - z 1
  [(z 1, X 0), (-z 1 * m, G), (-z 0, H), (1, Y 0),
    (w * z 2, G), (w * z 3, H), (-w * c_eq, X 1), (-w, Y 1),
    (w * w * z 2, G), (w * w * z 4, H), (-w * w * c_eq, X 2), (-w * w, Y 2)]

/-- The spec's `verify` is the guards on the encodings, then the sum of `msmTerms` at the cap
    `m` and the challenges `c` and `w` (their transcript: the `example` above). -/
theorem verify_iff (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (π : PercentageWithCap.Proof) :
    verify t X m π ↔
      noIdentity ((inputGuardIdx.map X).map pointBytes) ∧
      noIdentity ((commitmentGuardIdx.map (Y π)).map pointBytes) ∧
      let (c, w, _) := challengeCAndW t X m π
      evalMsm (msmTerms X (Y π) G H m.val c w (z π)) = 0 := by
  have hmsm (c w : Scalar) : evalMsm (msmTerms X (Y π) G H m.val c w (z π)) =
      batch w (checks X m π (c - π.c_max)) := by
    simp [evalMsm, msm, msmTerms, batch, checks, Y, z, Fin.sum_univ_three]
    module
  rw [noIdentity_iff, noIdentity_iff]
  simp only [hmsm]
  simp [verify, inputGuard, commitmentGuard, inputGuardIdx, commitmentGuardIdx, Y]

-- The vectors' data: `C_fee, C_delta, C_claimed`, the cap `m` (8 bytes), then the chunks
-- `Y_max, z_max, c_max, Y_delta, Y_claimed, z_x, z_delta, z_claimed`.
#eval runVectors "a2_7" fun data ch => do
  let (X, m, proof) := (chunk data ∘ Fin.val, leNat ((data.drop 96).take 8), chunk (data.drop 104))
  let (Y, z) : (Fin 3 → Bytes) × (Fin 5 → Bytes) := (proof ∘ ![0, 3, 4], proof ∘ ![1, 2, 5, 6, 7])
  guards (List.ofFn z) (inputGuardIdx.map X) (commitmentGuardIdx.map Y)
  let z := ofBytesWide ∘ z
  let t := transcript context labels (newZkElgamal b!"percentage-with-cap-instruction") X Y z
    (absorbCap m)
  return (t, msmTerms (hex ∘ X) (hex ∘ Y) "G" "H" m (ch 0) (ch 1) z)
