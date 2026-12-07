/-
`Bridge/Sigma/PercentageWithCap.lean` - the extracted percentage-with-cap proof against
`Spec/Sigma/PercentageWithCap.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `PercentageWithCapProof::verify` accepts exactly when the proof
decompresses and the spec's `verify` accepts.

`new_eq_prove`: the Rust `PercentageWithCapProof::new` is the spec's `prove` on `witness` and
`draw`, compressed, with the transcript after it. It runs both provers and keeps `proveEqual` if
`fee < m`, else `proveMax`.

A2.7 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, from each branch's (`new_verify_max`, `new_verify_equal`): the
  spec's `completeness_max` and `completeness_equal` through both refinements; its `h` holds
  for an honest caller (`honest_witness`).
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.PercentageWithCap

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.PercentageWithCap

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.percentage_with_cap (PercentageWithCapProof)
export sigma_proofs.percentage_with_cap.PercentageWithCapProof
  (verify new hash_context_into_transcript)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.PercentageWithCap (Proof Witness RandMax RandEqual context challengeC challengeCAndW
  IsMax IsEqual checks proveMax proveEqual prove inputGuard commitmentGuard verify
  completeness_max completeness_equal completeness)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `C_fee`, `C_delta`,
    `C_claimed` (`absorbContext`), then the cap `m` (`absorbU64`). -/
@[simp] theorem hash_context_eq (C_fee C_delta C_claimed : Point) (m : Std.U64) (t : State) :
    rust_extraction.hash_context_into_transcript C_fee C_delta C_claimed m t =
      ok (absorbU64 (absorbContext spec.context ![C_fee, C_delta, C_claimed] t) b!"max-value"
        m.val) := by
  simp [rust_extraction.hash_context_into_transcript, absorbContext, spec.context]

/-! ### The batched check -/

/-- The spec's batched check is the sdk's twelve-term `vartime_multiscalar_mul`. -/
theorem batch_eq (X : PointVec 3) (m : Fin (2 ^ 64)) (π : spec.Proof) (c_eq w : Scalar) :
    batch w (spec.checks X m π c_eq) =
      msm [π.c_max, -π.c_max * (m.val : Scalar), -π.z_max, 1, w * π.z_x, w * π.z_delta, -w * c_eq,
        -w, w * w * π.z_x, w * w * π.z_claimed, -(w * w) * c_eq, -(w * w)]
        [X 0, G, H, π.Y_max, G, H, X 1, π.Y_delta, G, H, X 2, π.Y_claimed] := by
  simp [batch, Fin.sum_univ_three, msm, spec.checks]
  module

/-! ### Translations

How the Rust's proof, witness, cap and randomness map to the spec's. -/

/-- The spec's proof `π` as a Rust proof: compress its commitments. -/
noncomputable def compressProof (π : spec.Proof) : rust_extraction.PercentageWithCapProof :=
  ⟨⟨compress π.Y_max, π.z_max, π.c_max⟩,
    ⟨compress π.Y_delta, compress π.Y_claimed, π.z_x, π.z_delta, π.z_claimed⟩⟩

/-- The Rust proof as a spec's proof: decompress its commitments, or `none` if one fails. -/
noncomputable def decompressProof (proof : rust_extraction.PercentageWithCapProof) :
    Option spec.Proof :=
  let ⟨⟨c0, z_max, c_max⟩, ⟨c1, c2, z_x, z_delta, z_claimed⟩⟩ := proof
  return ⟨← decompress c0, z_max, c_max, ← decompress c1, ← decompress c2, z_x, z_delta,
    z_claimed⟩

/-- `decompressProof`, unfolded: the commitments decompress to `π`'s. -/
theorem decompressProof_eq_some (proof : rust_extraction.PercentageWithCapProof) (π : spec.Proof) :
    decompressProof proof = some π ↔
      ∃ Y_max Y_delta Y_claimed, decompress proof.percentage_max_proof.Y_max_proof = some Y_max ∧
        decompress proof.percentage_equality_proof.Y_delta = some Y_delta ∧
        decompress proof.percentage_equality_proof.Y_claimed = some Y_claimed ∧
        π = ⟨Y_max, proof.percentage_max_proof.z_max_proof, proof.percentage_max_proof.c_max_proof,
          Y_delta, Y_claimed, proof.percentage_equality_proof.z_x,
          proof.percentage_equality_proof.z_delta, proof.percentage_equality_proof.z_claimed⟩ := by
  obtain ⟨⟨c0, z_max, c_max⟩, ⟨c1, c2, z_x, z_delta, z_claimed⟩⟩ := proof
  simp only [decompressProof]
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> simp [eq_comm]

/-- A compressed proof decompresses back: `decompress (compress Y) = some Y`. -/
theorem decompressProof_compressProof (π : spec.Proof) :
    decompressProof (compressProof π) = some π := by
  simp [decompressProof, compressProof, decompress_compress]

/-- The spec's witness from `new`'s arguments:
    - `R_0`: `r_fee`;
    - `R_1`: `[delta_amount, r_delta, r_claimed]`. -/
def witness (r_fee : Scalar) (delta_amount : Std.U64) (r_delta r_claimed : Scalar) :
    spec.Witness :=
  ⟨r_fee, ofNat delta_amount.val, r_delta, r_claimed⟩

/-- The spec's cap from the `u64` `m` of `new` and `verify`. -/
def cap (m : Std.U64) : Fin (2 ^ 64) := ⟨m.val, by scalar_tac⟩

/-- The spec's cap has the value of `m`. -/
@[simp] theorem cap_val (m : Std.U64) : (cap m).val = m.val := rfl

/-- The spec's randomness, drawn as the sdk's `new` draws it. -/
def draw : Result (spec.RandMax × spec.RandEqual) := do
  -- `proveMax`: simulate `R_1` with `[z_x, z_delta, z_claimed, c_eq]`, then the nonce `y_max`.
  let a ← rust_extraction.random_nonces 4#usize
  let (y_max, _) ← curve25519_dalek.scalar.Scalar.random
    (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
      rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
  -- `proveEqual`: simulate `R_0` with `[z_max, c_max]`, then nonces `[y_x, y_delta, y_claimed]`.
  let b ← rust_extraction.random_nonces 2#usize
  let y ← rust_extraction.random_nonces 3#usize
  ok (⟨y_max, a.val[3]!, a.val[0]!, a.val[1]!, a.val[2]!⟩,
    ⟨y.val[0]!, y.val[1]!, y.val[2]!, b.val[1]!, b.val[0]!⟩)

end ZkSdk.Bridge.PercentageWithCap

open ZkSdk.Bridge.PercentageWithCap

/-! ### A2.7 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- domain separator.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.PercentageWithCapProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.PercentageWithCapProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  percentageWithCapSep
-- The arithmetic, branch selection and transcript copy of `verify` and `new`.
attribute [local simp] curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubScalarScalar.sub
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul
  curve25519_dalek.scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select
  U64.Insts.SubtleConstantTimeGreater.ct_gt merlin.transcript.Transcript.Insts.CoreCloneClone.clone
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.7, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.PercentageWithCap.verify_eq_verify (proof : rust_extraction.PercentageWithCapProof)
    (C_fee C_delta C_claimed : Point) (m : Std.U64) (t : State) :
    (∃ t', rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Ok (), t')) ↔
      ∃ π, decompressProof proof = some π ∧
        spec.verify t ![C_fee, C_delta, C_claimed] (cap m) π := by
  obtain ⟨⟨c0, z_max, c_max⟩, ⟨c1, c2, z_x, z_delta, z_claimed⟩⟩ := proof
  unfold rust_extraction.verify
  simp only [spec.verify, spec.inputGuard, spec.commitmentGuard, batch_eq,
    decompressProof_eq_some]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : C_fee = 0 ∨ C_delta = 0 ∨ C_claimed = 0
  · rcases hX with h | h | h <;> simp [h]
  simp only [not_or] at hX
  -- Reject identity bytes for `Y_max`, `Y_delta`, `Y_claimed` in turn: both sides fail.
  by_cases h0 : c0 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h1 : c1 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h2 : c2 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else all are encodings, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hd0 | ⟨Y0, rfl⟩ := Bridge.decompress_cases c0 <;>
    obtain hd1 | ⟨Y1, rfl⟩ := Bridge.decompress_cases c1 <;>
    obtain hd2 | ⟨Y2, rfl⟩ := Bridge.decompress_cases c2 <;>
    simp [*, decompress_compress, spec.challengeCAndW, spec.challengeC]
  split_ifs <;> simp_all [isIdentity_compress, ofNat]

/-- A2.7, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.PercentageWithCap.verify_total (proof : rust_extraction.PercentageWithCapProof)
    (C_fee C_delta C_claimed : Point) (m : Std.U64) (t : State) :
    ∃ r t', rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (r, t') := by
  obtain ⟨⟨c0, z_max, c_max⟩, ⟨c1, c2, z_x, z_delta, z_claimed⟩⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hX : C_fee = 0 ∨ C_delta = 0 ∨ C_claimed = 0
  · rcases hX with h | h | h <;> simp [h]
  simp only [not_or] at hX
  simp [hX]
  -- Return `Err` on identity commitment bytes or a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.7, refinement: `PercentageWithCapProof::new` is the spec's honest proof `spec.prove`,
    compressed: `spec.proveEqual` when the cap `m` exceeds the fee, else
    `spec.proveMax`, on `witness` and `draw`. -/
theorem ZkSdk.PercentageWithCap.new_eq_prove (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State) :
    rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed r_claimed m t =
      (do let ρ ← draw
          let X := ![C_fee, C_delta, C_claimed]
          let s := witness r_fee delta_amount r_delta r_claimed
          let π := spec.prove t X (cap m) (fee.val < m.val) s ρ
          ok (compressProof π, (spec.challengeCAndW t X (cap m) π).2.2)) := by
  unfold rust_extraction.new draw
  -- Unfold both Rust provers and the selection between their proofs, and both spec provers.
  simp [sigma_proofs.percentage_with_cap.PercentageWithCapProof.create_proof_percentage_above_max,
    sigma_proofs.percentage_with_cap.PercentageWithCapProof.create_proof_percentage_below_max,
    sigma_proofs.percentage_with_cap.PercentageMaxProof.Insts.SubtleConditionallySelectable.conditional_select,
    sigma_proofs.percentage_with_cap.PercentageEqualityProof.Insts.SubtleConditionallySelectable.conditional_select,
    sigma_proofs.percentage_with_cap.conditional_select_ristretto, Array.index_usize, msm,
    spec.prove, spec.proveEqual, spec.proveMax, spec.challengeCAndW, spec.challengeC, compressProof,
    witness]
  -- Both sides draw the same nonces in the same order: fix them.
  refine bind_congr fun a => bind_congr (m := Result) fun ⟨y_max, r⟩ => ?_
  -- The simulated commitments, as the sdk's multiscalar multiplications sum them.
  have hsim_max (z c k : Scalar) (C : Point) :
      z • H - c • (C - k • G) = z • H + (-(c • C) + (c * k) • G) := by module
  have hsim_equal (z z' c : Scalar) (C : Point) :
      z • G + z' • H - c • C = z • G + (z' • H + -(c • C)) := by module
  -- Keep the selected branch: both sides are its proof and transcript.
  by_cases h : fee.val < m.val <;> simp [h] <;>
    refine bind_congr fun b => bind_congr (m := Result) fun y => ?_ <;>
    simp [ofNat, hsim_max, hsim_equal]

/-- A2.7, completeness of the max branch on the Rust: the sdk accepts the proof its `new` returns
    when the fee is not below the cap `m` and `C_fee` commits to `m`, provided none of
    the instance and the commitments `Y` is the identity (which `spec.verify` rejects). -/
theorem ZkSdk.PercentageWithCap.new_verify_max (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    (ρ_max : spec.RandMax) (ρ_eq : spec.RandEqual) (hm : m.val ≤ fee.val)
    -- `spec.completeness_max`'s hypotheses.
    (h : spec.IsMax ![C_fee, C_delta, C_claimed] (cap m)
      (witness r_fee delta_amount r_delta r_claimed))
    (hX : spec.inputGuard ![C_fee, C_delta, C_claimed])
    (hY : spec.commitmentGuard (spec.proveMax t ![C_fee, C_delta, C_claimed] (cap m)
      (witness r_fee delta_amount r_delta r_claimed) ρ_max))
    -- The randomness `new` draws.
    (hρ : draw = ok (ρ_max, ρ_eq)) :
    ∃ proof t₁, rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed
        r_claimed m t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove, hρ, bind_ok, spec.prove, not_lt.mpr hm, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, decompressProof_compressProof _,
    spec.completeness_max t _ (cap m) _ _ h hX hY⟩⟩

/-- A2.7, completeness of the equality branch on the Rust: the sdk accepts the proof its `new`
    returns when the fee is below the cap `m` and `C_delta` and `C_claimed` commit to
    `delta_amount`, provided none of the instance and the commitments `Y` is the identity (which
    `spec.verify` rejects). -/
theorem ZkSdk.PercentageWithCap.new_verify_equal (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    (ρ_max : spec.RandMax) (ρ_eq : spec.RandEqual) (hm : fee.val < m.val)
    -- `spec.completeness_equal`'s hypotheses, at `x = delta_amount`.
    (h : spec.IsEqual ![C_fee, C_delta, C_claimed]
      (witness r_fee delta_amount r_delta r_claimed))
    (hX : spec.inputGuard ![C_fee, C_delta, C_claimed])
    (hY : spec.commitmentGuard (spec.proveEqual t ![C_fee, C_delta, C_claimed] (cap m)
      (witness r_fee delta_amount r_delta r_claimed) ρ_eq))
    -- The randomness `new` draws.
    (hρ : draw = ok (ρ_max, ρ_eq)) :
    ∃ proof t₁, rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed
        r_claimed m t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove, hρ, bind_ok, spec.prove, hm, decide_true, ↓reduceIte]
  exact ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, decompressProof_compressProof _,
    spec.completeness_equal t _ (cap m) _ _ h hX hY⟩⟩

/-- A2.7, completeness on the Rust: the sdk accepts the proof its `new` returns, for a witness of
    the branch `new` selects, provided none of the instance and the commitments `Y` is the
    identity (which `spec.verify` rejects). -/
theorem ZkSdk.PercentageWithCap.new_verify (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    (ρ_max : spec.RandMax) (ρ_eq : spec.RandEqual)
    -- `spec.completeness`'s hypotheses, on the branch `new` selects: `R_1` if `fee < m`.
    (h : if fee.val < m.val then
        spec.IsEqual ![C_fee, C_delta, C_claimed]
          (witness r_fee delta_amount r_delta r_claimed)
      else
        spec.IsMax ![C_fee, C_delta, C_claimed] (cap m)
          (witness r_fee delta_amount r_delta r_claimed))
    (hX : spec.inputGuard ![C_fee, C_delta, C_claimed])
    (hY : spec.commitmentGuard (spec.prove t ![C_fee, C_delta, C_claimed] (cap m)
      (fee.val < m.val) (witness r_fee delta_amount r_delta r_claimed) (ρ_max, ρ_eq)))
    -- The randomness `new` draws.
    (hρ : draw = ok (ρ_max, ρ_eq)) :
    ∃ proof t₁, rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed
        r_claimed m t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Ok (), t₂) := by
  -- Each branch is its own theorem.
  by_cases hm : fee.val < m.val <;> simp only [hm, ↓reduceIte, spec.prove, decide_true,
    decide_false, Bool.false_eq_true] at h hY
  · exact new_verify_equal _ _ _ _ _ _ _ _ _ t ρ_max ρ_eq hm h hX hY hρ
  · exact new_verify_max _ _ _ _ _ _ _ _ _ t ρ_max ρ_eq (not_lt.mp hm) h hX hY hρ

open ZkSdk.Pedersen in
/-- A2.7, completeness: `new_verify`'s `h` holds for an honest caller's commitments. -/
theorem ZkSdk.PercentageWithCap.honest_witness {C_fee C_delta C_claimed : Point}
    {r_fee r_delta r_claimed : Scalar} {fee delta_amount m : Std.U64}
    -- `C_fee` commits to `fee ≤ m`.
    (hfee : C_fee = commit (ofNat fee.val) r_fee) (hm : fee.val ≤ m.val)
    -- Below the cap, `C_delta` and `C_claimed` commit to `delta_amount`.
    (hdelta : fee.val < m.val → C_delta = commit (ofNat delta_amount.val) r_delta ∧
      C_claimed = commit (ofNat delta_amount.val) r_claimed) :
    let X := ![C_fee, C_delta, C_claimed]
    let s := witness r_fee delta_amount r_delta r_claimed
    if fee.val < m.val then spec.IsEqual X s else spec.IsMax X (cap m) s := by
  intro X s
  split_ifs with h
  · simpa [X, s, spec.IsEqual, witness] using hdelta h
  -- At the cap, `fee = m`, so `C_fee` commits to `m`.
  · simp [X, s, spec.IsMax, witness, hfee, ofNat, le_antisymm hm (not_lt.mp h)]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PercentageWithCap.verify_eq_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.verify_eq_verify

/--
info: 'ZkSdk.PercentageWithCap.verify_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 decompress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.verify_total

/--
info: 'ZkSdk.PercentageWithCap.new_eq_prove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.new_eq_prove

/--
info: 'ZkSdk.PercentageWithCap.new_verify_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.new_verify_max

/--
info: 'ZkSdk.PercentageWithCap.new_verify_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.new_verify_equal

/--
info: 'ZkSdk.PercentageWithCap.new_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.new_verify

/--
info: 'ZkSdk.PercentageWithCap.honest_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.honest_witness
