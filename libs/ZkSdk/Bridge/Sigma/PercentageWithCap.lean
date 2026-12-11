/-
`Bridge/Sigma/PercentageWithCap.lean` - the extracted percentage-with-cap proof against
`Spec/Sigma/PercentageWithCap.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `PercentageWithCapProof::verify` is equivalent to the spec's
`verify`. The Rust proof holds `Y_max`, `Y_delta`, `Y_claimed` as compressed bytes and rejects
any that do not decompress; the spec's proof holds the decompressed points (`decompressProof`).

`new_eq_prove`: the Rust `PercentageWithCapProof::new` is the spec's `prove`, on the randomness
of `random_nonces` and `Scalar::random` (opaque randomness, `sigma-nonces.patch`): `new` draws it
(`draw`), then runs `newWithNonces`. It runs both provers and keeps `proveEqual` if `fee < m`,
else `proveMax`.

A2.7 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its
  randomness passes the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with
  `Err` for some randomness (`new_verify_fails`), with probability `≤ 3/ℓ` for uniform randomness
  (`new_verify_prob`).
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
export ZkSdk.PercentageWithCap (Proof Witness context challengeC challengeCAndW IsMax IsEqual
  checks proveMax proveEqual prove inputGuard commitmentGuard verify completeness_iff
  completeness_prob)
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

/-! ### Instance and witness

How the Rust's instance, witness, cap, proof and randomness map to the spec's. -/

/-- The spec's instance `X = [C_fee, C_delta, C_claimed]` from `new`'s arguments. -/
def instanceOf (C_fee C_delta C_claimed : Point) : PointVec 3 := ![C_fee, C_delta, C_claimed]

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
def witnessOf (r_fee : Scalar) (delta_amount : Std.U64) (r_delta r_claimed : Scalar) :
    spec.Witness :=
  ⟨r_fee, ofNat delta_amount.val, r_delta, r_claimed⟩

/-- The spec's cap from the `u64` `m` of `new` and `verify`. -/
def cap (m : Std.U64) : Fin (2 ^ 64) := ⟨m.val, by scalar_tac⟩

/-- The spec's cap has the value of `m`. -/
@[simp] theorem cap_val (m : Std.U64) : (cap m).val = m.val := rfl

/-- The branch `new` proves, the spec's `equalBranch`: `R_1` (`proveEqual`) if `fee < m`, else
    `R_0` (`proveMax`). -/
def equalBranch (fee m : Std.U64) : Bool := fee.val < m.val

/-- The spec's randomness `ρ`, drawn as the sdk's `new` draws it: `new` draws both provers'
    randomness, and keeps the selected one's (`proveEqual`'s if `equalBranch`). -/
def draw (equalBranch : Bool) : Result (ScalarVec 5) := do
  -- `proveMax`: simulate `R_1` with `[z_x, z_delta, z_claimed, c_eq]`, then the nonce `y_max`.
  let a ← rust_extraction.random_nonces 4#usize
  let (y_max, _) ← curve25519_dalek.scalar.Scalar.random
    (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
      rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
  -- `proveEqual`: simulate `R_0` with `[z_max, c_max]`, then nonces `[y_x, y_delta, y_claimed]`.
  let b ← rust_extraction.random_nonces 2#usize
  let y ← rust_extraction.random_nonces 3#usize
  ok (if equalBranch then ![y.val[0]!, y.val[1]!, y.val[2]!, b.val[1]!, b.val[0]!]
    else ![y_max, a.val[3]!, a.val[0]!, a.val[1]!, a.val[2]!])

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

/-- The spec's honest proof on the randomness `ρ`, compressed: `PercentageWithCapProof::new`
    after its draws (`new_eq_prove`). -/
noncomputable def ZkSdk.PercentageWithCap.newWithNonces (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    (ρ : ScalarVec 5) :
    Result (rust_extraction.PercentageWithCapProof × State) :=
  let X := instanceOf C_fee C_delta C_claimed
  let π := spec.prove t X (cap m) (equalBranch fee m)
    (witnessOf r_fee delta_amount r_delta r_claimed) ρ
  ok (compressProof π, (spec.challengeCAndW t X (cap m) π).2.2)

/-- A2.7, refinement: `PercentageWithCapProof::new` is the spec's honest proof `spec.prove`,
    compressed, on the randomness `ρ` drawn by `random_nonces` and `Scalar::random`
    (`newWithNonces ρ`): `proveEqual` if `fee < m`, else `proveMax`. -/
theorem ZkSdk.PercentageWithCap.new_eq_prove (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State) :
    rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed r_claimed m t =
      (do let ρ ← draw (equalBranch fee m)
          newWithNonces C_fee r_fee fee C_delta r_delta delta_amount C_claimed r_claimed m t
            ρ) := by
  unfold rust_extraction.new draw
  -- Unfold both Rust provers and the selection between their proofs, and both spec provers.
  simp [sigma_proofs.percentage_with_cap.PercentageWithCapProof.create_proof_percentage_above_max,
    sigma_proofs.percentage_with_cap.PercentageWithCapProof.create_proof_percentage_below_max,
    sigma_proofs.percentage_with_cap.PercentageMaxProof.Insts.SubtleConditionallySelectable.conditional_select,
    sigma_proofs.percentage_with_cap.PercentageEqualityProof.Insts.SubtleConditionallySelectable.conditional_select,
    sigma_proofs.percentage_with_cap.conditional_select_ristretto, Array.index_usize, msm,
    newWithNonces, instanceOf, spec.prove, spec.proveEqual, spec.proveMax, spec.challengeCAndW,
    spec.challengeC, compressProof, witnessOf, equalBranch]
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

/-- A2.7, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the randomness `new` draws passes the commitment guard, the sdk accepts the
    proof of `new`. -/
theorem ZkSdk.PercentageWithCap.new_verify_of_commitmentGuard (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    (ρ : ScalarVec 5)
    -- The witness satisfies the branch `new` selects: `R_1` if `fee < m`, else `R_0`.
    (h : if equalBranch fee m then
        spec.IsEqual (instanceOf C_fee C_delta C_claimed)
          (witnessOf r_fee delta_amount r_delta r_claimed)
      else
        spec.IsMax (instanceOf C_fee C_delta C_claimed) (cap m)
          (witnessOf r_fee delta_amount r_delta r_claimed))
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf C_fee C_delta C_claimed))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf C_fee C_delta C_claimed) (cap m)
      (equalBranch fee m) (witnessOf r_fee delta_amount r_delta r_claimed) ρ))
    -- The randomness `new` draws.
    (hρ : draw (equalBranch fee m) = ok ρ) :
    ∃ proof t₁, rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed
        r_claimed m t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove, hρ, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  exact ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, decompressProof_compressProof _,
    (spec.completeness_iff t _ (cap m) _ _ _ (by simpa using h) hX).mpr hY⟩⟩

/-- A2.7, completeness on the Rust is not perfect: for every input, honest ones included, if
    `new` draws `ρ = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.PercentageWithCap.new_verify_fails (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    -- `new` draws `ρ = 0`.
    (hρ : draw (equalBranch fee m) = ok 0) :
    ∃ proof t₁, rust_extraction.new C_fee r_fee fee C_delta r_delta delta_amount C_claimed
        r_claimed m t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Err e, t₂) := by
  simp only [new_eq_prove, hρ, bind_ok]
  -- `verify` returns `Err`, or `Ok` (`verify_total`), which the commitment guard rules out.
  refine ⟨_, _, rfl, Bridge.err_of_not_ok (verify_total ..) fun hv => ?_⟩
  -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_max = y_max·H ≠ 0` (`proveMax`)
  -- and `Y_delta = y_x·G + y_delta·H ≠ 0` (`proveEqual`); but `ρ = 0`.
  obtain ⟨_, hπ, hv'⟩ := (verify_eq_verify ..).mp hv
  cases (decompressProof_compressProof _).symm.trans hπ
  have hY := hv'.2.1
  generalize equalBranch fee m = b at hY
  cases b <;> simp [spec.commitmentGuard, spec.prove, spec.proveMax, spec.proveEqual] at hY

open scoped ENNReal in
/-- A2.7, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 3/ℓ`, if `new` draws
    its randomness uniformly (trusted base: the scalars of `random_nonces` and `Scalar::random`
    are uniform). As `new` returns and `verify` never panics (`verify_total`), the sdk accepts
    with probability `≥ 1 - 3/ℓ`. -/
theorem ZkSdk.PercentageWithCap.new_verify_prob (C_fee : Point) (r_fee : Scalar)
    (fee : Std.U64) (C_delta : Point) (r_delta : Scalar) (delta_amount : Std.U64)
    (C_claimed : Point) (r_claimed : Scalar) (m : Std.U64) (t : State)
    -- The witness satisfies the branch `new` selects, and the input guard holds.
    (h : if equalBranch fee m then
        spec.IsEqual (instanceOf C_fee C_delta C_claimed)
          (witnessOf r_fee delta_amount r_delta r_claimed)
      else
        spec.IsMax (instanceOf C_fee C_delta C_claimed) (cap m)
          (witnessOf r_fee delta_amount r_delta r_claimed))
    (hX : spec.inputGuard (instanceOf C_fee C_delta C_claimed)) :
    -- `Pr_{ρ uniform} [verify (newWithNonces ρ) = Err] ≤ 3/ℓ`.
    uniformNonces 5 {ρ | ∃ proof t₁, newWithNonces C_fee r_fee fee C_delta r_delta delta_amount
        C_claimed r_claimed m t ρ = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof C_fee C_delta C_claimed m t = ok (.Err e, t₂)} ≤
      3 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 3/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_)
    (spec.completeness_prob t _ (cap m) (equalBranch fee m) _ (by simpa using h) hX)
  refine Bridge.err_subset fun ρ hok => ⟨_, _, rfl, ?_⟩
  -- The proof decompresses, so `spec.verify` makes the sdk return `Ok`.
  exact (verify_eq_verify ..).mpr ⟨_, decompressProof_compressProof _, hok⟩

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
info: 'ZkSdk.PercentageWithCap.new_verify_of_commitmentGuard' depends on axioms: [propext,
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
#print axioms ZkSdk.PercentageWithCap.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.PercentageWithCap.new_verify_fails' depends on axioms: [propext,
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
#print axioms ZkSdk.PercentageWithCap.new_verify_fails

/--
info: 'ZkSdk.PercentageWithCap.new_verify_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
 H,
 H_ne_zero,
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
#print axioms ZkSdk.PercentageWithCap.new_verify_prob
