/-
`Bridge/RangeProof/InnerProduct.lean` - the extracted inner-product verification against
`Spec/RangeProof/InnerProduct.lean`. Per target, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

Lemmas for the range proof's `verify_eq_verify` (`Bridge/RangeProof/Range.lean`):
- `s_eq_prod`, `s_zero`, `s_two_pow_add`: the spec's `sᵢ` as the sdk computes it,
  `(Π_j x_j)⁻¹·Π_{bit k-1-j of i} x_j²`, by `s₀ = (Π_j x_j)⁻¹` and
  `s_(2^p + r) = s_r·x_(k-1-p)²`; true at a zero challenge too;
- `s_rev`: `s` read backwards is `s⁻¹`, as the sdk's `H` coefficients use it;
- `leading_zeros_cast`: `31 - leading_zeros(i as u32)` is `log₂ i`, the sdk's `lg_i`;
- `loop1_spec`: `verification_scalars`' loop computing `s` yields the spec's `s`;
- `batch_invert_eq`: `Scalar::batch_invert` on the challenges is the spec's `batchInv`;
- `loop0_spec`: `verification_scalars`' first loop squares the challenges and their inverses;
- `challengeXc`, `roundChallengesC`, `roundGuardC`: the spec's `challengeX`, `roundChallenges`
  and `roundGuard` on the encodings of `L_j`, `R_j`, which need not decompress
  (`roundChallenges_compress`, `roundGuard_compress`);
- `round_challenge_ok`, `round_challenge_err`: a round's challenge, or its error on an identity
  `L` or `R`;
- `challenges_loop_err`, `challenges_loop_ok`, `challenges_loop_fail`, `challenges_eq`:
  `challenges` draws the round challenges under `roundGuardC`, and errs otherwise;
- `verification_scalars_eqC`, `verification_scalars_eq`: for `n = 2^k`, `0 < k < 32`,
  `verification_scalars` returns the spec's `x_j²`, `batchInv(x)_j²` and `sᵢ` under the round
  guard, and errs otherwise; `verification_scalars_bad`: it errs unless `|L| = |R| = lg_n`,
  `0 < lg_n < 32` and `n = 2^lg_n`.
-/
import ZkSdk.Bridge.RangeProof.Common
import ZkSdk.Spec.RangeProof.InnerProduct

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model
open ZkSdk.Sigma (ScalarVec PointVec)
open ZkSdk.InnerProduct ZkSdk.Transcript

namespace ZkSdk.Bridge.InnerProduct

/-- `a⁻¹·a² = a`, also at `a = 0`. -/
theorem inv_mul_sq (a : Scalar) : a⁻¹ * a ^ 2 = a := by
  by_cases h : a = 0
  · simp [h]
  · field_simp

/-- `sᵢ` as the sdk computes it: `(Π_j x_j)⁻¹` times `x_j²` for each bit `k-1-j` of `i`. -/
theorem s_eq_prod {k : ℕ} (x : ScalarVec k) (i : Fin (2 ^ k)) :
    s x i = (∏ j, x j)⁻¹ * ∏ j : Fin k, if i.val.testBit (k - 1 - j.val) then x j ^ 2 else 1 := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, s]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [inv_mul_sq]

/-- The bits of `2^p + r`, for `r < 2^p`: bit `p`, and `r`'s. -/
theorem testBit_two_pow_add {p r : ℕ} (hr : r < 2 ^ p) (q : ℕ) :
    (2 ^ p + r).testBit q = (q == p || r.testBit q) := by
  rcases lt_trichotomy q p with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [Nat.ne_of_lt h]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]; simp
  · have h2 : 2 ^ p + r < 2 ^ q :=
      lt_of_lt_of_le (by rw [pow_succ]; omega) (Nat.pow_le_pow_right two_pos h)
    rw [Nat.testBit_lt_two_pow h2,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right two_pos h.le))]
    simp [Nat.ne_of_gt h]

/-- `s₀ = (Π_j x_j)⁻¹`: no bit of `0` is set. -/
theorem s_zero {k : ℕ} (x : ScalarVec k) : s x ⟨0, Nat.two_pow_pos k⟩ = (∏ j, x j)⁻¹ := by
  simp [s_eq_prod]

/-- The sdk's recursion: `s_(2^p + r) = s_r · x_(k-1-p)²`, for `r < 2^p` and `p < k`. -/
theorem s_two_pow_add {k p r : ℕ} (x : ScalarVec k) (hp : p < k) (hr : r < 2 ^ p) :
    s x ⟨2 ^ p + r, by
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hp
      have : 2 ^ (p + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hp
      rw [pow_succ] at this; omega⟩ =
      s x ⟨r, lt_of_lt_of_le hr (Nat.pow_le_pow_right two_pos hp.le)⟩ *
        x ⟨k - 1 - p, by omega⟩ ^ 2 := by
  simp only [s_eq_prod, testBit_two_pow_add hr, mul_assoc]
  congr 1
  -- Bit `p` of `2^p + r` is round `k-1-p`'s: one more factor `x_(k-1-p)²`, as `r` lacks it.
  have hrp := Nat.testBit_lt_two_pow hr
  have h1 : x ⟨k - 1 - p, by omega⟩ ^ 2 =
      ∏ j : Fin k, if j = ⟨k - 1 - p, by omega⟩ then x j ^ 2 else 1 := by
    simp
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : k - 1 - j.val = p
  · have hjk := j.isLt
    have : j = ⟨k - 1 - p, by omega⟩ := Fin.ext (by simp; omega)
    have e : k - 1 - (k - 1 - p) = p := by omega
    simp [this, e, hrp]
  · have : j ≠ ⟨k - 1 - p, by omega⟩ := fun h => hj (by rw [h]; dsimp only; omega)
    simp [hj, this]

/-- `s` read backwards is `s⁻¹`: `s_(2^k-1-i) = s_i⁻¹`, also at a zero challenge (both 0). The
    sdk's `H` coefficients use `s` reversed. -/
theorem s_rev {k : ℕ} (x : ScalarVec k) (i : Fin (2 ^ k)) :
    s x ⟨2 ^ k - 1 - i.val, by omega⟩ = (s x i)⁻¹ := by
  simp only [s, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hb : (2 ^ k - 1 - i.val).testBit (k - 1 - j.val) = !i.val.testBit (k - 1 - j.val) := by
    rw [show 2 ^ k - 1 - i.val = 2 ^ k - (i.val + 1) by omega, Nat.testBit_two_pow_sub_succ i.2]
    simp; omega
  rw [hb]
  cases i.val.testBit (k - 1 - j.val) <;> simp

/-- For `1 ≤ i < 2^31`, `31 - leading_zeros(i as u32)` is `log₂ i`: the sdk's `lg_i`. -/
theorem leading_zeros_cast (i : Std.Usize) (h1 : 1 ≤ i.val) (h2 : i.val < 2 ^ 31) :
    (core.num.U32.leading_zeros (UScalar.cast .U32 i)).val = 31 - Nat.log 2 i.val := by
  have hc : (UScalar.cast UScalarTy.U32 i).val = i.val := by
    simp [UScalar.cast_val_eq]; omega
  simp only [core.num.U32.leading_zeros, BitVec.leadingZeros]
  have h0 : (UScalar.cast UScalarTy.U32 i).bv ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp [UScalar.bv_toNat] at this; omega
  have hlog : Nat.log 2 i.val < 31 := Nat.log_lt_of_lt_pow (by omega) h2
  have ht : (UScalar.cast UScalarTy.U32 i).bv.toNat = i.val := by rw [UScalar.bv_toNat, hc]
  simp only [h0, ite_false, ht]
  show (BitVec.ofNat 32 (32 - Nat.log 2 i.val - 1)).toNat = 31 - Nat.log 2 i.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

open range_proof.inner_product.InnerProductProof in
/-- `verification_scalars`' second loop, from entry `start ≥ 1` with the first `start` entries
    of `s` computed: it computes all `2^k`. -/
theorem loop1_spec {nb : ℕ} (hk0 : 0 < nb) (hk : nb < 32) (x : ScalarVec nb)
    (lg_n : Std.Usize) (hlg : lg_n.val = nb) (csq : alloc.vec.Vec Scalar)
    (hcsq : csq.val = List.ofFn fun j => x j ^ 2)
    (iter : core.ops.range.Range Std.Usize) (hend : iter.end.val = 2 ^ nb)
    (h1 : 1 ≤ iter.start.val) (hle : iter.start.val ≤ 2 ^ nb)
    (sv : alloc.vec.Vec Scalar) (hs : sv.val = (List.ofFn (s x)).take iter.start.val) :
    verification_scalars_loop1 iter lg_n csq sv ⦃ fun r => r.val = List.ofFn (s x) ⦄ := by
  unfold verification_scalars_loop1
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end.val = 2 ^ nb ∧ 1 ≤ p.1.start.val ∧ p.1.start.val ≤ 2 ^ nb ∧
      p.2.val = (List.ofFn (s x)).take p.1.start.val)
  · rintro ⟨it, v⟩ ⟨he, hs1, hsle, hv⟩
    simp only at he hs1 hsle hv
    unfold verification_scalars_loop1.body
    step*
    · -- The range is exhausted: `start = 2^k`, and `s` has all `2^k` entries.
      have hst : it.start.val = 2 ^ nb := by
        split_ifs at o_post with h <;> simp_all; omega
      rw [hv, hst]; simp
    · -- `i` is the range's start, below `2^nb ≤ 2^31`: `31 - leading_zeros i = log₂ i` exists.
      rename_i ho
      have hi : i = it.start ∧ it.start.val < 2 ^ nb := by
        split_ifs at o_post with h <;> simp_all
      have hk31 : 2 ^ nb ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
      have hlz := leading_zeros_cast i (by rw [hi.1]; omega) (by rw [hi.1]; omega)
      subst i1_post i2_post
      rcases o1 with _ | z
      · simp only at o1_post; omega
      · rfl
    · rename_i ho
      have hi : i = it.start ∧ it.start.val < 2 ^ nb := by
        split_ifs at o_post with h <;> simp_all
      have hk31 : 2 ^ nb ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
      have hlz := leading_zeros_cast i (by rw [hi.1]; omega) (by rw [hi.1]; omega)
      have hlog : Nat.log 2 i.val < nb :=
        Nat.log_lt_of_lt_pow (by rw [hi.1]; omega) (by rw [hi.1]; omega)
      -- `lg_i = log₂ i`, below `nb ≤ 31`.
      have hlgi : lg_i.val = Nat.log 2 i.val := by
        subst_vars; simp_all; omega
      have hi4 : i4.val = Nat.log 2 i.val := by
        rw [i4_post, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hlgi]; simp; omega)]
        exact hlgi
      have hw : 32 ≤ UScalarTy.Usize.numBits := by
        simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega
      simp only [core.num.Usize.checked_shl, core.option.Option.and_then,
        verification_scalars.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
        show i4.val < UScalarTy.Usize.numBits by omega, ite_true]
      step*
      -- `lg_n - 1` exists: `nb ≥ 1`.
      rcases o3 with _ | o3
      · simp only at o3_post; omega
      simp only
      have ho3 : o3.val = nb - 1 := by simp only at o3_post; omega
      have hsub := Usize.checked_sub_bv_spec o3 lg_i
      have hlogle : 2 ^ Nat.log 2 i.val ≤ i.val := Nat.pow_log_le_self 2 (by rw [hi.1]; omega)
      have hloglt : i.val < 2 ^ (Nat.log 2 i.val + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hvlen : v.length = i.val := by
        rw [alloc.vec.Vec.length, hv, hi.1]; simp; omega
      step*
      · -- `(nb - 1) - lg_i` exists: `lg_i = log₂ i < nb`.
        rcases h : o3.checked_sub lg_i with _ | z <;> simp_all
        omega
      -- `i5 = (k - 1) - log₂ i` indexes `x²`; `k = 2^(log₂ i)` (the shift) is at most `i`.
      all_goals
        have hi5 : i5.val = nb - 1 - Nat.log 2 i.val := by
          rw [i5_post] at hsub; obtain ⟨_, h5, _⟩ := hsub; omega
        have hkv : k.val = 2 ^ Nat.log 2 i.val := by
          obtain rfl := Option.some.inj k_post
          show ((Usize.bv 1#usize) <<< i4.val).toNat = _
          rw [BitVec.toNat_shiftLeft, hi4]
          have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right two_pos
            (by rcases System.Platform.numBits_eq with h | h <;> omega)
          have : 2 ^ Nat.log 2 i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
          simp [Nat.shiftLeft_eq]
          exact Nat.mod_eq_of_lt (by omega)
      · -- `x²` has `k` entries.
        simp only [alloc.vec.Vec.length, hcsq, List.length_ofFn]; omega
      · omega
      · -- `i - 2^(log₂ i) < i`, the entries computed so far.
        have := Nat.one_le_two_pow (n := Nat.log 2 i.val); omega
      simp only [curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul, liftFun2]
      step*
      -- The range moves to `i + 1`; `s` gains `s_i = s_(i - 2^p)·x_(k-1-p)²`, `p = log₂ i`.
      have hst : iter1.start.val = i.val + 1 := by split_ifs at o_post with h <;> simp_all
      have hin : i.val < 2 ^ nb := by rw [hi.1]; exact hi.2
      have hend1 : iter1.end.val = it.end.val := by rw [o_post1]
      have hi1 : i.val = it.start.val := by rw [hi.1]
      refine ⟨by rw [hend1]; exact he, by omega, by omega, ?_, by omega⟩
      have hstep := s_two_pow_add x hlog (r := i.val - 2 ^ Nat.log 2 i.val) (by omega)
      have e : (⟨2 ^ Nat.log 2 i.val + (i.val - 2 ^ Nat.log 2 i.val), by omega⟩ : Fin (2 ^ nb)) =
          ⟨i.val, hin⟩ := Fin.ext (by simp; omega)
      rw [e] at hstep
      rw [s3_post, hst, hv, ← hi.1, List.take_succ_eq_append_getElem (by simp; omega)]
      congr 2
      subst s1_post u_lg_i_sq_post
      rw [List.getElem_ofFn, hstep]
      simp only [hv, ← hi.1, List.getElem_take, List.getElem_ofFn, hcsq]
      congr 2 <;> simp [i6_post, hkv, hi5]
  · exact ⟨hend, h1, hle, hs⟩

/-- `batch_invert` on the challenges: `(Π_j x_j)⁻¹`, and the spec's `batchInv` in place. -/
theorem batch_invert_eq {k : ℕ} (x : ScalarVec k) (sl : Slice Scalar) (hs : sl.val = List.ofFn x) :
    ∃ sl', curve25519_dalek.scalar.Scalar.batch_invert sl = ok ((∏ j, x j)⁻¹, sl') ∧
      sl'.val = List.ofFn (batchInv x) := by
  refine ⟨_, by
    simp only [curve25519_dalek.scalar.Scalar.batch_invert, hs, List.prod_ofFn]; rfl, ?_⟩
  simp only [Slice.from_val, List.map_ofFn]
  congr 1
  funext j
  by_cases hp : ∏ i, x i = 0
  · obtain ⟨j₀, -, hj₀⟩ := Finset.prod_eq_zero_iff.mp hp
    simp [hp, batchInv_of_eq_zero hj₀]
  · have hx : ∀ i, x i ≠ 0 := fun i hi => hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    simp [hp, batchInv_of_ne_zero hx]

/-- Entry `i` of a list squared up to `i`: still the original. -/
theorem getElem_take_append_drop {α : Type} {n : ℕ} (f g : Fin n → α) (i : ℕ) (hi : i < n)
    (h : i < ((List.ofFn f).take i ++ (List.ofFn g).drop i).length) :
    ((List.ofFn f).take i ++ (List.ofFn g).drop i)[i] = g ⟨i, hi⟩ := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.getElem_drop, List.getElem_ofFn, List.length_take, List.length_ofFn]
  congr 1; ext; simp; omega

/-- Setting entry `i` to its new value moves the boundary by one. -/
theorem set_take_append_drop {α : Type} {n : ℕ} (f g : Fin n → α) (i : ℕ) (hi : i < n) :
    ((List.ofFn f).take i ++ (List.ofFn g).drop i).set i (f ⟨i, hi⟩) =
      (List.ofFn f).take (i + 1) ++ (List.ofFn g).drop (i + 1) := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_append, List.length_take, List.length_ofFn,
    List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

open range_proof.inner_product.InnerProductProof in
/-- `verification_scalars`' first loop squares the challenges and their inverses in place. -/
theorem loop0_spec {nb : ℕ} (a b : ScalarVec nb) (lg_n : Std.Usize) (hlg : lg_n.val = nb)
    (iter : core.ops.range.Range Std.Usize) (hend : iter.end = lg_n)
    (hle : iter.start.val ≤ nb) (c ci : alloc.vec.Vec Scalar)
    (hc : c.val =
      (List.ofFn fun j => a j ^ 2).take iter.start.val ++ (List.ofFn a).drop iter.start.val)
    (hci : ci.val =
      (List.ofFn fun j => b j ^ 2).take iter.start.val ++ (List.ofFn b).drop iter.start.val) :
    verification_scalars_loop0 iter c ci ⦃ fun r =>
      r.1.val = List.ofFn (fun j => a j ^ 2) ∧ r.2.val = List.ofFn (fun j => b j ^ 2) ⦄ := by
  unfold verification_scalars_loop0
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = lg_n ∧ p.1.start.val ≤ nb ∧
      p.2.1.val =
        (List.ofFn fun j => a j ^ 2).take p.1.start.val ++ (List.ofFn a).drop p.1.start.val ∧
      p.2.2.val =
        (List.ofFn fun j => b j ^ 2).take p.1.start.val ++ (List.ofFn b).drop p.1.start.val)
  · rintro ⟨it, v, w⟩ ⟨he, hsle, hv, hw⟩
    simp only at he hsle hv hw
    have hvlen : v.length = nb := by
      rw [alloc.vec.Vec.length, hv]; simp; omega
    have hwlen : w.length = nb := by
      rw [alloc.vec.Vec.length, hw]; simp; omega
    unfold verification_scalars_loop0.body
    simp only [curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul, liftFun2]
    have hend' : it.end.val = nb := by rw [he]; exact hlg
    step*
    · -- The range is exhausted: `start = k`, every entry is squared.
      have hst : it.start.val = nb := by split_ifs at o_post with h <;> simp_all; omega
      rw [hv, hw, hst]; simp
    all_goals
      rename_i ho
      have hi : i = it.start ∧ it.start.val < nb := by
        split_ifs at o_post with h <;> simp_all
      have hi1 : i.val = it.start.val := by rw [hi.1]
    any_goals omega
    -- Entry `i` is squared in both vectors; the range moves to `i + 1`.
    have hst : iter1.start.val = i.val + 1 := by split_ifs at o_post with h <;> simp_all
    have hend1 : iter1.end.val = it.end.val := by rw [o_post1]
    have hend2 : iter1.end = lg_n := by rw [o_post1]; exact he
    subst s_post s2_post index_mut_back_post index_mut_back1_post
    refine ⟨hend2, by omega, ?_, ?_, by omega⟩
    · simp only [alloc.vec.Vec.set_val_eq, hst, hv, hi1]
      rw [getElem_take_append_drop _ _ _ hi.2, ← sq,
        set_take_append_drop (fun j => a j ^ 2) a _ hi.2]
    · simp only [alloc.vec.Vec.set_val_eq, hst, hw, hi1]
      rw [getElem_take_append_drop _ _ _ hi.2, ← sq,
        set_take_append_drop (fun j => b j ^ 2) b _ hi.2]
  · exact ⟨hend, hle, hc, hci⟩

open range_proof.inner_product.InnerProductProof in
/-- After a rejected round, `challenges`' loop skips the rest: the error, the transcript as is. -/
theorem challenges_loop_err (sL sR : Slice curve25519_dalek.ristretto.CompressedRistretto)
    (n : ℕ) : ∀ (i : ℕ) (j : ℕ) (t : merlin.transcript.Transcript)
    (e : range_proof.errors.RangeProofVerificationError), sL.length - i = n →
    challenges_loop ⟨⟨sL, i⟩, ⟨sR, j⟩⟩ t (.Err e) = ok (.Err e, t) := by
  induction n with
  | zero =>
    intro i j t e h
    rw [challenges_loop, loop]; dsimp only; rw [challenges_loop.body]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next]
    have : ¬ i < sL.val.length := by simp only [Slice.length] at h; omega
    simp [this]
  | succ n ih =>
    intro i j t e h
    rw [challenges_loop, loop]; dsimp only; rw [challenges_loop.body]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next]
    have hi : i < sL.val.length := by simp only [Slice.length] at h; omega
    by_cases hj : j < sR.val.length
    · simp [hi, hj]
      exact ih (i + 1) (j + 1) t e (by simp only [Slice.length] at h ⊢; omega)
    · simp [hi, hj]

/-- `challengeX` on the points' encodings, which the transcript absorbs. -/
noncomputable def challengeXc (t : State) (L R : CompressedPoint) : Scalar × State :=
  challengeScalar (appendPoint (appendPoint t b!"L" L) b!"R" R) b!"u"

/-- `roundChallenges` on the points' encodings. -/
noncomputable def roundChallengesC {k : ℕ} (t : State) (L R : Fin k → CompressedPoint) :
    ScalarVec k × State :=
  match k, L, R with
  | 0, _, _ => (![], t)
  | _ + 1, L, R =>
    let (x, t) := challengeXc t (L 0) (R 0)
    let (xs, t) := roundChallengesC t (Fin.tail L) (Fin.tail R)
    (Fin.cons x xs, t)

/-- `roundGuard` on the points' encodings. -/
def roundGuardC {k : ℕ} (L R : Fin k → CompressedPoint) : Prop :=
  ∀ j, ¬ isIdentity (L j) ∧ ¬ isIdentity (R j)

/-- The round challenges depend on the points through their encodings. -/
theorem roundChallenges_compress {k : ℕ} (t : State) (L R : PointVec k) :
    roundChallenges t L R =
      roundChallengesC t (fun i => compress (L i)) (fun i => compress (R i)) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [roundChallenges, roundChallengesC]
    rw [ih]
    rfl

/-- `roundGuard` on the encodings. -/
theorem roundGuard_compress {k : ℕ} (π : InnerProduct.Proof k) :
    roundGuard π ↔ roundGuardC (fun i => compress (π.L i)) (fun i => compress (π.R i)) := by
  simp [roundGuard, roundGuardC, isIdentity_compress]

open range_proof.inner_product.InnerProductProof merlin.transcript.Transcript.Insts in
/-- One round, with `L` and `R` not the identity: `challengeXc`. -/
theorem round_challenge_ok (L R : CompressedPoint) (hL : ¬ isIdentity L)
    (hR : ¬ isIdentity R) (t : merlin.transcript.Transcript) :
    round_challenge L R t = ok (.Ok (challengeXc t L R).1, (challengeXc t L R).2) := by
  simp [round_challenge,
    Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
    Transcript.validateAndAppendPoint, hL, hR, Bridge.RangeProof.labels,
    core.result.Result.Insts.CoreOpsTry.branch, challengeXc]
  rfl

open range_proof.inner_product.InnerProductProof in
/-- With no identity `L_j`, `R_j`, `challenges`' loop draws the spec's challenges. -/
theorem challenges_loop_ok (m : ℕ) : ∀ (L R : Fin m → CompressedPoint)
    (sL sR : Slice curve25519_dalek.ristretto.CompressedRistretto) (j : ℕ)
    (t : merlin.transcript.Transcript) (acc : alloc.vec.Vec Scalar),
    sL.val.drop j = List.ofFn L → sR.val.drop j = List.ofFn R →
    acc.val.length + m ≤ Usize.max → roundGuardC L R →
    ∃ v, challenges_loop ⟨⟨sL, j⟩, ⟨sR, j⟩⟩ t (.Ok acc) =
        ok (.Ok v, (roundChallengesC t L R).2) ∧
      v.val = acc.val ++ List.ofFn (roundChallengesC t L R).1 := by
  induction m with
  | zero =>
    intro L R sL sR j t acc hL hR _ _
    have hj : ¬ j < sL.val.length := by
      have := congrArg List.length hL; simp at this; omega
    refine ⟨acc, ?_, by simp [roundChallengesC]⟩
    rw [challenges_loop, loop]; dsimp only; rw [challenges_loop.body]
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next, hj, roundChallengesC]
  | succ m ih =>
    intro L R sL sR j t acc hL hR hacc hg
    -- Round `j`'s points are `L 0`, `R 0`; the rest is `L`, `R`'s tails.
    have hjL : j < sL.val.length := by have := congrArg List.length hL; simp at this; omega
    have hjR : j < sR.val.length := by have := congrArg List.length hR; simp at this; omega
    rw [List.drop_eq_getElem_cons hjL, List.ofFn_succ] at hL
    rw [List.drop_eq_getElem_cons hjR, List.ofFn_succ] at hR
    obtain ⟨hL0, hLt⟩ := List.cons.inj hL
    obtain ⟨hR0, hRt⟩ := List.cons.inj hR
    have hL0' : ∀ h, sL[j]'h = L 0 := fun h => (Slice.getElem_Nat_eq sL j h).trans hL0
    have hR0' : ∀ h, sR[j]'h = R 0 := fun h => (Slice.getElem_Nat_eq sR j h).trans hR0
    rw [challenges_loop, loop]; dsimp only; rw [challenges_loop.body]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next, Slice.len_val, hjL, hjR,
      _root_.dite_true]
    erw [hL0', hR0']
    simp [round_challenge_ok _ _ (hg 0).1 (hg 0).2]
    -- Push `x_j`, then the remaining rounds are `L`, `R`'s tails (induction).
    obtain ⟨acc', hpush, hacc'⟩ : ∃ acc', acc.push (challengeXc t (L 0) (R 0)).1 = ok acc' ∧
        acc'.val = acc.val ++ [(challengeXc t (L 0) (R 0)).1] := by
      simp [alloc.vec.Vec.push]
      split_ifs with h
      · exact ⟨_, rfl, by simp⟩
      · simp at h; omega
    obtain ⟨v, hv, hvv⟩ := ih (Fin.tail L) (Fin.tail R) sL sR (j + 1) (challengeXc t (L 0) (R 0)).2
      acc' hLt hRt (by rw [hacc']; simp; omega) (fun i => hg i.succ)
    refine ⟨v, ?_, ?_⟩
    · rw [hpush, bind_ok, show (roundChallengesC t L R).2 =
          (roundChallengesC (challengeXc t (L 0) (R 0)).2 (Fin.tail L) (Fin.tail R)).2 by
        simp [roundChallengesC]]
      exact hv
    · rw [hvv, hacc']; simp [roundChallengesC]

open range_proof.inner_product.InnerProductProof merlin.transcript.Transcript.Insts in
/-- One round, with `L` or `R` the identity: an error. -/
theorem round_challenge_err (L R : CompressedPoint) (h : isIdentity L ∨ isIdentity R)
    (t : merlin.transcript.Transcript) :
    ∃ e t', round_challenge L R t = ok (.Err e, t') := by
  by_cases hL : isIdentity L <;>
  simp [round_challenge,
    Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
    Transcript.validateAndAppendPoint, hL, h.resolve_left,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    range_proof.errors.RangeProofVerificationError.Insts.CoreConvertFromTranscriptError.from]

open range_proof.inner_product.InnerProductProof in
/-- With an identity `L_j` or `R_j`, `challenges`' loop returns an error. -/
theorem challenges_loop_fail (m : ℕ) : ∀ (L R : Fin m → CompressedPoint)
    (sL sR : Slice curve25519_dalek.ristretto.CompressedRistretto) (j : ℕ)
    (t : merlin.transcript.Transcript) (acc : alloc.vec.Vec Scalar),
    sL.val.drop j = List.ofFn L → sR.val.drop j = List.ofFn R →
    acc.val.length + m ≤ Usize.max → ¬ roundGuardC L R →
    ∃ e t', challenges_loop ⟨⟨sL, j⟩, ⟨sR, j⟩⟩ t (.Ok acc) = ok (.Err e, t') := by
  induction m with
  | zero => intro L R sL sR j t acc _ _ _ hg; exact absurd (fun i => i.elim0) hg
  | succ m ih =>
    intro L R sL sR j t acc hL hR hacc hg
    have hjL : j < sL.val.length := by have := congrArg List.length hL; simp at this; omega
    have hjR : j < sR.val.length := by have := congrArg List.length hR; simp at this; omega
    rw [List.drop_eq_getElem_cons hjL, List.ofFn_succ] at hL
    rw [List.drop_eq_getElem_cons hjR, List.ofFn_succ] at hR
    obtain ⟨hL0, hLt⟩ := List.cons.inj hL
    obtain ⟨hR0, hRt⟩ := List.cons.inj hR
    have hL0' : ∀ h, sL[j]'h = L 0 := fun h => (Slice.getElem_Nat_eq sL j h).trans hL0
    have hR0' : ∀ h, sR[j]'h = R 0 := fun h => (Slice.getElem_Nat_eq sR j h).trans hR0
    rw [challenges_loop, loop]; dsimp only; rw [challenges_loop.body]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next, Slice.len_val, hjL, hjR, _root_.dite_true]
    erw [hL0', hR0']
    by_cases h0 : isIdentity (L 0) ∨ isIdentity (R 0)
    · -- Round `j` fails; the loop then skips the rest.
      obtain ⟨e, t', hr⟩ := round_challenge_err _ _ h0 t
      refine ⟨e, t', ?_⟩
      simp [hr]
      exact challenges_loop_err sL sR _ (j + 1) (j + 1) t' e rfl
    · -- Round `j` passes: a later round fails (induction).
      simp only [not_or] at h0
      have hg' : ¬ roundGuardC (Fin.tail L) (Fin.tail R) := fun h =>
        hg fun i => Fin.cases ⟨h0.1, h0.2⟩ (fun i => h i) i
      simp [round_challenge_ok _ _ h0.1 h0.2]
      obtain ⟨acc', hpush, hacc'⟩ : ∃ acc', acc.push (challengeXc t (L 0) (R 0)).1 = ok acc' ∧
          acc'.val = acc.val ++ [(challengeXc t (L 0) (R 0)).1] := by
        simp [alloc.vec.Vec.push]
        split_ifs with h
        · exact ⟨_, rfl, by simp⟩
        · simp at h; omega
      obtain ⟨e, t', he⟩ := ih (Fin.tail L) (Fin.tail R) sL sR (j + 1) _ acc' hLt hRt
        (by rw [hacc']; simp; omega) hg'
      exact ⟨e, t', by rw [hpush, bind_ok]; exact he⟩

open range_proof.inner_product.InnerProductProof in
/-- `challenges`: the spec's round challenges when no `L_j`, `R_j` is the identity
    (`roundGuard`), an error otherwise. -/
theorem challenges_eq {k : ℕ} (ipp : range_proof.inner_product.InnerProductProof)
    (L R : Fin k → CompressedPoint) (hL : ipp.L_vec.val = List.ofFn L)
    (hR : ipp.R_vec.val = List.ofFn R) (hk : k ≤ Usize.max)
    (t : merlin.transcript.Transcript) :
    (roundGuardC L R → ∃ v, range_proof.inner_product.InnerProductProof.challenges ipp t =
        ok (.Ok v, (roundChallengesC t L R).2) ∧
      v.val = List.ofFn (roundChallengesC t L R).1) ∧
    (¬ roundGuardC L R →
      ∃ e t', range_proof.inner_product.InnerProductProof.challenges ipp t = ok (.Err e, t')) := by
  simp only [range_proof.inner_product.InnerProductProof.challenges, core.slice.Slice.iter,
    alloc.vec.Vec.deref,
    core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
  have hw : (alloc.vec.Vec.with_capacity Scalar ipp.L_vec.len).val = [] := rfl
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨v, hv, hvv⟩ := challenges_loop_ok k L R
      (Slice.from ipp.L_vec.val ipp.L_vec.property)
      (Slice.from ipp.R_vec.val ipp.R_vec.property) 0 t _ (by simpa using hL) (by simpa using hR)
      (by rw [hw]; simpa using hk) hg
    exact ⟨v, hv, by rw [hvv, hw]; simp⟩
  · exact challenges_loop_fail k L R (Slice.from ipp.L_vec.val ipp.L_vec.property)
      (Slice.from ipp.R_vec.val ipp.R_vec.property) 0 t _ (by simpa using hL) (by simpa using hR)
      (by rw [hw]; simpa using hk) hg

/-- A computation meeting a postcondition returns: the `ok` value meets it. -/
theorem spec_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all [WP.spec_ok, WP.spec_vis]

/-- Cloning scalars (`Clone` is the identity) returns them. -/
theorem clone_scalars (l : List Scalar) :
    List.clone curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp_all [List.clone, List.mapM_with_length, pure,
      curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone]

open range_proof.inner_product.InnerProductProof in
/-- `verification_scalars` for `n = 2^k`, `0 < k < 32`, on the encodings `L`, `R`: the squared
    challenges, their squared batch inverses and `s`, under `roundGuardC`; an error otherwise. -/
theorem verification_scalars_eqC {k : ℕ} (hk0 : 0 < k) (hk : k < 32)
    (ipp : range_proof.inner_product.InnerProductProof) (L R : Fin k → CompressedPoint)
    (hL : ipp.L_vec.val = List.ofFn L) (hR : ipp.R_vec.val = List.ofFn R)
    (n : Std.Usize) (hn : n.val = 2 ^ k) (t : merlin.transcript.Transcript) :
    let x := (roundChallengesC (innerProductSep t (2 ^ k)) L R).1
    (roundGuardC L R → ∃ a b c, verification_scalars ipp n t =
        ok (.Ok (a, b, c), (roundChallengesC (innerProductSep t (2 ^ k)) L R).2) ∧
      a.val = List.ofFn (fun j => x j ^ 2) ∧ b.val = List.ofFn (fun j => batchInv x j ^ 2) ∧
      c.val = List.ofFn (s x)) ∧
    (¬ roundGuardC L R → ∃ e t', verification_scalars ipp n t = ok (.Err e, t')) := by
  intro x
  have hLlen : ipp.L_vec.len.val = k := by simp [alloc.vec.Vec.len, hL]
  have hRlen : ipp.R_vec.len.val = k := by simp [alloc.vec.Vec.len, hR]
  -- The size checks pass: `|L| = |R| = k`, `0 < k < 32`, `n = 1 << k`.
  have heq : ipp.L_vec.len = ipp.R_vec.len := by
    apply UScalar.eq_of_val_eq; rw [hLlen, hRlen]
  have h0 : ipp.R_vec.len ≠ 0#usize := fun h => by rw [h] at hRlen; simp at hRlen; omega
  have h32 : ¬ ipp.R_vec.len ≥ 32#usize := by intro h; scalar_tac
  have hc : (UScalar.cast UScalarTy.U32 ipp.R_vec.len).val = k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hRlen]; simp; omega)]; exact hRlen
  unfold verification_scalars
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, h0, h32]
  have hshl : core.num.Usize.checked_shl 1#usize (UScalar.cast UScalarTy.U32 ipp.R_vec.len) =
      ok (some n) := by
    have hw : 32 ≤ UScalarTy.Usize.numBits := by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega
    simp only [core.num.Usize.checked_shl, hc, show k < UScalarTy.Usize.numBits by omega, ite_true]
    congr 2
    apply UScalar.eq_of_val_eq
    show ((Usize.bv 1#usize) <<< k).toNat = n.val
    have h32' : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right two_pos
      (by rcases System.Platform.numBits_eq with h | h <;> omega)
    have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [BitVec.toNat_shiftLeft, hn]
    simp [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h2k : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu : (UScalar.cast UScalarTy.U64 n).val = 2 ^ k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hn]; simp; omega)]; exact hn
  simp only [lift, hshl, bind_ok, core.option.Option.unwrap, Result.ofOption, bne_self_eq_false,
    Bool.false_eq_true, ite_false, TranscriptProtocol.inner_product_proof_domain_separator, hu]
  have hkmax : k ≤ Usize.max := by scalar_tac
  have hce := challenges_eq ipp L R hL hR hkmax (innerProductSep t (2 ^ k))
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨v, hv, hvv⟩ := hce.1 hg
    simp only [hv, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    simp [alloc.vec.CloneVec.clone, alloc.vec.Vec.deref_mut, Slice.clone, clone_scalars]
    -- The batch inverses, then the squares, then `s` from `s₀ = (Π_j x_j)⁻¹`.
    have hvx : v.val = List.ofFn x := hvv
    obtain ⟨sl', hb, hsl'⟩ := batch_invert_eq x v.slice hvx
    simp only [hb, bind_ok]
    have hlg : (Usize.ofNatCore (ipp.R_vec.val.length) (by scalar_tac)).val = k := by
      simp [hR]
    obtain ⟨⟨a, b⟩, h0eq, ha, hb'⟩ := spec_exists (loop0_spec x (batchInv x) _ hlg
      ⟨0#usize, Usize.ofNatCore (ipp.R_vec.val.length) (by scalar_tac)⟩ rfl (by simp) v
      ⟨sl'⟩ (by simpa using hvx)
      (by simp; exact hsl'))
    simp only at ha hb'
    obtain ⟨s3, hpush, hs3⟩ : ∃ s3,
        (alloc.vec.Vec.with_capacity Scalar n).push (∏ j, x j)⁻¹ = ok s3 ∧
          s3.val = [(∏ j, x j)⁻¹] := by
      simp only [alloc.vec.Vec.push, alloc.vec.Vec.with_capacity]
      split_ifs with h
      · exact ⟨_, rfl, by simp⟩
      · exfalso; apply h; simp [alloc.vec.Vec.new]; scalar_tac
    obtain ⟨c, h1eq, hc⟩ := spec_exists (loop1_spec hk0 hk x _ hlg a ha ⟨1#usize, n⟩ hn (by simp)
      (by simp) s3 (by
        rw [hs3]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp at h1; subst h1
        simp only [List.getElem_singleton, List.getElem_take, List.getElem_ofFn]
        exact (s_zero x).symm))
    refine ⟨a, b, c, ?_, ha, hb', hc⟩
    simp [h0eq, hpush, h1eq]
  · obtain ⟨e, t', he⟩ := hce.2 hg
    simp [he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open range_proof.inner_product.InnerProductProof in
/-- `verification_scalars_eqC` on points: the spec's challenges, under `roundGuard`. -/
theorem verification_scalars_eq {k : ℕ} (hk0 : 0 < k) (hk : k < 32)
    (ipp : range_proof.inner_product.InnerProductProof) (π : InnerProduct.Proof k)
    (hL : ipp.L_vec.val = List.ofFn fun j => compress (π.L j))
    (hR : ipp.R_vec.val = List.ofFn fun j => compress (π.R j))
    (n : Std.Usize) (hn : n.val = 2 ^ k) (t : merlin.transcript.Transcript) :
    (roundGuard π → ∃ a b c, verification_scalars ipp n t =
        ok (.Ok (a, b, c), (roundChallenges (innerProductSep t (2 ^ k)) π.L π.R).2) ∧
      a.val = List.ofFn (fun j => InnerProduct.challenges t π j ^ 2) ∧
      b.val = List.ofFn (fun j => batchInv (InnerProduct.challenges t π) j ^ 2) ∧
      c.val = List.ofFn (s (InnerProduct.challenges t π))) ∧
    (¬ roundGuard π → ∃ e t', verification_scalars ipp n t = ok (.Err e, t')) := by
  have h := verification_scalars_eqC hk0 hk ipp _ _ hL hR n hn t
  simp only [InnerProduct.challenges, roundChallenges_compress, roundGuard_compress]
  exact h

open range_proof.inner_product.InnerProductProof in
/-- `verification_scalars` rejects unless `|L| = |R| = lg_n`, `0 < lg_n < 32` and `n = 2^lg_n`. -/
theorem verification_scalars_bad (ipp : range_proof.inner_product.InnerProductProof)
    (n : Std.Usize) (t : merlin.transcript.Transcript)
    (h : ¬ (ipp.L_vec.val.length = ipp.R_vec.val.length ∧ 0 < ipp.R_vec.val.length ∧
      ipp.R_vec.val.length < 32 ∧ n.val = 2 ^ ipp.R_vec.val.length)) :
    ∃ e t', verification_scalars ipp n t = ok (.Err e, t') := by
  unfold verification_scalars
  by_cases heq : ipp.L_vec.len = ipp.R_vec.len
  swap
  · simp [heq]
  have hlen : ipp.L_vec.val.length = ipp.R_vec.val.length := by
    have := congrArg UScalar.val heq; simpa [alloc.vec.Vec.len] using this
  by_cases h0 : ipp.R_vec.len = 0#usize
  · simp [heq, h0]
  have h0' : 0 < ipp.R_vec.val.length := by
    have : ipp.R_vec.len.val ≠ 0 := fun h' => h0 (UScalar.eq_of_val_eq (by simpa using h'))
    simpa [alloc.vec.Vec.len] using Nat.pos_of_ne_zero this
  by_cases h32 : ipp.R_vec.len ≥ 32#usize
  · simp [heq, h0, h32]
  have h32' : ipp.R_vec.val.length < 32 := by
    have : ipp.R_vec.len.val < 32 := by scalar_tac
    simpa [alloc.vec.Vec.len] using this
  have hn : n.val ≠ 2 ^ ipp.R_vec.val.length := fun hn => h ⟨hlen, h0', h32', hn⟩
  set k := ipp.R_vec.val.length with hk
  have hRlen : ipp.R_vec.len.val = k := by simp [alloc.vec.Vec.len, hk]
  have hc : (UScalar.cast UScalarTy.U32 ipp.R_vec.len).val = k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hRlen]; simp; omega)]; exact hRlen
  -- `1 << lg_n` is `2^lg_n`, not `n`.
  have hw : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega
  have h2k : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h32'
  have h32'' : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right two_pos
    (by rcases System.Platform.numBits_eq with h | h <;> omega)
  obtain ⟨p, hp, hpv⟩ : ∃ p : Std.Usize,
      core.num.Usize.checked_shl 1#usize (UScalar.cast UScalarTy.U32 ipp.R_vec.len) =
        ok (some p) ∧ p.val = 2 ^ k := by
    simp only [core.num.Usize.checked_shl, hc, show k < UScalarTy.Usize.numBits by omega,
      ite_true]
    refine ⟨_, rfl, ?_⟩
    show ((Usize.bv 1#usize) <<< k).toNat = 2 ^ k
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hnp : n ≠ p := fun h' => hn (by rw [h', hpv])
  have hnp' : ¬ n.val = p.val := by simpa using hnp
  simp [heq, h0, h32, lift, hp, core.option.Option.unwrap, Result.ofOption, hnp']

end ZkSdk.Bridge.InnerProduct
