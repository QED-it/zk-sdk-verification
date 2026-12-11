/-
`Spec/Sigma/PercentageWithCap.lean` - A2.7, the percentage-with-cap proof.
Target: `Sigma` (`targets.toml`).

Statement: the commitment `C_fee` holds the cap `m`, or the commitments `C_delta` and
`C_claimed` hold the same amount `x`. The instance is `X = [C_fee, C_delta, C_claimed]` and the
cap `m`, a `u64`. The proof is for `R_0 ∨ R_1`:
- `R_0`, the max branch: witness `r_max`, constraint `r_max·H = D` where `D = C_fee - m·G`, i.e.
  `C_fee = commit(m, r_max)`;
- `R_1`, the equality branch: witness `[x, r_delta, r_claimed]`, constraints
  `[x·G + r_delta·H, x·G + r_claimed·H] = [C_delta, C_claimed]`, i.e. `C_delta` and `C_claimed`
  commit to the same `x`.
Why: the caller forms `C_delta = 10000·C_fee - bp·C_amount`, with `bp` the fee rate in basis
points, so `C_delta` commits to `x = 10000·fee - bp·amount`. Range proofs outside this proof
then bound `x`, the fee and the amount, so that `0 ≤ x < 10000` holds over the integers, i.e.
`fee = ⌈bp·amount / 10000⌉` under `R_1`; under `R_0`, `fee = m`.

OR composition of the two branches, interactive. Write branch `i`'s constraints
`lhs_i(s_i) = rhs_i` as in `Protocol.lean`, with `s_i` its witness. Let `j` be the branch the
prover holds a witness of; the other, `1 - j`, is simulated:
1. The prover commits to branch `j`: it draws nonces `y_j` and sets `Y_j = lhs_j(y_j)`. It
   simulates branch `1 - j`: it draws a challenge `c_{1-j}` and responses `z_{1-j}`, and sets
   `Y_{1-j} = lhs_{1-j}(z_{1-j}) - c_{1-j}·rhs_{1-j}`, which passes that branch's checks. It
   sends `Y_0` and `Y_1`.
2. The verifier draws a challenge `c ∈ Scalar` uniformly at random and sends it.
3. The prover sets `c_j = c - c_{1-j}` and answers branch `j`: `z_j = c_j·s_j + y_j`. It sends
   `z_0`, `z_1` and `c_0 = c_max`, the max branch's challenge.
4. The verifier sets `c_1 = c_eq = c - c_max`, the equality branch's challenge, and checks:
   - `c_max·(C_fee - m·G) + Y_max = z_max·H`;
   - `z_x·G + z_delta·H = c_eq·C_delta + Y_delta`;
   - `z_x·G + z_claimed·H = c_eq·C_claimed + Y_claimed`.
A simulated branch passes its checks for any instance, and the honest one by its witness, so
an honest proof passes both. The prover is defined once per choice of `j`, on one `Witness`
for both and its own randomness: `proveMax` (`RandMax`) when it holds `r_max` (`j = 0`),
`proveEqual` (`RandEqual`) when it holds `[x, r_delta, r_claimed]` (`j = 1`); `prove` selects
one.

Batching, as in `Protocol.lean`: step 4 is replaced by one check. Let `E ∈ Point³` be the
three checks as differences (`checks`), so that they are `Eᵢ = 0`:
- `E_0 = c_max·(C_fee - m·G) + Y_max - z_max·H`;
- `E_1 = z_x·G + z_delta·H - (c_eq·C_delta + Y_delta)`;
- `E_2 = z_x·G + z_claimed·H - (c_eq·C_claimed + Y_claimed)`.
The verifier draws a second challenge `w ∈ Scalar` uniformly at random and checks
`E_0 + w·E_1 + w²·E_2 = 0`. The signs are the sdk's: `E_1` and `E_2` are
`lhs(z) - (c·rhs + Y)` as in `Protocol.lean`, `E_0` its negation.

Non-interactive (Fiat-Shamir), as in `Protocol.lean`: the challenges are drawn from a
transcript instead of by the verifier.
1. The transcript absorbs the instance: `C_fee`, `C_delta`, `C_claimed` (`context`), then `m`
   as a `u64`; then the domain separator.
2. It absorbs the commitments `Y_max`, `Y_delta`, `Y_claimed`, each under its label.
3. The challenge `c` is drawn from it.
4. It absorbs `z_max`, `c_max`, `z_x`, `z_delta`, `z_claimed`, each under its label.
5. The challenge `w` is drawn from it.

Reference: Krenn-Orru, "Proposal: Sigma-protocols" (ZKProof), section 4.2, "Composition of
Sigma-Protocols", OR composition, with `R_0` the max branch and `R_1` the equality branch
(https://docs.zkproof.org/pages/standards/accepted-workshop4/proposal-sigma.pdf).
The proof itself is specified, interactive and unbatched, in Agave's "Percentage With Cap
Argument", section 3, the specification the sdk's module doc cites (its `master` link is dead;
pinned here):
https://github.com/anza-xyz/agave/blob/beeaffacfd/docs/src/runtime/zk-docs/percentage_with_cap.pdf

A2.7 against the spec verifier `verify`:
- correctness: the sdk's `PercentageWithCapProof::verify` is equivalent to the spec's `verify`
  (`verify_eq_verify`, `Bridge/Sigma/PercentageWithCap.lean`); `batch_correct` relates its
  batched check to the three checks: a wrong proof passes it for at most two `w`, a right one
  for every `w` (`batch_complete`);
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 3/ℓ` (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.Pedersen

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.PercentageWithCap

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.Transcript ZkSdk.Sigma

/-- The prover's witness, one for both branches: `r_max` for `R_0`, `[x, r_delta, r_claimed]`
    for `R_1`. The prover holds one branch's witness; the other's fields are ignored. -/
structure Witness where
  r_max : Scalar
  x : Scalar
  r_delta : Scalar
  r_claimed : Scalar

/-- A proof, in the sdk's field order: the max branch's `Y_max`, `z_max` and `c_max`, then the
    equality branch's `Y_delta`, `Y_claimed`, `z_x`, `z_delta` and `z_claimed`. -/
structure Proof where
  Y_max : Point
  z_max : Scalar
  c_max : Scalar
  Y_delta : Point
  Y_claimed : Point
  z_x : Scalar
  z_delta : Scalar
  z_claimed : Scalar

/-! ### Relation -/

/-- `R_0`, the max branch: `C_fee` commits to the cap `m` with the witness's opening `r_max`.
    `m` is a `u64`, so a `Fin 2⁶⁴`; here it is cast to `Scalar`, the sdk's `Scalar::from`, which
    keeps its value as `m < 2⁶⁴ < ℓ`. -/
def IsMax (X : PointVec 3) (m : Fin (2 ^ 64)) (s : Witness) : Prop :=
  X 0 = commit (m.val : Scalar) s.r_max

/-- `R_1`, the equality branch: `C_delta` and `C_claimed` commit to the witness's `x`, with
    openings `r_delta` and `r_claimed`. -/
def IsEqual (X : PointVec 3) (s : Witness) : Prop :=
  X 1 = commit s.x s.r_delta ∧ X 2 = commit s.x s.r_claimed

/-! ### Instance absorption -/

/-- The commitments as the sdk's `hash_context_into_transcript` absorbs them: `C_fee`, `C_delta`,
    `C_claimed`, each as one message. The cap follows in `challengeC`. -/
def context : Context 3 where
  entries := [(b!"percentage-commitment", [0]), (b!"delta-commitment", [1]),
    (b!"claimed-commitment", [2])]

/-! ### Transcript -/

/-- The challenge `c`, and the transcript after it. -/
def challengeC (t : State) (X : PointVec 3) (m : Fin (2 ^ 64))
    (Y_max Y_delta Y_claimed : Point) :
    Scalar × State :=
  -- Absorb the instance: the three commitments (`context`), then the cap.
  let t := absorbContext context X t
  let t := absorbU64 t b!"max-value" m.val
  -- Absorb the domain separator.
  let t := appendDomSep t percentageWithCap
  -- Absorb the commitments.
  let t := appendPoint t b!"Y_max_proof" (compress Y_max)
  let t := appendPoint t b!"Y_delta" (compress Y_delta)
  let t := appendPoint t b!"Y_claimed" (compress Y_claimed)
  -- Draw the challenge `c`.
  challengeScalar t b!"c"

/-- The challenges `c` and `w`, and the transcript after them. -/
def challengeCAndW (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (π : Proof) :
    Scalar × Scalar × State :=
  -- Absorb the instance, the cap, the domain separator and the commitments, and draw `c`.
  let (c, t) := challengeC t X m π.Y_max π.Y_delta π.Y_claimed
  -- Absorb the responses and `c_max`.
  let t := appendScalar t b!"z_max" π.z_max
  let t := appendScalar t b!"c_max_proof" π.c_max
  let t := appendScalar t b!"z_x" π.z_x
  let t := appendScalar t b!"z_delta_real" π.z_delta
  let t := appendScalar t b!"z_claimed" π.z_claimed
  -- Draw the challenge `w`.
  (c, challengeScalar t b!"w")

/-! ### Prover and verifier -/

/-- The three checks `Eᵢ = 0` at the branch challenges `c_max` and `c_eq`. Their signs are the
    sdk's: `E_1` and `E_2` are `lhs(z) - (c·rhs + Y)` as in `Protocol.lean`, `E_0` its
    negation. -/
def checks (X : PointVec 3) (m : Fin (2 ^ 64)) (π : Proof) (c_eq : Scalar) : PointVec 3 :=
  ![π.c_max • (X 0 - (m.val : Scalar) • G) + π.Y_max - π.z_max • H,
    π.z_x • G + π.z_delta • H - (c_eq • X 1 + π.Y_delta),
    π.z_x • G + π.z_claimed • H - (c_eq • X 2 + π.Y_claimed)]

/-- The prover's randomness for `j = 0`:
    - to commit to `R_0`: the nonce `y_max`;
    - to simulate `R_1`: the challenge `c_eq` and the responses `z_x`, `z_delta`, `z_claimed`. -/
structure RandMax where
  y_max : Scalar
  c_eq : Scalar
  z_x : Scalar
  z_delta : Scalar
  z_claimed : Scalar

/-- The prover's randomness for `j = 1`:
    - to commit to `R_1`: the nonces `y_x`, `y_delta`, `y_claimed`;
    - to simulate `R_0`: the challenge `c_max` and the response `z_max`. -/
structure RandEqual where
  y_x : Scalar
  y_delta : Scalar
  y_claimed : Scalar
  c_max : Scalar
  z_max : Scalar

/-- The honest proof of `X` for `j = 0` (the sdk's `create_proof_percentage_above_max`), from
    the witness's `r_max` and the randomness `ρ`:
    1. commit to `Y_max = y_max·H` for `R_0`;
    2. simulate `R_1` at `c_eq`;
    3. draw `c`, and answer `z_max = c_max·r_max + y_max` at `c_max = c - c_eq`. -/
def proveMax (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (s : Witness) (ρ : RandMax) :
    Proof :=
  -- Commit to `y_max` for `R_0`.
  let Y_max := ρ.y_max • H
  -- Simulate `R_1`: solve its checks for `Y_delta` and `Y_claimed`.
  let Y_delta := ρ.z_x • G + ρ.z_delta • H - ρ.c_eq • X 1
  let Y_claimed := ρ.z_x • G + ρ.z_claimed • H - ρ.c_eq • X 2
  -- Split `c` into `c_max + c_eq`, and answer `R_0` at `c_max`.
  let c_max := (challengeC t X m Y_max Y_delta Y_claimed).1 - ρ.c_eq
  let z_max := c_max * s.r_max + ρ.y_max
  ⟨Y_max, z_max, c_max, Y_delta, Y_claimed, ρ.z_x, ρ.z_delta, ρ.z_claimed⟩

/-- The honest proof of `X` for `j = 1` (the sdk's `create_proof_percentage_below_max`), from
    the witness's `[x, r_delta, r_claimed]` and the randomness `ρ`:
    1. simulate `R_0` at `c_max`;
    2. commit to `Y_delta = y_x·G + y_delta·H` and `Y_claimed = y_x·G + y_claimed·H` for `R_1`;
    3. draw `c`, and answer `z = c_eq·[x, r_delta, r_claimed] + [y_x, y_delta, y_claimed]` at
       `c_eq = c - c_max`. -/
def proveEqual (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (s : Witness) (ρ : RandEqual) :
    Proof :=
  -- Simulate `R_0`: solve its check for `Y_max`.
  let Y_max := ρ.z_max • H - ρ.c_max • (X 0 - (m.val : Scalar) • G)
  -- Commit to the nonces for `R_1`.
  let Y_delta := ρ.y_x • G + ρ.y_delta • H
  let Y_claimed := ρ.y_x • G + ρ.y_claimed • H
  -- Split `c` into `c_max + c_eq`, and answer `R_1` at `c_eq`.
  let c_eq := (challengeC t X m Y_max Y_delta Y_claimed).1 - ρ.c_max
  let z_x := c_eq * s.x + ρ.y_x
  let z_delta := c_eq * s.r_delta + ρ.y_delta
  let z_claimed := c_eq * s.r_claimed + ρ.y_claimed
  ⟨Y_max, ρ.z_max, ρ.c_max, Y_delta, Y_claimed, z_x, z_delta, z_claimed⟩

/-- The honest proof of `X`:
    - `proveEqual` on `ρ.2` if `equal`, i.e. the prover holds `R_1`'s witness;
    - `proveMax` on `ρ.1` otherwise. -/
def prove (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equal : Bool) (s : Witness)
    (ρ : RandMax × RandEqual) : Proof :=
  if equal then proveEqual t X m s ρ.2 else proveMax t X m s ρ.1

/-- The input guard: none of `C_fee`, `C_delta`, `C_claimed` is the identity. -/
def inputGuard (X : PointVec 3) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0

/-- The commitment guard: none of `Y_max`, `Y_delta`, `Y_claimed` is the identity. -/
def commitmentGuard (π : Proof) : Prop := π.Y_max ≠ 0 ∧ π.Y_delta ≠ 0 ∧ π.Y_claimed ≠ 0

/-- A2.7, correctness: the percentage-with-cap verifier the sdk's
    `PercentageWithCapProof::verify` is proven equivalent to (`verify_eq_verify`,
    `Bridge/Sigma/PercentageWithCap.lean`). The input guard, the commitment guard, then the
    batched check at `c_eq = c - c_max`. -/
def verify (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (π : Proof) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧
    let (c, w, _) := challengeCAndW t X m π
    batch w (checks X m π (c - π.c_max)) = 0

/-! ### Uniform randomness -/

/-- The randomness is finite, five scalars per branch, so its draws can be counted. -/
instance : Fintype RandMax := Fintype.ofEquiv (Scalar × Scalar × Scalar × Scalar × Scalar)
  ⟨fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩, fun ρ => (ρ.y_max, ρ.c_eq, ρ.z_x, ρ.z_delta,
    ρ.z_claimed), fun _ => rfl, fun _ => rfl⟩

instance : Fintype RandEqual := Fintype.ofEquiv (Scalar × Scalar × Scalar × Scalar × Scalar)
  ⟨fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩, fun ρ => (ρ.y_x, ρ.y_delta, ρ.y_claimed, ρ.c_max,
    ρ.z_max), fun _ => rfl, fun _ => rfl⟩

/-- Every set of randomness is measurable. -/
instance : MeasurableSpace RandMax := ⊤

instance : MeasurableSpace RandEqual := ⊤

instance : MeasurableSingletonClass RandMax := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass RandEqual := ⟨fun _ => trivial⟩

/-- The randomness `ρ` drawn uniformly: the uniform distribution on its ten scalars. The sdk's
    `new` is assumed to draw from it, an idealization as for `uniformNonces`: its
    `random_nonces` and `Scalar::random` draw each scalar as 64 `OsRng` bytes mod `ℓ`, within
    `2^-260` of uniform (A1.8; trusted base, `docs/zk-sdk-scope.md`). -/
noncomputable def uniformRand : MeasureTheory.Measure (RandMax × RandEqual) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- `uniformRand` is a probability distribution, so the bounds on it are not vacuous. -/
instance uniformRand_isProbabilityMeasure : MeasureTheory.IsProbabilityMeasure uniformRand := by
  classical
  constructor
  rw [uniformRand, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp [Fintype.ofEquiv_card, ZMod.card, ell_prime.ne_zero])
    (ENNReal.natCast_ne_top _)

/-- A set on which `f : α → Scalar⁴` is injective has at most `ℓ⁴` elements. -/
theorem card_filter_le_ell_pow_four {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → Scalar × Scalar × Scalar × Scalar) (hf : ∀ a b, p a → p b → f a = f b → a = b) :
    (Finset.univ.filter p).card ≤ ell ^ 4 := by
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter p) (t := Finset.univ) f
      (fun _ _ => Finset.mem_univ _) fun a ha b hb => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha hb
    exact hf a b ha hb
  rw [Finset.card_univ] at this
  simpa [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using this

open Classical in
/-- The commitment guard fails for at most `3·ℓ⁹` of the `ℓ¹⁰` randomness draws. It depends only
    on the selected branch's five scalars, and fails iff one of `Y_max`, `Y_delta`, `Y_claimed`
    is zero, which fixes one of them given the other four: `≤ 3·ℓ⁴` of the `ℓ⁵`. -/
theorem card_not_commitmentGuard (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equal : Bool)
    (s : Witness) :
    (Finset.univ.filter fun ρ : RandMax × RandEqual =>
      ¬ commitmentGuard (prove t X m equal s ρ)).card ≤ 3 * ell ^ 9 := by
  cases equal
  · -- The guard depends only on `ρ.1`.
    simp only [prove, Bool.false_eq_true, ite_false]
    rw [← Finset.univ_product_univ, Finset.filter_product_left (fun a => ¬ commitmentGuard
      (proveMax t X m s a)), Finset.card_product, Finset.card_univ,
      show Fintype.card RandEqual = ell ^ 5 by simp [Fintype.ofEquiv_card, ZMod.card]; ring]
    refine le_trans (Nat.mul_le_mul_right _ (?_ : _ ≤ 3 * ell ^ 4)) (le_of_eq (by ring))
    -- The guard fails iff `a` is in `A₀ = {y_max = 0}` (`Y_max = y_max·H`, `H ≠ 0`),
    -- `A₁ = {Y_delta = 0}` or `A₂ = {Y_claimed = 0}`.
    have hY : ∀ a : RandMax, ¬ commitmentGuard (proveMax t X m s a) ↔
        (a.y_max = 0 ∨ a.z_x • G + a.z_delta • H - a.c_eq • X 1 = 0) ∨
          a.z_x • G + a.z_claimed • H - a.c_eq • X 2 = 0 := by
      intro a
      simp [commitmentGuard, proveMax, H_ne_zero]
      tauto
    -- `|A₀ ∪ A₁ ∪ A₂| ≤ |A₀| + |A₁| + |A₂|`, with `|Aᵢ| ≤ ℓ⁴` each.
    simp_rw [hY, Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
      (show ell ^ 4 + ell ^ 4 + ell ^ 4 ≤ 3 * ell ^ 4 by omega)
    -- `A₀`: the other four scalars give `a`, as `y_max = 0`.
    · refine card_filter_le_ell_pow_four _ (fun a => (a.c_eq, a.z_x, a.z_delta, a.z_claimed))
        fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ha hb he => ?_
      cases he
      simp_all
    -- `A₁`, `A₂`: `z_x` is determined by the others, as `z_x·G = c_eq·C_delta - z_delta·H`, and
    -- likewise with `C_claimed`.
    all_goals
      refine card_filter_le_ell_pow_four _ (fun a => (a.y_max, a.c_eq, a.z_delta, a.z_claimed))
        fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ha hb he => ?_
      cases he
      congr
      rw [sub_eq_zero, ← eq_sub_iff_add_eq] at ha hb
      exact smulG_injective (ha.trans hb.symm)
  · -- The guard depends only on `ρ.2`.
    simp only [prove, ite_true]
    rw [← Finset.univ_product_univ, Finset.filter_product_right (fun a => ¬ commitmentGuard
      (proveEqual t X m s a)), Finset.card_product, Finset.card_univ,
      show Fintype.card RandMax = ell ^ 5 by simp [Fintype.ofEquiv_card, ZMod.card]; ring]
    refine le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 3 * ell ^ 4)) (le_of_eq (by ring))
    -- The guard fails iff `a` is in `A₀ = {Y_max = 0}`, `A₁ = {y_x·G + y_delta·H = 0}` or
    -- `A₂ = {y_x·G + y_claimed·H = 0}`.
    have hY : ∀ a : RandEqual, ¬ commitmentGuard (proveEqual t X m s a) ↔
        (a.z_max • H - a.c_max • (X 0 - (m.val : Scalar) • G) = 0 ∨
          a.y_x • G + a.y_delta • H = 0) ∨ a.y_x • G + a.y_claimed • H = 0 := by
      intro a
      simp [commitmentGuard, proveEqual]
      tauto
    -- `|A₀ ∪ A₁ ∪ A₂| ≤ |A₀| + |A₁| + |A₂|`, with `|Aᵢ| ≤ ℓ⁴` each.
    simp_rw [hY, Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
      (show ell ^ 4 + ell ^ 4 + ell ^ 4 ≤ 3 * ell ^ 4 by omega)
    -- `A₀`: `z_max` is determined by the others, as `z_max·H = c_max·(C_fee - m·G)` and
    -- `H ≠ 0`.
    · refine card_filter_le_ell_pow_four _ (fun a => (a.y_x, a.y_delta, a.y_claimed, a.c_max))
        fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ha hb he => ?_
      cases he
      congr
      rw [sub_eq_zero] at ha hb
      exact smul_left_injective Scalar H_ne_zero (ha.trans hb.symm)
    -- `A₁`, `A₂`: `y_x` is determined by the others, as `y_x·G = -(y_delta·H)`, and likewise
    -- with `y_claimed`.
    all_goals
      refine card_filter_le_ell_pow_four _ (fun a => (a.y_delta, a.y_claimed, a.c_max, a.z_max))
        fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ha hb he => ?_
      cases he
      congr
      exact smulG_injective ((eq_neg_of_add_eq_zero_left ha).trans
        (eq_neg_of_add_eq_zero_left hb).symm)

/-! ### Properties -/

/-- A2.7, completeness: for `X` and `s` of the branch `prove` selects, with `X` passing the
    input guard, the honest proof passes `verify` iff it passes the commitment guard. Not
    perfect: `ρ = 0` gives `Y_max = 0` (`proveMax`) or `Y_delta = 0` (`proveEqual`). -/
theorem completeness_iff (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equal : Bool)
    (s : Witness) (ρ : RandMax × RandEqual)
    -- The witness satisfies the selected branch: `R_1` if `equal`, else `R_0`.
    (h : if equal then IsEqual X s else IsMax X m s) (hX : inputGuard X) :
    verify t X m (prove t X m equal s ρ) ↔ commitmentGuard (prove t X m equal s ρ) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, ?_⟩⟩
  -- The checks vanish at `c_eq = c - c_max`: one branch holds, the other is simulated.
  generalize hπ : prove t X m equal s ρ = π
  suffices hE : checks X m π ((challengeC t X m π.Y_max π.Y_delta π.Y_claimed).1 - π.c_max) = 0 by
    simp [challengeCAndW, hE, batch]
  cases equal
  -- `R_0` holds.
  · change X 0 = _ at h
    ext i; fin_cases i <;> simp [← hπ, prove, proveMax, checks, h, commit]
    module
  -- `R_1` holds.
  · obtain ⟨h₁, h₂⟩ := h
    ext i; fin_cases i <;> simp [← hπ, prove, proveEqual, checks, commit, h₁, h₂] <;> module

open scoped ENNReal in
/-- A2.7, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 3/ℓ` over uniform randomness. -/
theorem completeness_prob (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equal : Bool)
    (s : Witness) (h : if equal then IsEqual X s else IsMax X m s) (hX : inputGuard X) :
    uniformRand {ρ | ¬ verify t X m (prove t X m equal s ρ)} ≤ 3 / (ell : ℝ≥0∞) := by
  -- A failing proof fails the commitment guard (`completeness_iff`).
  have hsub : {ρ | ¬ verify t X m (prove t X m equal s ρ)} ⊆
      {ρ | ¬ commitmentGuard (prove t X m equal s ρ)} := fun ρ hv =>
    mt (completeness_iff t X m equal s ρ h hX).mpr hv
  refine (MeasureTheory.measure_mono hsub).trans ?_
  -- It fails for at most `3·ℓ⁹` of the `ℓ¹⁰` draws (`card_not_commitmentGuard`).
  have hcard : Fintype.card (RandMax × RandEqual) = ell ^ 10 := by
    simp [Fintype.ofEquiv_card, ZMod.card]; ring
  classical
  rw [uniformRand, MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ, hcard]
  refine ENNReal.div_le_of_le_mul ?_
  refine (Nat.cast_le.mpr (by convert card_not_commitmentGuard t X m equal s)).trans_eq ?_
  -- `3·ℓ⁹ = (3/ℓ)·ℓ¹⁰`.
  push_cast
  rw [show (ell : ℝ≥0∞) ^ 10 = ell * ell ^ 9 by ring, ← mul_assoc,
    ENNReal.div_mul_cancel (by simp [ell_prime.ne_zero]) (ENNReal.natCast_ne_top _)]

/-- A2.7, correctness (batching): when the checks fail, the batched check passes for at most
    two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 3) (m : Fin (2 ^ 64)) (π : Proof) (c_eq : Scalar)
    (h : checks X m π c_eq ≠ 0) :
    (Finset.univ.filter fun w : Scalar => batch w (checks X m π c_eq) = 0).card ≤ 2 :=
  schwartz_zippel_point _ h

/-- A2.7, completeness (batching): when the checks hold, the batched check passes for every
    `w`. -/
theorem batch_complete (X : PointVec 3) (m : Fin (2 ^ 64)) (π : Proof) (c_eq : Scalar)
    (h : checks X m π c_eq = 0) (w : Scalar) : batch w (checks X m π c_eq) = 0 := by
  simp [h, batch]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PercentageWithCap.uniformRand_isProbabilityMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.uniformRand_isProbabilityMeasure

/--
info: 'ZkSdk.PercentageWithCap.completeness_iff' depends on axioms: [propext,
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
#print axioms ZkSdk.PercentageWithCap.completeness_iff

/--
info: 'ZkSdk.PercentageWithCap.completeness_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
 H,
 H_ne_zero,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PercentageWithCap.completeness_prob

/--
info: 'ZkSdk.PercentageWithCap.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.PercentageWithCap.batch_correct

/--
info: 'ZkSdk.PercentageWithCap.batch_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.PercentageWithCap.batch_complete

end ZkSdk.PercentageWithCap
