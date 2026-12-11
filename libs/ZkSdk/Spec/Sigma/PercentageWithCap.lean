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
for both and five scalars of randomness `ρ`, branch `j`'s nonces and branch `1 - j`'s challenge
and responses: `proveMax` when it holds `r_max` (`j = 0`), `proveEqual` when it holds
`[x, r_delta, r_claimed]` (`j = 1`); `prove` selects one.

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

/-- The honest proof of `X` for `j = 0` (the sdk's `create_proof_percentage_above_max`), from
    the witness's `r_max` and the randomness `ρ = [y_max, c_eq, z_x, z_delta, z_claimed]`:
    1. commit to `Y_max = y_max·H` for `R_0`;
    2. simulate `R_1` at `c_eq`, with the responses `[z_x, z_delta, z_claimed]`;
    3. draw `c`, and answer `z_max = c_max·r_max + y_max` at `c_max = c - c_eq`. -/
def proveMax (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (s : Witness) (ρ : ScalarVec 5) :
    Proof :=
  -- Commit to `y_max` for `R_0`.
  let Y_max := ρ 0 • H
  -- Simulate `R_1`: solve its checks for `Y_delta` and `Y_claimed`.
  let Y_delta := ρ 2 • G + ρ 3 • H - ρ 1 • X 1
  let Y_claimed := ρ 2 • G + ρ 4 • H - ρ 1 • X 2
  -- Split `c` into `c_max + c_eq`, and answer `R_0` at `c_max`.
  let c_max := (challengeC t X m Y_max Y_delta Y_claimed).1 - ρ 1
  let z_max := c_max * s.r_max + ρ 0
  ⟨Y_max, z_max, c_max, Y_delta, Y_claimed, ρ 2, ρ 3, ρ 4⟩

/-- The honest proof of `X` for `j = 1` (the sdk's `create_proof_percentage_below_max`), from
    the witness's `[x, r_delta, r_claimed]` and the randomness
    `ρ = [y_x, y_delta, y_claimed, c_max, z_max]`:
    1. simulate `R_0` at `c_max`, with the response `z_max`;
    2. commit to `Y_delta = y_x·G + y_delta·H` and `Y_claimed = y_x·G + y_claimed·H` for `R_1`;
    3. draw `c`, and answer `z = c_eq·[x, r_delta, r_claimed] + [y_x, y_delta, y_claimed]` at
       `c_eq = c - c_max`. -/
def proveEqual (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (s : Witness) (ρ : ScalarVec 5) :
    Proof :=
  -- Simulate `R_0`: solve its check for `Y_max`.
  let Y_max := ρ 4 • H - ρ 3 • (X 0 - (m.val : Scalar) • G)
  -- Commit to the nonces for `R_1`.
  let Y_delta := ρ 0 • G + ρ 1 • H
  let Y_claimed := ρ 0 • G + ρ 2 • H
  -- Split `c` into `c_max + c_eq`, and answer `R_1` at `c_eq`.
  let c_eq := (challengeC t X m Y_max Y_delta Y_claimed).1 - ρ 3
  let z_x := c_eq * s.x + ρ 0
  let z_delta := c_eq * s.r_delta + ρ 1
  let z_claimed := c_eq * s.r_claimed + ρ 2
  ⟨Y_max, ρ 4, ρ 3, Y_delta, Y_claimed, z_x, z_delta, z_claimed⟩

/-- The honest proof of `X`: `proveEqual` if `equalBranch`, i.e. the prover holds `R_1`'s witness,
    else `proveMax`. -/
def prove (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equalBranch : Bool) (s : Witness)
    (ρ : ScalarVec 5) : Proof :=
  if equalBranch then proveEqual t X m s ρ else proveMax t X m s ρ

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

/-! ### Properties -/

/-- A2.7, completeness: for `X` and `s` of the branch `prove` selects, with `X` passing the
    input guard, the honest proof passes `verify` iff it passes the commitment guard. Not
    perfect: `ρ = 0` gives `Y_max = 0` (`proveMax`) or `Y_delta = 0` (`proveEqual`). -/
theorem completeness_iff (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equalBranch : Bool)
    (s : Witness) (ρ : ScalarVec 5)
    -- The witness satisfies the selected branch: `R_1` if `equalBranch`, else `R_0`.
    (h : if equalBranch then IsEqual X s else IsMax X m s) (hX : inputGuard X) :
    verify t X m (prove t X m equalBranch s ρ) ↔ commitmentGuard (prove t X m equalBranch s ρ) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, ?_⟩⟩
  -- The checks vanish at `c_eq = c - c_max`: one branch holds, the other is simulated.
  generalize hπ : prove t X m equalBranch s ρ = π
  suffices hE : checks X m π ((challengeC t X m π.Y_max π.Y_delta π.Y_claimed).1 - π.c_max) = 0 by
    simp [challengeCAndW, hE, batch]
  cases equalBranch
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
theorem completeness_prob (t : State) (X : PointVec 3) (m : Fin (2 ^ 64)) (equalBranch : Bool)
    (s : Witness) (h : if equalBranch then IsEqual X s else IsMax X m s) (hX : inputGuard X) :
    uniformNonces 5 {ρ | ¬ verify t X m (prove t X m equalBranch s ρ)} ≤ 3 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y_max`, `Y_delta` or `Y_claimed` zero (`completeness_iff`), all three
  -- linear in `ρ`.
  let Y : ScalarVec 5 → PointVec 3 := fun ρ =>
    ![(prove t X m equalBranch s ρ).Y_max, (prove t X m equalBranch s ρ).Y_delta,
      (prove t X m equalBranch s ρ).Y_claimed]
  refine (MeasureTheory.measure_mono fun ρ hv => ?_).trans (linear_zero_prob Y ?_ id fun i => ?_)
  · by_contra hY
    exact hv ((completeness_iff t X m equalBranch s ρ h hX).mpr
      (by simpa [Y, commitmentGuard, Fin.forall_fin_succ] using hY))
  -- The commitments are linear in `ρ`.
  · cases equalBranch <;> constructor <;> intros <;> ext i <;> fin_cases i <;>
      simp [Y, prove, proveMax, proveEqual, add_smul, mul_smul, smul_add] <;> module
  -- No commitment is zero for every `ρ`: each holds `H` or `G` times a scalar of `ρ`.
  · cases equalBranch <;> fin_cases i
    · exact ⟨![1, 0, 0, 0, 0], by simp [Y, prove, proveMax, H_ne_zero]⟩
    · exact ⟨![0, 0, 1, 0, 0], by simp [Y, prove, proveMax, G_ne_zero]⟩
    · exact ⟨![0, 0, 1, 0, 0], by simp [Y, prove, proveMax, G_ne_zero]⟩
    · exact ⟨![0, 0, 0, 0, 1], by simp [Y, prove, proveEqual, H_ne_zero]⟩
    · exact ⟨![1, 0, 0, 0, 0], by simp [Y, prove, proveEqual, G_ne_zero]⟩
    · exact ⟨![1, 0, 0, 0, 0], by simp [Y, prove, proveEqual, G_ne_zero]⟩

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
