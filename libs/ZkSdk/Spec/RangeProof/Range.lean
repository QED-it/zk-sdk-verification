/-
`Spec/RangeProof/Range.lean` - the aggregated range proof, A3's spec. Target: `RangeProof`
(`targets.toml`).

Reference: Bünz, Bootle, Boneh, Poelstra, Wuille, Maxwell, "Bulletproofs: Short Proofs for
Confidential Transactions and More", IEEE S&P 2018 (https://eprint.iacr.org/2017/1066), section 4:
the range proof (4.1), its reduction to the inner-product argument (4.2) and its aggregation (4.3).
Its notation, written additively here: its `gᵃ` is `a·G`; its generators `g`, `h` are the Pedersen
generators `G`, `H`, and its vectors of generators `g`, `h` are `Gs`, `Hs`; its `t̂` is `t_x`, as
in the sdk.

Statement: each `V_j` commits to a value `v_j` of `n_j` bits.
- instance: `m` commitments `V_j ∈ Point` with bit lengths `n_j`, of sum `nm = 2^k`, and the
  independent generators `G, H ∈ Point` and `Gs, Hs ∈ Pointⁿᵐ`;
- witness: the values `v_j ∈ ℕ` and the openings `γ_j ∈ Scalar`;
- relation: `V_j = v_j·G + γ_j·H` and `v_j < 2^(n_j)`, for all `j`.

Vectors of length `nm` are the concatenation of `m` blocks, block `j` of length `n_j`; `block`
maps an index `i < nm` to its block `j` and its position `b` in that block. E.g. for `m = 2`
commitments, `V_0` of a 3-bit value and `V_1` of a 5-bit value, `n = (3, 5)` and `nm = 8`:
indices `0, 1, 2` are block 0 (the bits of `v_0`) and `3, ..., 7` are block 1 (the bits of
`v_1`), so `i = 4` is position `b = 1` of block `j = 1`, bit 1 of `v_1`.

Two vectors of length `nm` used by the protocol below: `yⁿᵐ = (1, y, ..., y^(nm-1))` (`powers`),
and `z2ⁿ`, whose block `j` is `z^(j+2)·(1, 2, ..., 2^(n_j-1))` (`zTwo`).

Protocol (section 4.1, aggregated as in section 4.3):
1. the prover sets `a_L ∈ {0, 1}ⁿᵐ`, whose block `j` is the bits of `v_j`, and `a_R = a_L - 1ⁿᵐ`;
   it draws `α, ρ ∈ Scalar` and `s_L, s_R ∈ Scalarⁿᵐ` uniformly at random, and sends the vector
   commitments `A = α·H + ⟨a_L, Gs⟩ + ⟨a_R, Hs⟩` and `S = ρ·H + ⟨s_L, Gs⟩ + ⟨s_R, Hs⟩`;
2. the verifier draws challenges `y, z ∈ Scalar` uniformly at random and sends them;
3. the prover sets `l(X) = (a_L - z·1ⁿᵐ) + s_L·X`, `r(X) = yⁿᵐ ∘ (a_R + z·1ⁿᵐ + s_R·X) + z2ⁿ` and
   `t(X) = ⟨l(X), r(X)⟩ = t_0 + t_1·X + t_2·X²`; it draws `τ_1, τ_2 ∈ Scalar` uniformly at
   random, and sends `T_1 = t_1·G + τ_1·H` and `T_2 = t_2·G + τ_2·H`;
4. the verifier draws a challenge `x ∈ Scalar` uniformly at random and sends it;
5. the prover sends `t_x = t(x)`, `τ_x = Σ_j z^(j+2)·γ_j + τ_1·x + τ_2·x²` and `μ = α + ρ·x`;
6. the verifier draws a challenge `w ∈ Scalar` uniformly at random and sends it;
7. both run the inner-product argument (`InnerProduct`) on the instance `(Gs, H', w·G, P)`, with
   `H'ᵢ = y^-i·Hsᵢ` and `P = A + x·S - z·Σᵢ Gsᵢ + Σᵢ (z·yⁱ + z2ⁿᵢ)·H'ᵢ - μ·H + t_x·w·G`, and the
   witness `(l(x), r(x))` (`ippInstance`).
The verifier checks `t_x·G + τ_x·H = Σ_j z^(j+2)·V_j + δ(y, z)·G + x·T_1 + x²·T_2`, with
`δ(y, z) = (z - z²)·⟨1ⁿᵐ, yⁿᵐ⟩ - Σ_j z^(j+3)·⟨1^(n_j), 2^(n_j)⟩` (`tResidue`), and the
inner-product argument as one multi-exponentiation (`InnerProduct.check`):
`P + Σ_j (u_j²·L_j + u_j⁻²·R_j) = Σᵢ a·sᵢ·Gsᵢ + Σᵢ b·sᵢ⁻¹·H'ᵢ + a·b·w·G`, with `u_j` its
challenges, `L_j`, `R_j`, `a`, `b` its proof and `sᵢ = Π_j u_j^(±1)`.

Batching (the sdk's `mega_check`): the two checks are `E_t = 0` and `E_P = 0`, with `E_t` the
`t_x` check's right side minus its left side (`tResidue`) and `E_P` the inner product's
(`InnerProduct.residue`). The verifier draws one more challenge `d` and checks `d·E_t + E_P = 0`,
one multi-exponentiation. It holds if both checks do, and otherwise for at most one `d`
(`batch_complete`, `batch_correct`).

Non-interactive (Fiat-Shamir): the challenges are drawn from a transcript, which absorbs the
separator `range-proof` with `nm` (`rangeProofSep`), then `A` and `S`, and draws `y` and `z`;
absorbs `T_1` and `T_2`, and draws `x`; absorbs `t_x`, `τ_x` and `μ` (labels `t_x`,
`t_x_blinding` and `e_blinding`), and draws `w`, then `c`; runs the inner-product argument, with
challenges `u_j`; absorbs its final scalars `a` and `b` (labels `ipp_a` and `ipp_b`), and draws
`d`. The instance is not absorbed here: the caller absorbed the `V_j` and the `n_j` before.

Differences from the paper:
- the bit lengths `n_j` may differ (the paper's are all `n`); only their sum must be a power of 2;
- the paper indexes the values from 1, its `z^(1+j)` is `z^(j+2)` here;
- the inner product's `U` is `w·G` (the paper's `x_u·u`, with `x_u = w` and `u = G`), and its
  challenges are `u_j` here, the paper's `x` being taken;
- the transcript also draws `c`, unused (a legacy of an older version of the sdk);
- the sdk's verifier batches the two checks with `d` (the paper checks them separately);
- the sdk's verifier rejects an identity `V_j`, `A`, `S`, `T_1` or `T_2` (`inputGuard`,
  `pointGuard`), and the inner product's identity `L_j` or `R_j`; the paper does not, and the sdk's
  prover does not check them, so an honest proof may be rejected, with negligible probability: a
  completeness failure;
- the sdk's challenges may be zero, with negligible probability (the paper draws them from
  `Scalar*`); a zero `y` or `u_j` makes an honest proof fail: a completeness failure.
  At a zero challenge, the spec computes as the sdk does:
  - `P`'s `Hs` terms are the sdk's `Σᵢ (z + y^-i·z2ⁿᵢ)·Hsᵢ`, not the paper's
    `Σᵢ (z·yⁱ + z2ⁿᵢ)·H'ᵢ`: equal for `y ≠ 0`, but at a zero `y` the sdk's form keeps `z`
    (`ippInstance`);
  - if one `u_j` is zero, the inverse of every `u_j` is zero, as in the sdk's
    `Scalar::batch_invert` (`InnerProduct.batchInv`).

Completeness, for a witness of `X` (`IsRangeCommitment`) and `X` passing `inputGuard`:
- for nonzero `y` and `u_j`, the honest proof passes `verify` iff it passes `pointGuard` and
  `roundGuard` (`completeness_iff`);
- so it fails only on an identity `A`, `S`, `T_1`, `T_2`, `L_j` or `R_j`, or a zero `y` or `u_j`
  (`completeness_failure`);
- over uniform nonces, it fails with nonzero `y` and `u_j` and non-identity `L_j` and `R_j` with
  probability `≤ 4/ℓ` (`completeness_prob`). The bound covers only the identity `A`, `S`, `T_1`
  and `T_2`, which depend on the nonces; `L_j`, `R_j`, `y` and `u_j` depend on the challenges,
  not modeled as random.
-/
import ZkSdk.Spec.RangeProof.InnerProduct
import ZkSdk.Spec.Pedersen

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.RangeProof

open ZkSdk.Curve ZkSdk.Transcript
open ZkSdk.Vector (ip ipPoint)
open ZkSdk.Sigma (PointVec ScalarVec)

/-! ### Instances, witnesses and proofs -/

/-- An instance of `m` values and total length `nm = 2^k`. -/
structure Instance (k m : ℕ) where
  /-- The commitments `V_j`. -/
  V : PointVec m
  /-- The bit lengths `n_j`. -/
  n : Fin m → ℕ
  /-- The bit lengths sum to `nm = 2^k`. -/
  sum_n : ∑ j, n j = 2 ^ k
  /-- The generators of `a_L` and `l`. -/
  Gs : PointVec (2 ^ k)
  /-- The generators of `a_R` and `r`. -/
  Hs : PointVec (2 ^ k)

/-- A witness of `m` values: the values `v_j` and their openings `γ_j`. -/
structure Witness (m : ℕ) where
  v : Fin m → ℕ
  γ : ScalarVec m

/-- The relation the range proof shows: `V_j = v_j·G + γ_j·H` and `v_j < 2^(n_j)`. -/
def IsRangeCommitment {k m : ℕ} (X : Instance k m) (wit : Witness m) : Prop :=
  ∀ j, X.V j = Pedersen.commit (wit.v j) (wit.γ j) ∧ wit.v j < 2 ^ X.n j

/-- A proof: `A`, `S`, `T_1`, `T_2`, `t_x`, `τ_x`, `μ` and the inner-product proof. -/
structure Proof (k : ℕ) where
  A : Point
  S : Point
  T_1 : Point
  T_2 : Point
  t_x : Scalar
  τ_x : Scalar
  μ : Scalar
  ipp : InnerProduct.Proof k

/-- The prover's random draws. -/
structure Nonces (k : ℕ) where
  α : Scalar
  ρ : Scalar
  s_L : ScalarVec (2 ^ k)
  s_R : ScalarVec (2 ^ k)
  τ_1 : Scalar
  τ_2 : Scalar

/-- `Nonces k` is finite: a product of scalars. -/
instance (k : ℕ) : Fintype (Nonces k) :=
  Fintype.ofEquiv (Scalar × Scalar × ScalarVec (2 ^ k) × ScalarVec (2 ^ k) × Scalar × Scalar)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ν => ⟨ν.α, ν.ρ, ν.s_L, ν.s_R, ν.τ_1, ν.τ_2⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- Every set of nonces is measurable. -/
instance (k : ℕ) : MeasurableSpace (Nonces k) := ⊤

instance (k : ℕ) : MeasurableSingletonClass (Nonces k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-! ### Vectors of length `nm` -/

/-- Entry `i` of a vector of length `nm` is entry `b` of block `j`: `block X i = ⟨j, b⟩`. -/
def block {k m : ℕ} (X : Instance k m) (i : Fin (2 ^ k)) : (j : Fin m) × Fin (X.n j) :=
  finSigmaFinEquiv.symm (Fin.cast X.sum_n.symm i)

/-- `a_L`: block `j` is the bits of `v_j`, least significant first. -/
def aL {k m : ℕ} (X : Instance k m) (wit : Witness m) : ScalarVec (2 ^ k) :=
  fun i => if (wit.v (block X i).1).testBit (block X i).2 then 1 else 0

/-- `a_R = a_L - 1ⁿᵐ`. -/
def aR {k m : ℕ} (X : Instance k m) (wit : Witness m) : ScalarVec (2 ^ k) :=
  fun i => aL X wit i - 1

/-- `yⁿᵐ = (1, y, ..., y^(nm-1))`. -/
def powers {k : ℕ} (y : Scalar) : ScalarVec (2 ^ k) := fun i => y ^ i.val

/-- `z2ⁿ`: block `j` is `z^(j+2)·(1, 2, ..., 2^(n_j-1))`. -/
def zTwo {k m : ℕ} (X : Instance k m) (z : Scalar) : ScalarVec (2 ^ k) :=
  fun i => z ^ ((block X i).1.val + 2) * 2 ^ (block X i).2.val

/-- `l(X)`'s constant term, `l₀ = a_L - z·1ⁿᵐ` (its `X` term is `s_L`). -/
def l₀ {k m : ℕ} (X : Instance k m) (wit : Witness m) (z : Scalar) : ScalarVec (2 ^ k) :=
  fun i => aL X wit i - z

/-- `r(X)`'s constant term, `r₀ = yⁿᵐ ∘ (a_R + z·1ⁿᵐ) + z2ⁿ`. -/
def r₀ {k m : ℕ} (X : Instance k m) (wit : Witness m) (y z : Scalar) : ScalarVec (2 ^ k) :=
  fun i => powers y i * (aR X wit i + z) + zTwo X z i

/-- `r(X)`'s `X` term, `r₁ = yⁿᵐ ∘ s_R`. -/
def r₁ {k : ℕ} (y : Scalar) (s_R : ScalarVec (2 ^ k)) : ScalarVec (2 ^ k) :=
  fun i => powers y i * s_R i

/-- `δ(y, z) = (z - z²)·⟨1ⁿᵐ, yⁿᵐ⟩ - Σ_j z^(j+3)·⟨1^(n_j), 2^(n_j)⟩`. -/
def δ {k m : ℕ} (X : Instance k m) (y z : Scalar) : Scalar :=
  (z - z ^ 2) * ∑ i : Fin (2 ^ k), y ^ i.val -
    ∑ j, z ^ (j.val + 3) * ∑ b : Fin (X.n j), (2 : Scalar) ^ b.val

/-- `v < 2^n` is the sum of its `n` bits: `Σ_b bit_b(v)·2^b = v`. -/
theorem sum_testBit (n v : ℕ) (hv : v < 2 ^ n) :
    ∑ b : Fin n, (if v.testBit b then 2 ^ b.val else 0) = v := by
  induction n generalizing v with
  | zero => simp_all
  | succ n ih =>
    -- Split off bit 0; the other bits are those of `v / 2`, shifted.
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, pow_succ]
    have hs : (∑ b : Fin n, if (v / 2).testBit b then 2 ^ b.val * 2 else 0) = v / 2 * 2 := by
      calc _ = (∑ b : Fin n, if (v / 2).testBit b then 2 ^ b.val else 0) * 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
        _ = v / 2 * 2 := by rw [ih (v / 2) (by omega)]
    rw [hs]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [Nat.testBit_zero, h] <;> omega

/-- A sum over the `nm` entries is a sum over the blocks, then over each block. -/
theorem sum_block {k m : ℕ} {M : Type} [AddCommMonoid M] (X : Instance k m)
    (g : (j : Fin m) × Fin (X.n j) → M) : ∑ i, g (block X i) = ∑ j, ∑ b, g ⟨j, b⟩ := by
  rw [← Fintype.sum_sigma]
  exact ((finCongr X.sum_n.symm).trans finSigmaFinEquiv.symm).sum_comp g

/-- `⟨a_L, z2ⁿ⟩ = Σ_j z^(j+2)·v_j`: block `j` of `a_L` is the bits of `v_j < 2^(n_j)`. -/
theorem sum_aL_zTwo {k m : ℕ} (X : Instance k m) (wit : Witness m)
    (h : ∀ j, wit.v j < 2 ^ X.n j) (z : Scalar) :
    ∑ i, aL X wit i * zTwo X z i = ∑ j, z ^ (j.val + 2) * (wit.v j : Scalar) := by
  simp only [aL, zTwo]
  rw [sum_block X fun p => (if (wit.v p.1).testBit p.2 then 1 else 0) *
    (z ^ (p.1.val + 2) * 2 ^ p.2.val)]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← sum_testBit _ _ (h j)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-- The paper's key identity: `t₀ = ⟨l₀, r₀⟩ = Σ_j z^(j+2)·v_j + δ(y, z)`, for `v_j < 2^(n_j)`. -/
theorem ip_l₀_r₀ {k m : ℕ} (X : Instance k m) (wit : Witness m)
    (h : ∀ j, wit.v j < 2 ^ X.n j) (y z : Scalar) :
    ip (l₀ X wit z) (r₀ X wit y z) = ∑ j, z ^ (j.val + 2) * (wit.v j : Scalar) + δ X y z := by
  -- Per entry, as `a_L ∈ {0, 1}`: `(a - z)·(yⁱ·(a - 1 + z) + z2ⁿᵢ) = (z - z²)·yⁱ + (a - z)·z2ⁿᵢ`.
  have hterm : ∀ i, l₀ X wit z i * r₀ X wit y z i =
      (z - z ^ 2) * y ^ i.val + aL X wit i * zTwo X z i - z * zTwo X z i := fun i => by
    simp only [l₀, r₀, aR, powers, aL]
    split_ifs <;> ring
  rw [ip, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_aL_zTwo X wit h]
  -- `z·⟨1ⁿᵐ, z2ⁿ⟩ = Σ_j z^(j+3)·⟨1^(n_j), 2^(n_j)⟩`, by blocks.
  simp only [δ, zTwo]
  rw [sum_block X fun p => z ^ (p.1.val + 2) * 2 ^ p.2.val]
  simp only [← Finset.mul_sum]
  have hz : z * ∑ j, z ^ (j.val + 2) * ∑ b : Fin (X.n j), (2 : Scalar) ^ b.val =
      ∑ j, z ^ (j.val + 3) * ∑ b : Fin (X.n j), (2 : Scalar) ^ b.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hz]
  ring

/-- `⟨l₀ + x·l₁, r₀ + x·r₁⟩ = ⟨l₀, r₀⟩ + (⟨l₀, r₁⟩ + ⟨l₁, r₀⟩)·x + ⟨l₁, r₁⟩·x²`. -/
theorem ip_l_r {k : ℕ} (l₀ l₁ r₀ r₁ : ScalarVec (2 ^ k)) (x : Scalar) :
    ip (l₀ + x • l₁) (r₀ + x • r₁) =
      ip l₀ r₀ + (ip l₀ r₁ + ip l₁ r₀) * x + ip l₁ r₁ * x ^ 2 := by
  simp only [ip, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-! ### The inner-product argument -/

/-- The inner product's instance `(Gs, H', w·G, P)`: `H'ᵢ = y^-i·Hsᵢ` and
    `P = A + x·S - z·Σᵢ Gsᵢ + Σᵢ (z + y^-i·z2ⁿᵢ)·Hsᵢ - μ·H + t_x·w·G`. The `Hs` terms are the
    sdk's form of the paper's `Σᵢ (z·yⁱ + z2ⁿᵢ)·H'ᵢ`: equal for `y ≠ 0`, and matching the sdk at a
    zero `y`, which the paper excludes. -/
def ippInstance {k m : ℕ} (X : Instance k m) (A S : Point) (t_x μ y z x w : Scalar) :
    InnerProduct.Instance k where
  G := X.Gs
  H := fun i => y⁻¹ ^ i.val • X.Hs i
  U := w • G
  P := A + x • S - z • ∑ i, X.Gs i + ∑ i, (z + y⁻¹ ^ i.val * zTwo X z i) • X.Hs i -
    μ • H + t_x • (w • G)

/-! ### Transcript -/

/-- Absorb `A` and `S`, then draw `y` and `z`. -/
def challengeYZ (t : State) (A S : Point) : Scalar × Scalar × State :=
  let t := appendPoint t b!"A" (compress A)
  let t := appendPoint t b!"S" (compress S)
  let (y, t) := challengeScalar t b!"y"
  let (z, t) := challengeScalar t b!"z"
  (y, z, t)

/-- Absorb `T_1` and `T_2`, then draw `x`. -/
def challengeX (t : State) (T_1 T_2 : Point) : Scalar × State :=
  let t := appendPoint t b!"T_1" (compress T_1)
  let t := appendPoint t b!"T_2" (compress T_2)
  challengeScalar t b!"x"

/-- Absorb `t_x`, `τ_x` and `μ`, then draw `w`, and `c`, unused. -/
def challengeW (t : State) (t_x τ_x μ : Scalar) : Scalar × State :=
  let t := appendScalar t b!"t_x" t_x
  let t := appendScalar t b!"t_x_blinding" τ_x
  let t := appendScalar t b!"e_blinding" μ
  let (w, t) := challengeScalar t b!"w"
  -- `c` is unused, a legacy of an older version of the sdk, but drawn for the transcript.
  let (_, t) := challengeScalar t b!"c"
  (w, t)

/-- The challenges of a proof. -/
structure Challenges (k : ℕ) where
  y : Scalar
  z : Scalar
  x : Scalar
  w : Scalar
  /-- The inner product's challenges. -/
  u : ScalarVec k
  /-- The batching challenge. -/
  d : Scalar

/-- The challenges of the proof `π`, from the transcript before the separator. -/
def challenges {k : ℕ} (t : State) (π : Proof k) : Challenges k :=
  let (y, z, t) := challengeYZ (rangeProofSep t (2 ^ k)) π.A π.S
  let (x, t) := challengeX t π.T_1 π.T_2
  let (w, t) := challengeW t π.t_x π.τ_x π.μ
  let (u, t) := InnerProduct.roundChallenges (innerProductSep t (2 ^ k)) π.ipp.L π.ipp.R
  let t := appendScalar t b!"ipp_a" π.ipp.a
  let t := appendScalar t b!"ipp_b" π.ipp.b
  let (d, _) := challengeScalar t b!"d"
  ⟨y, z, x, w, u, d⟩

/-! ### Prover -/

/-- The honest proof of `X` from the witness `wit` and the nonces `ν`, from the transcript before
    the separator. -/
def prove {k m : ℕ} (t : State) (X : Instance k m) (wit : Witness m) (ν : Nonces k) : Proof k :=
  -- `A = α·H + ⟨a_L, Gs⟩ + ⟨a_R, Hs⟩`.
  let A := ν.α • H + ipPoint (aL X wit) X.Gs + ipPoint (aR X wit) X.Hs
  -- `S = ρ·H + ⟨s_L, Gs⟩ + ⟨s_R, Hs⟩`.
  let S := ν.ρ • H + ipPoint ν.s_L X.Gs + ipPoint ν.s_R X.Hs
  let (y, z, t) := challengeYZ (rangeProofSep t (2 ^ k)) A S
  -- `l(X) = l₀ + l₁·X`.
  let l₀ := l₀ X wit z
  let l₁ := ν.s_L
  -- `r(X) = r₀ + r₁·X`.
  let r₀ := r₀ X wit y z
  let r₁ := r₁ y ν.s_R
  -- `t(X) = ⟨l(X), r(X)⟩ = t₀ + t₁·X + t₂·X²`.
  let t₀ := ip l₀ r₀
  let t₁ := ip l₀ r₁ + ip l₁ r₀
  let t₂ := ip l₁ r₁
  let T_1 := Pedersen.commit t₁ ν.τ_1
  let T_2 := Pedersen.commit t₂ ν.τ_2
  let (x, t) := challengeX t T_1 T_2
  let l := l₀ + x • l₁
  let r := r₀ + x • r₁
  let t_x := t₀ + t₁ * x + t₂ * x ^ 2
  let τ_x := ν.τ_2 * x ^ 2 + ν.τ_1 * x + ∑ j, z ^ (j.val + 2) * wit.γ j
  let μ := ν.α + ν.ρ * x
  let (w, t) := challengeW t t_x τ_x μ
  ⟨A, S, T_1, T_2, t_x, τ_x, μ,
    InnerProduct.prove t (ippInstance X A S t_x μ y z x w) ⟨l, r⟩⟩

/-! ### Verifier -/

/-- The `t_x` check's right side minus its left side:
    `δ(y, z)·G + Σ_j z^(j+2)·V_j + x·T_1 + x²·T_2 - (t_x·G + τ_x·H)`. -/
def tResidue {k m : ℕ} (X : Instance k m) (π : Proof k) (y z x : Scalar) : Point :=
  δ X y z • G + ∑ j, z ^ (j.val + 2) • X.V j + x • π.T_1 + x ^ 2 • π.T_2 -
    (π.t_x • G + π.τ_x • H)

/-- The input guard: no `V_j` is the identity. -/
def inputGuard {k m : ℕ} (X : Instance k m) : Prop := ∀ j, X.V j ≠ 0

/-- The point guard: `A`, `S`, `T_1` and `T_2` are not the identity
    (`validate_and_append_point`). -/
def pointGuard {k : ℕ} (π : Proof k) : Prop := π.A ≠ 0 ∧ π.S ≠ 0 ∧ π.T_1 ≠ 0 ∧ π.T_2 ≠ 0

/-- The verifier, from the transcript before the separator: the guards, then the batched check
    `d·E_t + E_P = 0` at the challenges. -/
def verify {k m : ℕ} (t : State) (X : Instance k m) (π : Proof k) : Prop :=
  let c := challenges t π
  inputGuard X ∧ pointGuard π ∧ InnerProduct.roundGuard π.ipp ∧
    c.d • tResidue X π c.y c.z c.x +
      InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ c.y c.z c.x c.w) π.ipp c.u = 0

/-! ### Batching -/

/-- Correctness (batching), the complete direction: when `E_t = 0` and `E_P = 0`, the batched
    check passes for every `d`. -/
theorem batch_complete {k m : ℕ} (X : Instance k m) (π : Proof k) (y z x w : Scalar)
    (u : ScalarVec k)
    (h : tResidue X π y z x = 0 ∧
      InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u = 0) (d : Scalar) :
    d • tResidue X π y z x +
      InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u = 0 := by
  simp [h.1, h.2]

/-- Correctness (batching): when `E_t` or `E_P` is not zero, the batched check
    `d·E_t + E_P = 0` passes for at most one of the `ℓ` values of `d`. -/
theorem batch_correct {k m : ℕ} (X : Instance k m) (π : Proof k) (y z x w : Scalar)
    (u : ScalarVec k)
    (h : ¬ (tResidue X π y z x = 0 ∧
      InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u = 0)) :
    (Finset.univ.filter fun d : Scalar => d • tResidue X π y z x +
      InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u = 0).card ≤ 1 := by
  -- `d·E_t + E_P` is `Sigma.batch` at `d` of `(E_P, E_t)`: at most `2 - 1` roots.
  have hE : ![InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u,
      tResidue X π y z x] ≠ 0 := fun h0 =>
    h ⟨by simpa using congrFun h0 1, by simpa using congrFun h0 0⟩
  convert Sigma.schwartz_zippel_point _ hE using 3
  simp [Fin.sum_univ_two, add_comm]

/-! ### Completeness -/

/-- The honest proof passes the `t_x` check: `E_t = 0`, at any challenges. -/
theorem tResidue_honest {k m : ℕ} (X : Instance k m) (wit : Witness m)
    (h : IsRangeCommitment X wit) (ν : Nonces k) (y z x : Scalar) (A S : Point) (μ : Scalar)
    (ipp : InnerProduct.Proof k) :
    let t₀ := ip (l₀ X wit z) (r₀ X wit y z)
    let t₁ := ip (l₀ X wit z) (r₁ y ν.s_R) + ip ν.s_L (r₀ X wit y z)
    let t₂ := ip ν.s_L (r₁ y ν.s_R)
    tResidue X ⟨A, S, Pedersen.commit t₁ ν.τ_1, Pedersen.commit t₂ ν.τ_2,
      t₀ + t₁ * x + t₂ * x ^ 2, ν.τ_2 * x ^ 2 + ν.τ_1 * x + ∑ j, z ^ (j.val + 2) * wit.γ j, μ,
      ipp⟩ y z x = 0 := by
  intro t₀ t₁ t₂
  -- Substitute `t₀` (`ip_l₀_r₀`), `V_j`, `T_1` and `T_2`; the `G` and `H` parts cancel.
  simp only [tResidue, t₀, ip_l₀_r₀ X wit (fun j => (h j).2), Pedersen.commit,
    fun j => (h j).1, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
  module

/-- The honest proof's `(l(x), r(x))` is a witness of the inner product's instance, for
    `y ≠ 0`. -/
theorem isInnerProductCommitment_honest {k m : ℕ} (X : Instance k m) (wit : Witness m)
    (ν : Nonces k) (y z x w : Scalar) (hy : y ≠ 0) :
    let A := ν.α • H + ipPoint (aL X wit) X.Gs + ipPoint (aR X wit) X.Hs
    let S := ν.ρ • H + ipPoint ν.s_L X.Gs + ipPoint ν.s_R X.Hs
    let t₀ := ip (l₀ X wit z) (r₀ X wit y z)
    let t₁ := ip (l₀ X wit z) (r₁ y ν.s_R) + ip ν.s_L (r₀ X wit y z)
    let t₂ := ip ν.s_L (r₁ y ν.s_R)
    InnerProduct.IsInnerProductCommitment
      (ippInstance X A S (t₀ + t₁ * x + t₂ * x ^ 2) (ν.α + ν.ρ * x) y z x w)
      ⟨l₀ X wit z + x • ν.s_L, r₀ X wit y z + x • r₁ y ν.s_R⟩ := by
  intro A S t₀ t₁ t₂
  simp only [InnerProduct.IsInnerProductCommitment, ippInstance]
  -- The `U` terms: `t_x = ⟨l, r⟩`.
  rw [ip_l_r]
  congr 1
  -- Everything as `⟨·, Gs⟩` and `⟨·, Hs⟩`, with `e = z2ⁿ ∘ y⁻ⁿᵐ`; `yⁱ·y⁻ⁱ = 1` needs `y ≠ 0`.
  have hyi : ∀ i : Fin (2 ^ k), y ^ i.val * y⁻¹ ^ i.val = 1 := fun i => by
    rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
  set e : ScalarVec (2 ^ k) := fun i => zTwo X z i * y⁻¹ ^ i.val
  have h1 : ∑ i, X.Gs i = ipPoint (fun _ => 1) X.Gs := by simp [ipPoint]
  have h2 : ∑ i, (z + y⁻¹ ^ i.val * zTwo X z i) • X.Hs i =
      ipPoint (z • (fun _ => 1) + e) X.Hs := by
    simp only [ipPoint]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • X.Hs i) ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    ring
  have h3 : ipPoint (r₀ X wit y z + x • r₁ y ν.s_R) (fun i => y⁻¹ ^ i.val • X.Hs i) =
      ipPoint (aR X wit + z • (fun _ => 1) + x • ν.s_R + e) X.Hs := by
    simp only [ipPoint, smul_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • X.Hs i) ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, r₀, r₁, powers]
    linear_combination (aR X wit i + z + x * ν.s_R i) * hyi i
  have h4 : l₀ X wit z = aL X wit - z • fun _ => 1 := by funext i; simp [l₀]
  rw [h1, h2, h3, h4]
  -- Expand by linearity; `α·H` and `ρ·x·H` cancel with `μ·H`.
  simp only [A, S, Vector.ipPoint_add, Vector.ipPoint_sub, Vector.ipPoint_smul]
  module

/-- A3.2, completeness: for `X` passing the input guard and the honest proof's `y` and `u_j`
    nonzero, the honest proof passes `verify` iff it passes `pointGuard` and the inner product's
    `roundGuard`. -/
theorem completeness_iff {k m : ℕ} (t : State) (X : Instance k m) (wit : Witness m)
    (ν : Nonces k) (h : IsRangeCommitment X wit) (hX : inputGuard X)
    -- Nonzero `y` and `u_j`: the paper draws them from `Scalar*`.
    (hy : (challenges t (prove t X wit ν)).y ≠ 0)
    (hu : ∀ j, (challenges t (prove t X wit ν)).u j ≠ 0) :
    verify t X (prove t X wit ν) ↔
      pointGuard (prove t X wit ν) ∧ InnerProduct.roundGuard (prove t X wit ν).ipp := by
  refine ⟨fun hv => ⟨hv.2.1, hv.2.2.1⟩, fun ⟨hp, hr⟩ => ⟨hX, hp, hr, ?_⟩⟩
  -- Both batched checks pass: `E_t = 0`, and the inner product's honest proof passes its check.
  exact batch_complete _ _ _ _ _ _ _ ⟨tResidue_honest X wit h ν _ _ _ _ _ _ _,
    (InnerProduct.check_iff_residue _ _ _).mp (InnerProduct.check_proveRounds _ _ _
      (isInnerProductCommitment_honest X wit ν _ _ _ _ hy) hu)⟩ _

/-- A3.2, the failure cases: for `X` passing the input guard, the honest proof fails `verify` only
    if it fails `pointGuard` or `roundGuard`, or `y` or some `u_j` is zero. -/
theorem completeness_failure {k m : ℕ} (t : State) (X : Instance k m) (wit : Witness m)
    (ν : Nonces k) (h : IsRangeCommitment X wit) (hX : inputGuard X) :
    ¬ verify t X (prove t X wit ν) →
      ¬ pointGuard (prove t X wit ν) ∨ ¬ InnerProduct.roundGuard (prove t X wit ν).ipp ∨
        (challenges t (prove t X wit ν)).y = 0 ∨ ∃ j, (challenges t (prove t X wit ν)).u j = 0 := by
  intro hv
  by_contra hc
  push Not at hc
  exact hv ((completeness_iff t X wit ν h hX hc.2.2.1 hc.2.2.2).mpr ⟨hc.1, hc.2.1⟩)

/-! ### Completeness with high probability -/

/-- The nonces drawn uniformly: the uniform distribution on `Nonces k`. As for the sigma proofs
    (`Sigma.uniformNonces`), the sdk's `Scalar::random` is assumed to draw from it. -/
noncomputable def uniformNonces (k : ℕ) : MeasureTheory.Measure (Nonces k) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- `uniformNonces k` is a probability distribution, so the bounds on it are not vacuous. -/
instance uniformNonces_isProbabilityMeasure (k : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformNonces k) := by
  classical
  constructor
  rw [uniformNonces, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, 0, 0, 0, 0, 0⟩⟩))) (ENNReal.natCast_ne_top _)

open scoped ENNReal in
/-- A point `f(ν)` that moves by `a·H` when one nonce moves by `a` is zero with probability
    `≤ 1/ℓ`, for uniform `ν`. The move is `shift ν a`, injective in `ν`. -/
theorem shift_zero_prob {k : ℕ} (s : Set (Nonces k)) (f : Nonces k → Point)
    (shift : Nonces k → Scalar → Nonces k)
    (hinj : ∀ a, Function.Injective fun ν => shift ν a)
    (hf : ∀ ν a, f (shift ν a) = f ν + a • H)
    -- A set `s` with `hs`, not `{ν | f ν = 0}`: applying it then does not unfold `uniformNonces`.
    (hs : s = {ν | f ν = 0}) :
    uniformNonces k s ≤ 1 / (ell : ℝ≥0∞) := by
  classical
  rw [hs, uniformNonces]
  -- `(ν, a) ↦ shift ν a` is injective on `{f = 0} × Scalar`, as `f(shift ν a) = a·H` gives `a`:
  -- `|{f = 0}|·ℓ ≤ |Nonces k|`.
  have hcard := Fintype.card_le_of_injective
    (fun p : {ν // f ν = 0} × Scalar => shift p.1.1 p.2) fun p q he => by
      have ha := congrArg f he
      simp only [hf, p.1.2, q.1.2, zero_add] at ha
      have h2 := smul_left_injective Scalar H_ne_zero ha
      have h1 : p.1.1 = q.1.1 := hinj p.2 (by simpa [h2] using he)
      exact Prod.ext (Subtype.ext h1) h2
  rw [Fintype.card_prod, Fintype.card_subtype, ZMod.card] at hcard
  rw [MeasureTheory.Measure.uniformOfFinset_apply, one_div, ENNReal.le_inv_iff_mul_le,
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (by simpa using hcard)

open scoped ENNReal in
/-- If `s ⊆ s₁ ∪ s₂ ∪ s₃ ∪ s₄` and each `sᵢ` has probability `≤ 1/ℓ`, then `s` has probability
    `≤ 4/ℓ`. -/
theorem union_four_prob {k : ℕ} (s s₁ s₂ s₃ s₄ : Set (Nonces k)) (hs : s ⊆ s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (h₁ : uniformNonces k s₁ ≤ 1 / (ell : ℝ≥0∞)) (h₂ : uniformNonces k s₂ ≤ 1 / (ell : ℝ≥0∞))
    (h₃ : uniformNonces k s₃ ≤ 1 / (ell : ℝ≥0∞)) (h₄ : uniformNonces k s₄ ≤ 1 / (ell : ℝ≥0∞)) :
    uniformNonces k s ≤ 4 / (ell : ℝ≥0∞) :=
  calc _ ≤ _ := MeasureTheory.measure_mono hs
    _ ≤ uniformNonces k s₁ + uniformNonces k s₂ + uniformNonces k s₃ + uniformNonces k s₄ := by
      refine (MeasureTheory.measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (MeasureTheory.measure_union_le _ _).trans (add_le_add_left ?_ _)
      exact MeasureTheory.measure_union_le _ _
    _ ≤ 1 / ell + 1 / ell + 1 / ell + 1 / ell := by gcongr
    _ = 4 / ell := by
      rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
      norm_num

open scoped ENNReal in
/-- Over uniform nonces, `prove` fails `pointGuard` with probability `≤ 4/ℓ`, for any witness:
    each of `A`, `S`, `T_1`, `T_2` is zero with probability `≤ 1/ℓ` (`shift_zero_prob`). -/
theorem pointGuard_prob {k m : ℕ} (t : State) (X : Instance k m) (wit : Witness m) :
    uniformNonces k {ν | ¬ pointGuard (prove t X wit ν)} ≤ 4 / (ell : ℝ≥0∞) := by
  -- How `A`, `S` and `T_1`, `T_2` move: stated on their shapes, so that `prove` is not unfolded.
  have shift_nonce (b c : Point) (r a : Scalar) : (r + a) • H + b + c = r • H + b + c + a • H := by
    rw [add_smul]; abel
  have shift_commit (x r a : Scalar) : Pedersen.commit x (r + a) = Pedersen.commit x r + a • H := by
    rw [Pedersen.commit, Pedersen.commit, add_smul]; abel
  have hA := shift_zero_prob {ν | (prove t X wit ν).A = 0} (fun ν => (prove t X wit ν).A)
    (fun ν a => {ν with α := ν.α + a})
    (fun a ν ν' he => by cases ν; cases ν'; simp_all) (fun ν a => shift_nonce _ _ _ _) rfl
  have hS := shift_zero_prob {ν | (prove t X wit ν).S = 0} (fun ν => (prove t X wit ν).S)
    (fun ν a => {ν with ρ := ν.ρ + a})
    (fun a ν ν' he => by cases ν; cases ν'; simp_all) (fun ν a => shift_nonce _ _ _ _) rfl
  have hT₁ := shift_zero_prob {ν | (prove t X wit ν).T_1 = 0} (fun ν => (prove t X wit ν).T_1)
    (fun ν a => {ν with τ_1 := ν.τ_1 + a})
    (fun a ν ν' he => by cases ν; cases ν'; simp_all) (fun ν a => shift_commit _ _ _) rfl
  have hT₂ := shift_zero_prob {ν | (prove t X wit ν).T_2 = 0} (fun ν => (prove t X wit ν).T_2)
    (fun ν a => {ν with τ_2 := ν.τ_2 + a})
    (fun a ν ν' he => by cases ν; cases ν'; simp_all) (fun ν a => shift_commit _ _ _) rfl
  -- `¬ pointGuard` is one of the four points being zero.
  refine union_four_prob _ _ _ _ _ (fun ν hν => ?_) hA hS hT₁ hT₂
  simp only [pointGuard, Set.mem_ofPred_eq, Set.mem_union] at hν ⊢
  by_contra hc
  push Not at hc
  exact hν ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

open scoped ENNReal in
/-- A3.2, completeness with high probability: for a witness of `X` and `X` passing `inputGuard`,
    over uniform nonces, the honest proof fails `verify` while passing `roundGuard`, with nonzero
    `y` and `u_j`, with probability `≤ 4/ℓ`. These three conditions are in the event, not bounded:
    they depend on the challenges, which are not modeled as random. -/
theorem completeness_prob {k m : ℕ} (t : State) (X : Instance k m) (wit : Witness m)
    (h : IsRangeCommitment X wit) (hX : inputGuard X) :
    uniformNonces k {ν | ¬ verify t X (prove t X wit ν) ∧
      InnerProduct.roundGuard (prove t X wit ν).ipp ∧ (challenges t (prove t X wit ν)).y ≠ 0 ∧
        ∀ j, (challenges t (prove t X wit ν)).u j ≠ 0} ≤ 4 / (ell : ℝ≥0∞) := by
  -- `completeness_iff`: `verify ↔ pointGuard ∧ roundGuard`. So a failing `verify` with
  -- `roundGuard` means a failing `pointGuard`, bounded by `pointGuard_prob`.
  refine le_trans (MeasureTheory.measure_mono fun ν hν => ?_) (pointGuard_prob t X wit)
  obtain ⟨hv, hr, hy, hu⟩ := hν
  exact fun hp => hv ((completeness_iff t X wit ν h hX hy hu).mpr ⟨hp, hr⟩)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.RangeProof.completeness_iff' depends on axioms: [propext,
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
#print axioms ZkSdk.RangeProof.completeness_iff

/--
info: 'ZkSdk.RangeProof.completeness_failure' depends on axioms: [propext,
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
#print axioms ZkSdk.RangeProof.completeness_failure

/--
info: 'ZkSdk.RangeProof.completeness_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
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
#print axioms ZkSdk.RangeProof.completeness_prob

/--
info: 'ZkSdk.RangeProof.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.RangeProof.batch_correct

end ZkSdk.RangeProof
