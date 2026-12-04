/-
`Spec/Sigma/PubkeyValidity.lean` - A2.8, the pubkey validity proof.
Target: `Sigma` (`targets.toml`).

Statement: the prover knows the secret key `s` of the pubkey `P`.
- instance `X = [P]`;
- witness `[s⁻¹]`: the inverse of the secret key of `P`;
- constraint `[s⁻¹·H] = [P]`.
Why: `s⁻¹·H = P` is `s·P = H` (`ElGamal.IsKeypair`) for `s ≠ 0`.

A2.8 against the spec verifier `verify`:
- correctness: the sdk's `PubkeyValidityProof::verify` is equivalent to the spec's `verify`
  (`verify_eq_verify`, `Bridge/Sigma/PubkeyValidity.lean`); `batch_correct` relates its check to the
  constraint: with one constraint there is no batching, so a wrong proof never passes it;
- completeness holds with high probability only: an honest proof for a well-formed keypair passes
  `verify` if it passes the commitment guard (`completeness_of_commitmentGuard`), which fails for
  some nonces (`not_perfect_completeness`) with probability `≤ 1/ℓ` (`completeness_whp`).

The sdk neither absorbs `z` nor draws `w` (`Spec/Sigma/Protocol.lean`): `protocol.verify` still
decides as it does, since `batch` ignores `w` at `m = 1`.
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.PubkeyValidity

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The pubkey validity proof: instance `[P]`, witness `[s⁻¹]`, constraint `[s⁻¹·H] = [P]`. -/
def protocol : Protocol 1 1 1 where
  -- Write `[s⁻¹·H]`, with `s = [s⁻¹]`.
  lhs := fun _ s => ![s 0 • H]
  -- Write `[P]`, with `X = [P]`.
  rhs := fun X => ![X 0]
  sep := Transcript.pubkey
  commitmentLabels := ![b!"Y"]
  -- Label `z`, which the sdk never absorbs.
  responseLabels := ![b!"z"]

/-- The relation the proof shows, on the instance `X = [P]` and the witness `s = [s⁻¹]`:
    `s⁻¹·H = P`. With `P ≠ 0` (input guard), `s ≠ 0`, so `(P, s)` is a valid keypair
    (`IsKeypair`: `s·P = H`). -/
def IsValidPubkey (X : PointVec 1) (s : ScalarVec 1) : Prop :=
  s 0 • H = X 0

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it. -/
def context : Context 1 where
  entries := [(b!"pubkey", [0])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s⁻¹]` and the nonce `y = [y]`, on the
    transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 1) (s y : ScalarVec 1) : Proof 1 1 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P ≠ 0`. -/
def inputGuard (X : PointVec 1) : Prop := X 0 ≠ 0

/-- The commitment guard: `Y ≠ 0`. -/
def commitmentGuard (π : Proof 1 1) : Prop := π.Y 0 ≠ 0

/-- The pubkey validity verifier: `inputGuard`, `commitmentGuard`, then `protocol.verify` on the
    transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 1) (π : Proof 1 1) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.8, completeness under the commitment guard: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof passes `verify` if it passes the
    commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 1) (s y : ScalarVec 1)
    -- `s` is a witness for `X`.
    (h : IsValidPubkey X s)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X s y)) :
    verify t X (prove t X s y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩
  -- Check the constraint: `s⁻¹·H = P`.
  simp [protocol]
  exact h

/-- A2.8, completeness is not perfect: for an instance `X` and a witness `s` in the relation that
    pass the input guard, the nonce `y = 0` makes the honest proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 1) (s : ScalarVec 1)
    -- The witness satisfies the constraint, and the input guard holds (unused in the proof).
    (_h : IsValidPubkey X s) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s 0) := by
  -- The nonce `y = 0` gives `Y = 0·H = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1 ?_
  simp [prove, Protocol.prove, protocol]

open Classical in
/-- A2.8, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` for at most one of the
    `ℓ` nonces, a probability `≤ 1/ℓ` for a uniform nonce. -/
theorem completeness_whp (t : State) (X : PointVec 1) (s : ScalarVec 1)
    (h : IsValidPubkey X s) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 1 => ¬ verify t X (prove t X s y)).card ≤ 1 := by
  -- A set of nonces all equal to `0` has at most one element.
  have key : ∀ {α : Type} [Fintype α] (q : α → Prop) [DecidablePred q] (a : α),
      (∀ x, q x → x = a) → (Finset.univ.filter q).card ≤ 1 :=
    fun q _ a hq => Finset.card_le_one.mpr fun x hx x' hx' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      rw [hq x hx, hq x' hx']
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard, `Y = y·H = 0`, so `y = 0` as `H ≠ 0`.
  refine key _ 0 fun y hv => ?_
  by_contra hy0
  refine hv (completeness_of_commitmentGuard t X s y h hX ?_)
  have : y 0 ≠ 0 := fun h0 => hy0 (by ext i; fin_cases i; simpa using h0)
  simp [commitmentGuard, prove, Protocol.prove, protocol, H_ne_zero, this]

/-- A2.8, correctness (batching): when the constraint fails, the check passes for no `w`: with
    one constraint, `batch` is the constraint itself. -/
theorem batch_correct (X : PointVec 1) (Y : PointVec 1) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card = 0 :=
  Nat.le_zero.mp (Sigma.batch_correct protocol X Y c z h)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PubkeyValidity.completeness_of_commitmentGuard' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PubkeyValidity.completeness_of_commitmentGuard

/--
info: 'ZkSdk.PubkeyValidity.not_perfect_completeness' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PubkeyValidity.not_perfect_completeness

/--
info: 'ZkSdk.PubkeyValidity.completeness_whp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms ZkSdk.PubkeyValidity.completeness_whp

/--
info: 'ZkSdk.PubkeyValidity.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.PubkeyValidity.batch_correct

end ZkSdk.PubkeyValidity
