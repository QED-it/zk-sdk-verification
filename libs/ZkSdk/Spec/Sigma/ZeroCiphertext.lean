/-
`Spec/Sigma/ZeroCiphertext.lean` - A2.3, the zero-ciphertext proof.
Target: `Sigma` (`targets.toml`).

Statement: the ciphertext `(C, D)` under the pubkey `P` encrypts `0`.
- instance `X = [P, C, D]`;
- witness `[s]`, the secret key of `P`;
- constraints `[s·P, s·D] = [H, C]`.
Why: `s·P = H` makes `s` the key of `P`, and then `s·D = C` makes the decryption
`C - s·D = 0·G` (`ElGamal.decrypt`).

A2.3 against the spec verifier `verify`:
- correctness: the sdk's `ZeroCiphertextProof::verify` is equivalent to the spec's `verify`
  (`verify_eq_verify`, `Bridge/Sigma/ZeroCiphertext.lean`); `batch_correct` relates its batched
  check to the constraints: a wrong proof passes it for at most one `w`;
- completeness holds with high probability only: an honest proof of an encryption of `0` passes
  `verify` if it passes the commitment guard (`completeness_of_commitmentGuard`), which fails for
  some nonces (`not_perfect_completeness`) with probability `≤ 1/ℓ` (`completeness_whp`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.ZeroCiphertext

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The zero-ciphertext proof: instance `[P, C, D]`, witness `[s]`, constraints
    `[s·P, s·D] = [H, C]`. -/
def protocol : Protocol 3 1 2 where
  -- Write `[s·P, s·D]`, with `X = [P, C, D]`.
  lhs := fun X s => ![s 0 • X 0, s 0 • X 2]
  -- Write `[H, C]`.
  rhs := fun X => ![H, X 1]
  sep := Transcript.zeroCiphertext
  commitmentLabels := ![b!"Y_P", b!"Y_D"]
  responseLabels := ![b!"z"]

/-- The relation the proof shows, on the instance `X = [P, C, D]` and the witness `s = [s]`: `s`
    is the key of `P`, and `(C, D)` decrypts to `0·G = 0` under `s`. -/
def IsZeroCiphertext (X : PointVec 3) (s : ScalarVec 1) : Prop :=
  IsKeypair ⟨X 0, s 0⟩ ∧ decrypt (s 0) (X 1, X 2) = 0

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: `C` and `D` as one message,
    their concatenation `C ‖ D`. -/
def context : Context 3 where
  entries := [(b!"pubkey", [0]), (b!"ciphertext", [1, 2])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s]` and the nonce `y = [y]`, on the transcript
    after the instance absorption. -/
def prove (t : State) (X : PointVec 3) (s y : ScalarVec 1) : Proof 1 2 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P, C, D ≠ 0`. -/
def inputGuard (X : PointVec 3) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0

/-- The commitment guard: `Y_P ≠ 0`. It implies `Y_D ≠ 0` for the honest proof: `y ≠ 0` (as
    `Y_P = y·P ≠ 0`) and `D ≠ 0` (input guard). -/
def commitmentGuard (π : Proof 1 2) : Prop := π.Y 0 ≠ 0

/-- The zero-ciphertext verifier: `inputGuard`, `commitmentGuard`, then `protocol.verify` on the
    transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 3) (π : Proof 1 2) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.3, completeness under the commitment guard: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof passes `verify` if it passes the
    commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 3) (s y : ScalarVec 1)
    -- `s` is a witness for `X`.
    (h : IsZeroCiphertext X s)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X s y)) :
    verify t X (prove t X s y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩
  -- Check the constraints: `s·P = H` and `C = s·D` (decryption).
  obtain ⟨⟨-, hP⟩, hD⟩ := h
  rw [decrypt, sub_eq_zero] at hD
  ext i
  fin_cases i <;> simp_all [protocol]

/-- A2.3, completeness is not perfect: for an instance `X` and a witness `s` in the relation that
    pass the input guard, the nonce `y = 0` makes the honest proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 3) (s : ScalarVec 1)
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : IsZeroCiphertext X s) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s 0) := by
  -- The nonce `y = 0` gives `Y_P = 0·P = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1 ?_
  simp [prove, Protocol.prove, protocol]

open Classical in
/-- A2.3, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` for at most one of the
    `ℓ` nonces, a probability `≤ 1/ℓ` for a uniform nonce. -/
theorem completeness_whp (t : State) (X : PointVec 3) (s : ScalarVec 1)
    (h : IsZeroCiphertext X s) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 1 => ¬ verify t X (prove t X s y)).card ≤ 1 := by
  -- A set of nonces all equal to `0` has at most one element.
  have key : ∀ {α : Type} [Fintype α] (q : α → Prop) [DecidablePred q] (a : α),
      (∀ x, q x → x = a) → (Finset.univ.filter q).card ≤ 1 :=
    fun q _ a hq => Finset.card_le_one.mpr fun x hx x' hx' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      rw [hq x hx, hq x' hx']
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard, `Y_P = y·P = 0`, so `y = 0` as `P ≠ 0`.
  refine key _ 0 fun y hv => ?_
  by_contra hy0
  refine hv (completeness_of_commitmentGuard t X s y h hX ?_)
  have : y 0 ≠ 0 := fun h0 => hy0 (by ext i; fin_cases i; simpa using h0)
  simp [commitmentGuard, prove, Protocol.prove, protocol, hX.1, this]

/-- A2.3, correctness (batching): when the constraints fail, the batched check passes for at
    most one of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 3) (Y : PointVec 2) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 1 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ZeroCiphertext.completeness_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.ZeroCiphertext.completeness_of_commitmentGuard

/--
info: 'ZkSdk.ZeroCiphertext.not_perfect_completeness' depends on axioms:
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
#print axioms ZkSdk.ZeroCiphertext.not_perfect_completeness

/--
info: 'ZkSdk.ZeroCiphertext.completeness_whp' depends on axioms:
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
#print axioms ZkSdk.ZeroCiphertext.completeness_whp

/--
info: 'ZkSdk.ZeroCiphertext.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ZeroCiphertext.batch_correct

end ZkSdk.ZeroCiphertext
