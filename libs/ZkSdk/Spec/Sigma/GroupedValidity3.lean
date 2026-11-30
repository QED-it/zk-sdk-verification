/-
`Spec/Sigma/GroupedValidity3.lean` - A2.5, the grouped ciphertext validity proof with three
handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertext `(C, D₁, D₂, D₃)` under the pubkeys `P₁`, `P₂`, `P₃` is
well-formed: it holds some amount `x` with one randomness `r` for all three handles.
- instance `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]`;
- witness `[r, x]`: the randomness and the amount;
- constraints `[r·H + x·G, r·P₁, r·P₂, r·P₃] = [C, D₁, D₂, D₃]`.
Why: `C = x·G + r·H` and `Dᵢ = r·Pᵢ` make `(C, Dᵢ)` the encryption of `x` under `Pᵢ` with
randomness `r` (`ElGamal.encrypt`), for each `i`.

A2.5 against the spec verifier `verify`:
- correctness: the sdk's `GroupedCiphertext3HandlesValidityProof::verify` is equivalent to the
  spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/GroupedValidity3.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most three `w`;
- completeness: an honest proof for a grouped encryption passes `verify` (`completeness`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.GroupedValidity3

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The grouped ciphertext validity proof with three handles: instance
    `[P₁, P₂, P₃, C, D₁, D₂, D₃]`, witness `[r, x]`, constraints
    `[r·H + x·G, r·P₁, r·P₂, r·P₃] = [C, D₁, D₂, D₃]`. -/
def protocol : Protocol 7 2 4 where
  -- Write `[r·H + x·G, r·P₁, r·P₂, r·P₃]`, with `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]` and
  -- `s = [r, x]`.
  lhs := fun X s => ![s 0 • H + s 1 • G, s 0 • X 0, s 0 • X 1, s 0 • X 2]
  -- Write `[C, D₁, D₂, D₃]`.
  rhs := fun X => ![X 3, X 4, X 5, X 6]
  sep := Transcript.validity
  handles := some 3
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"]
  responseLabels := ![b!"z_r", b!"z_x"]

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: the three pubkeys, then the
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂ ‖ D₃`. -/
def context : Context 7 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]), (b!"third-pubkey", [2]),
    (b!"grouped-ciphertext", [3, 4, 5, 6])]

/-! ### Prover and verifier -/

/-- The honest proof of `X`, on the transcript after the instance. -/
def prove (t : State) (X : PointVec 7) (s y : ScalarVec 2) : Proof 2 4 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P₁, P₂, C ≠ 0` (not `P₃`: Token-2022's auditor pubkey can be the
    identity). -/
def inputGuard (X : PointVec 7) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 3 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2 ≠ 0` (not `Y_3`, the identity when `P₃` is). -/
def commitmentGuard (π : Proof 2 4) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0

/-- The verifier from the separator on, the sdk's `verify_direct` (`verify_direct_eq`,
    `Bridge/Sigma/GroupedValidity3.lean`), which A2.6 also runs: `commitmentGuard`, then
    `protocol.verify`. -/
def verifyDirect (t : State) (X : PointVec 7) (π : Proof 2 4) : Prop :=
  commitmentGuard π ∧ protocol.verify t X π

/-- A2.5, correctness: the grouped ciphertext validity verifier the sdk's
    `GroupedCiphertext3HandlesValidityProof::verify` is proven equivalent to (`verify_eq_verify`,
    `Bridge/Sigma/GroupedValidity3.lean`). `inputGuard`, then `verifyDirect` on the transcript
    after the instance (`context`). -/
def verify (t : State) (X : PointVec 7) (π : Proof 2 4) : Prop :=
  inputGuard X ∧ verifyDirect (absorbContext context X t) X π

/-! ### Properties -/

/-- The instance `[P₁, P₂, P₃, C, D₁, D₂, D₃]` of a grouped encryption of `x` under `P₁`, `P₂`
    and `P₃` with one randomness `r`: `(C, Dᵢ) = encrypt Pᵢ x r` for each `i`. -/
def encryptionInstance (P₁ P₂ P₃ : Point) (x r : Scalar) : PointVec 7 :=
  ![P₁, P₂, P₃, (encrypt P₁ x r).commitment, (encrypt P₁ x r).handle, (encrypt P₂ x r).handle,
    (encrypt P₃ x r).handle]

/-- A2.5, completeness: for a grouped encryption `X` of `x` with one randomness `r`, the honest
    proof passes `verify`, provided it passes the input and commitment guards. -/
theorem completeness (t : State) (P₁ P₂ P₃ : Point) (x r : Scalar) (y : ScalarVec 2)
    (X : PointVec 7)
    -- `X` is a grouped encryption of `x` with randomness `r`.
    (h : X = encryptionInstance P₁ P₂ P₃ x r)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X ![r, x] y)) :
    verify t X (prove t X ![r, x] y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X _ y ?_⟩
  -- Check the constraints: `r·H + x·G = x·G + r·H`.
  subst h
  ext i
  fin_cases i <;> simp [encryptionInstance, protocol, encrypt, commit, add_comm]

/-- A2.5, correctness (batching): when the constraints fail, the batched check passes for at
    most three of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 7) (Y : PointVec 4) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 3 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity3.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.GroupedValidity3.completeness

/--
info: 'ZkSdk.GroupedValidity3.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.GroupedValidity3.batch_correct

end ZkSdk.GroupedValidity3
