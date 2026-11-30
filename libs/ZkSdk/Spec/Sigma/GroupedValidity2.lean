/-
`Spec/Sigma/GroupedValidity2.lean` - A2.4, the grouped ciphertext validity proof with two
handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertext `(C, D₁, D₂)` under the pubkeys `P₁`, `P₂` is well-formed: it
holds some amount `x` with one randomness `r` for both handles.
- instance `X = [P₁, P₂, C, D₁, D₂]`;
- witness `[r, x]`: the randomness and the amount;
- constraints `[r·H + x·G, r·P₁, r·P₂] = [C, D₁, D₂]`.
Why: `C = x·G + r·H` and `Dᵢ = r·Pᵢ` make `(C, Dᵢ)` the encryption of `x` under `Pᵢ` with
randomness `r` (`ElGamal.encrypt`), for each `i`.

A2.4 against the spec verifier `verify`:
- correctness: the sdk's `GroupedCiphertext2HandlesValidityProof::verify` is equivalent to the
  spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/GroupedValidity2.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most two `w`;
- completeness: an honest proof for a grouped encryption passes `verify` (`completeness`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.GroupedValidity2

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The grouped ciphertext validity proof with two handles: instance `[P₁, P₂, C, D₁, D₂]`,
    witness `[r, x]`, constraints `[r·H + x·G, r·P₁, r·P₂] = [C, D₁, D₂]`. -/
def protocol : Protocol 5 2 3 where
  -- Write `[r·H + x·G, r·P₁, r·P₂]`, with `X = [P₁, P₂, C, D₁, D₂]` and `s = [r, x]`.
  lhs := fun X s => ![s 0 • H + s 1 • G, s 0 • X 0, s 0 • X 1]
  -- Write `[C, D₁, D₂]`.
  rhs := fun X => ![X 2, X 3, X 4]
  sep := Transcript.validity
  handles := some 2
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2"]
  responseLabels := ![b!"z_r", b!"z_x"]

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then the
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂`. -/
def context : Context 5 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]),
    (b!"grouped-ciphertext", [2, 3, 4])]

/-! ### Prover and verifier -/

/-- The honest proof of `X`, on the transcript after the instance. -/
def prove (t : State) (X : PointVec 5) (s y : ScalarVec 2) : Proof 2 3 :=
  protocol.prove (absorbContext context X t) X s y

/-- The verifier from the separator on, the sdk's `verify_direct` (`verify_direct_eq`,
    `Bridge/Sigma/GroupedValidity2.lean`), which A2.6 also runs: the commitment guard
    `Y_0, Y_1 ≠ 0` (not `Y_2`, the identity when `P₂` is), then `protocol.verify`. -/
def verifyDirect (t : State) (X : PointVec 5) (π : Proof 2 3) : Prop :=
  π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ protocol.verify t X π

/-- A2.4, correctness: the grouped ciphertext validity verifier the sdk's
    `GroupedCiphertext2HandlesValidityProof::verify` is proven equivalent to (`verify_eq_verify`,
    `Bridge/Sigma/GroupedValidity2.lean`). The input guard `P₁, C ≠ 0` (not `P₂`: Token-2022's
    auditor pubkey can be the identity), then `verifyDirect` on the transcript after the instance
    (`context`). -/
def verify (t : State) (X : PointVec 5) (π : Proof 2 3) : Prop :=
  X 0 ≠ 0 ∧ X 2 ≠ 0 ∧ verifyDirect (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.4, completeness: for encryptions `(C, D₁)` and `(C, D₂)` of `x` under `P₁ ≠ 0` and `P₂`
    with one randomness `r`, the honest proof passes `verify`, provided neither `C` nor the
    commitments `Y_0`, `Y_1` is the identity (which `verify` rejects). -/
theorem completeness (t : State) (P₁ P₂ : Point) (x r y_r y_x : Scalar)
    -- The input guard: `P₁` and `C = x·G + r·H` are not the identity.
    (hP₁ : P₁ ≠ 0) (hC : commit x r ≠ 0)
    -- The commitment guard: `Y_0 = y_r·H + y_x·G` is not the identity, nor is `Y_1 = y_r·P₁`,
    -- as `y_r ≠ 0` and `P₁ ≠ 0`.
    (hY₀ : y_r • H + y_x • G ≠ 0) (hy_r : y_r ≠ 0) :
    let ct₁ := encrypt P₁ x r
    let ct₂ := encrypt P₂ x r
    -- Name the instance `X = [P₁, P₂, C, D₁, D₂]`.
    let X := ![P₁, P₂, ct₁.commitment, ct₁.handle, ct₂.handle]
    verify t X (prove t X ![r, x] ![y_r, y_x]) := by
  intro ct₁ ct₂ X
  refine ⟨hP₁, ?_, ?_, ?_,
    Sigma.completeness protocol (absorbContext context X t) X ![r, x] ![y_r, y_x] ?_⟩
  all_goals simp [X, ct₁, ct₂, protocol, prove, Protocol.prove, encrypt, hP₁, hC, hY₀, hy_r]
  -- Check the constraints: `r·H + x·G = x·G + r·H`.
  rw [commit, add_comm]

/-- A2.4, correctness (batching): when the constraints fail, the batched check passes for at
    most two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 5) (Y : PointVec 3) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 2 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity2.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.GroupedValidity2.completeness

/--
info: 'ZkSdk.GroupedValidity2.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.GroupedValidity2.batch_correct

end ZkSdk.GroupedValidity2
