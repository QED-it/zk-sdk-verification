-- A1.1, A1.2 on the extracted code: `Pedersen::with` computes `commit`, and `Add` is point `+`.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Pedersen.Funs
import ZkSdk.Spec.Pedersen

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve

namespace ZkSdk.Bridge

/-- `multiscalar_mul` over two arrays of one length is the interface's `msm`. -/
@[simp] theorem multiscalar_mul_array {n : Usize} (ss : Array Scalar n) (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _) ss ps = ok (msm ss.val ps.val) := by
  simp [curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul,
    collect, SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Shared0T.Insts.CoreBorrowBorrow.borrow]

/-- The commitment `Add` is the interface's point `+`. -/
@[simp] theorem commitment_add (a b : Point) :
    Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add
      a b = ok (a + b) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add,
    Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add]

end ZkSdk.Bridge

/-- A1.1, refinement: `Pedersen::with` commits to `x` with opening `r`, `x·G + r·H`. -/
theorem ZkSdk.Pedersen.with_eq_commit {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (x r : Scalar)
    (hx : into.into amount = ok x) :
    encryption.pedersen.Pedersen.with into amount r = ok (commit x r) := by
  simp [encryption.pedersen.Pedersen.with, hx, encryption.pedersen.PedersenOpening.get_scalar,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT, msm, commit]

/-- A1.1, homomorphism: the Rust `Add` of two `Pedersen::with` commitments commits to the
    summed value and opening. -/
theorem ZkSdk.Pedersen.with_add {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (a₁ a₂ : T) (x₁ x₂ r₁ r₂ : Scalar)
    (h₁ : into.into a₁ = ok x₁) (h₂ : into.into a₂ = ok x₂) :
    (do let c₁ ← encryption.pedersen.Pedersen.with into a₁ r₁
        let c₂ ← encryption.pedersen.Pedersen.with into a₂ r₂
        Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add
          c₁ c₂) = ok (commit (x₁ + x₂) (r₁ + r₂)) := by
  simp [with_eq_commit, h₁, h₂, commit_add]

/-- A1.2, refinement: two openings of one `Pedersen::with` commitment to distinct values give
    `log_G H`. -/
theorem ZkSdk.Pedersen.with_binding_reduction {T : Type}
    {into : core.convert.Into T curve25519_dalek.scalar.Scalar} {a a' : T} {x x' r r' : Scalar}
    (hx : into.into a = ok x) (hx' : into.into a' = ok x')
    (heq : encryption.pedersen.Pedersen.with into a r = encryption.pedersen.Pedersen.with into a' r')
    (hne : x ≠ x') : r ≠ r' ∧ H = ((x' - x) / (r - r')) • G :=
  pedersen_binding_reduction rfl (by simpa [with_eq_commit, hx, hx', IsCommitment] using heq) hne

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Pedersen.with_eq_commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.with_eq_commit

/--
info: 'ZkSdk.Pedersen.with_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.with_add
