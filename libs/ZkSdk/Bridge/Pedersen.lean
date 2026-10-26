-- A1.1, A1.2 on the extracted code: `Pedersen::with` computes `commit`, and `Add` is point `+`.
-- Only refinements are proven here: each Rust function equals its spec counterpart. The
-- properties (homomorphism, binding) are stated once, on the spec, in `Spec/Pedersen.lean`, and
-- hold on the Rust by rewriting with these equalities.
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

end ZkSdk.Bridge

/-- A1.1, refinement: `Pedersen::with` commits to `x` with opening `r`, `x·G + r·H`. -/
theorem ZkSdk.Pedersen.with_eq_commit {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (x r : Scalar)
    (hx : into.into amount = ok x) :
    encryption.pedersen.Pedersen.with into amount r = ok (commit x r) := by
  simp [encryption.pedersen.Pedersen.with, hx, encryption.pedersen.PedersenOpening.get_scalar,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT, msm, commit]

/-- A1.1, refinement: the commitment `Add` is the spec's commitment `+`.
    In the spec, a `PedersenCommitment` is a `Point`, whose `+` is the group law of
    `Interface/Curve.lean`. -/
@[simp] theorem ZkSdk.Pedersen.commitment_add (a b : Point) :
    Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add
      a b = ok (a + b) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add,
    Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add]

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
info: 'ZkSdk.Pedersen.commitment_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 instAddCommGroupPoint]
-/
#guard_msgs (whitespace := lax) in #print axioms ZkSdk.Pedersen.commitment_add
