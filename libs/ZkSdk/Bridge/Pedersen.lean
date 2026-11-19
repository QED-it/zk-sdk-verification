-- A1.1, A1.2 on the extracted code: `Pedersen::with` computes `commit`, `Pedersen::new` is
-- `commit` under a fresh opening, and the commitment `Add`, `Sub` and `Mul` are point `+`, `-`
-- and `•`.
-- Only refinements are proven here: each Rust function equals its spec counterpart. The
-- properties (homomorphism, binding) are stated once, on the spec, in `Spec/Pedersen.lean`, and
-- hold on the Rust by rewriting with these equalities.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Pedersen.Funs
import ZkSdk.Spec.Pedersen

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve ZkSdk.Model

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

/-! ### Commitment constructors

`Pedersen::with` and `Pedersen::new` equal the spec's `commit`. `with` takes the opening as
input; `new` draws it with `PedersenOpening::new_rand`, opaque in the model. -/

/-- A1.1, refinement: `Pedersen::with` commits to `x` with opening `r`, `x·G + r·H`. -/
theorem ZkSdk.Pedersen.with_eq_commit {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (x r : Scalar)
    (hx : into.into amount = ok x) :
    encryption.pedersen.Pedersen.with into amount r = ok (commit x r) := by
  simp [encryption.pedersen.Pedersen.with, hx, encryption.pedersen.PedersenOpening.get_scalar,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT, msm, commit]

/-- A1.1, refinement: `Pedersen::new` commits to `x` with the opening `r` drawn by
    `PedersenOpening::new_rand`, and returns both. -/
theorem ZkSdk.Pedersen.new_eq_commit {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (x : Scalar)
    (hx : into.into amount = ok x) :
    encryption.pedersen.Pedersen.new into amount =
      (do let r ← encryption.pedersen.PedersenOpening.new_rand
          ok (commit x r, r)) := by
  simp [encryption.pedersen.Pedersen.new, with_eq_commit into amount x _ hx]

/-! ### Commitment operations

Each Rust commitment operation equals its spec operation. A `PedersenCommitment` is a `Point`,
so it suffices that the Rust point and scalar operations are the group and module laws of
`Interface/Curve.lean`, which the spec uses. -/

/-- A1.1, refinement: the commitment `Add` is point `+`. -/
@[simp] theorem ZkSdk.Pedersen.commitment_add (a b : Point) :
    Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add
      a b = ok (a + b) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add,
    Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add]

/-- A1.1, refinement: the commitment `Sub` is point `-`. -/
@[simp] theorem ZkSdk.Pedersen.commitment_sub (a b : Point) :
    Shared0PedersenCommitment.Insts.CoreOpsArithSubSharedBPedersenCommitmentPedersenCommitment.sub
      a b = ok (a - b) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithSubSharedBPedersenCommitmentPedersenCommitment.sub,
    Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub]

/-- A1.1, refinement: the commitment `Mul` by a scalar `k` (`c * k`) is `k • c`. -/
@[simp] theorem ZkSdk.Pedersen.commitment_mul_scalar (c : Point) (k : Scalar) :
    Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBScalarPedersenCommitment.mul c k =
      ok (k • c) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBScalarPedersenCommitment.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul]

/-- A1.1, refinement: the scalar `Mul` of a commitment (`k * c`) is `k • c`. -/
@[simp] theorem ZkSdk.Pedersen.scalar_mul_commitment (k : Scalar) (c : Point) :
    Shared0Scalar.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul k c =
      ok (k • c) := by
  simp [Shared0Scalar.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul]

/-- A1.1, refinement: the commitment `Mul` by a `u64` `n` (`c * n`) is `n • c`, `n` read as a
    scalar. -/
@[simp] theorem ZkSdk.Pedersen.commitment_mul_u64 (c : Point) (n : Std.U64) :
    Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBU64PedersenCommitment.mul c n =
      ok (ofNat n.val • c) := by
  simp [Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBU64PedersenCommitment.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

/-- A1.1, refinement: the `u64` `Mul` of a commitment (`n * c`) is `n • c`, `n` read as a
    scalar. -/
@[simp] theorem ZkSdk.Pedersen.u64_mul_commitment (n : Std.U64) (c : Point) :
    Shared0U64.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul n c =
      ok (ofNat n.val • c) := by
  simp [Shared0U64.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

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
info: 'ZkSdk.Pedersen.new_eq_commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.new_eq_commit

/--
info: 'ZkSdk.Pedersen.commitment_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 instAddCommGroupPoint]
-/
#guard_msgs (whitespace := lax) in #print axioms ZkSdk.Pedersen.commitment_add

/--
info: 'ZkSdk.Pedersen.commitment_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 instAddCommGroupPoint]
-/
#guard_msgs (whitespace := lax) in #print axioms ZkSdk.Pedersen.commitment_sub

/--
info: 'ZkSdk.Pedersen.commitment_mul_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.commitment_mul_scalar

/--
info: 'ZkSdk.Pedersen.scalar_mul_commitment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.scalar_mul_commitment

/--
info: 'ZkSdk.Pedersen.commitment_mul_u64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.commitment_mul_u64

/--
info: 'ZkSdk.Pedersen.u64_mul_commitment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.u64_mul_commitment
