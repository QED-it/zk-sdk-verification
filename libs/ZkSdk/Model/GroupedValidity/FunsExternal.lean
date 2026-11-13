-- External-function bridge for the `GroupedValidity` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Here: the array and chunk iterators, `Option::and_then`, `slice::first`, point identity,
-- clone and `ct_eq`, `IsIdentity`, scalar `ONE` and `neg`, the multiscalar multiplications, and
-- the pod lengths.
-- Opaque (not `axiom`): randomness.
import ZkSdk.Model.GroupedValidity.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `msm` and point equality are noncomputable. -/
noncomputable section

/-! ### Iterators and `Option` -/

@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize} :
    Array T N → Result (core.array.iter.IntoIter T N) := fun a => ok a.val

@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize} :
    core.array.iter.IntoIter T N → Result (Option T × core.array.iter.IntoIter T N)
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

/-- Panics on a zero size, as Rust's `chunks` does. -/
@[rust_fun "core::slice::{[@T]}::chunks"]
def core.slice.Slice.chunks {T : Type} (s : Slice T) (size : Std.Usize) :
    Result (core.slice.iter.Chunks T) :=
  if size.val = 0 then fail .panic else ok ⟨s, size⟩

/-- The next `size` items, or fewer at the end. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next"]
def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type}
    (c : core.slice.iter.Chunks T) : Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if c.rest.val.isEmpty then ok (none, c)
  else
    let head := Slice.from (c.rest.val.take c.size.val)
      (by simp only [List.length_take]; have := c.rest.property; omega)
    let tail := Slice.from (c.rest.val.drop c.size.val)
      (by simp only [List.length_drop]; have := c.rest.property; omega)
    ok (some head, ⟨tail, c.size⟩)

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type} (s : Slice T) : Result (Option T) := ok s.val.head?

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type} (fn : core.ops.function.FnOnce F T (Option U)) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => fn.call_once f x

/-! ### Curve -/

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::RistrettoPoint>}::identity"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result Point := ok 0

@[rust_fun
  "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::RistrettoPoint>}::clone"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone.clone :
    Point → Result Point := ok

@[rust_fun
  "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::CompressedRistretto>}::clone"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.CoreCloneClone.clone :
    CompressedPoint → Result CompressedPoint := ok

@[rust_fun
  "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::RistrettoPoint>}::ct_eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq :
    Point → Point → Result subtle.Choice := liftFun2 (fun a b => decide (a = b))

/-- `self.ct_eq(&T::identity())`, as dalek's blanket impl. -/
@[rust_fun
  "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ct : subtle.ConstantTimeEq T) (id : curve25519_dalek.traits.Identity T) (x : T) :
    Result Bool := do
  let i ← id.identity
  ct.ct_eq x i

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE"]
def curve25519_dalek.scalar.Scalar.ONE : Result Scalar := ok 1

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Neg<&'0 curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg"]
def Shared0Scalar.Insts.CoreOpsArithNegScalar.neg : Scalar → Result Scalar := liftFun1 (- ·)

/-! ### Multiscalar multiplication -/

/-- As in `Model/Pedersen/FunsExternal.lean`: dalek's exact-`size_hint` assertion is the
    length check on the exact-size iterators the sdk passes. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::multiscalar_mul"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
    {I J Clause0_Item Clause0_IntoIter Clause2_Item Clause2_IntoIter : Type}
    (ii : core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
    (bi : core.borrow.Borrow Clause0_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J Clause2_Item Clause2_IntoIter)
    (bj : core.borrow.Borrow Clause2_Item Point) (scalars : I) (points : J) : Result Point := do
  let ss ← collect ii bi.borrow scalars
  let ps ← collect ij bj.borrow points
  if ss.length = ps.length then ok (msm ss ps) else fail .panic

/-- `none` if a point is `none`, else the sum; unequal lengths panic, as in `multiscalar_mul`. -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::VartimeMultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::optional_multiscalar_mul"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul
    {I J Clause0_Item Clause0_IntoIter Clause2_IntoIter : Type}
    (ii : core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
    (bi : core.borrow.Borrow Clause0_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J (Option Point) Clause2_IntoIter)
    (scalars : I) (points : J) : Result (Option Point) := do
  let ss ← collect ii bi.borrow scalars
  let ps ← collect ij ok points
  if ss.length ≠ ps.length then fail .panic
  else ok ((ps.mapM id).map (msm ss))

/-- A list, drained front to back: the points `vartime_multiscalar_mul` wraps in `Some`. -/
def listIntoIterator (T : Type) : core.iter.traits.collect.IntoIterator (List T) T (List T) where
  iteratorInst := {
    next := fun
      | [] => ok (none, [])
      | x :: xs => ok (some x, xs) }
  into_iter := ok

/-- dalek's default: `optional_multiscalar_mul` on the points wrapped in `Some`, then `expect`,
    which cannot fail. -/
@[trait_default, rust_fun
  "curve25519_dalek::traits::VartimeMultiscalarMul::vartime_multiscalar_mul"]
def curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
    {Self I J P Clause1_Item Clause1_IntoIter Clause3_Item Clause3_IntoIter : Type}
    (inst : curve25519_dalek.traits.VartimeMultiscalarMul Self P)
    (ii : core.iter.traits.collect.IntoIterator I Clause1_Item Clause1_IntoIter)
    (bi : core.borrow.Borrow Clause1_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J Clause3_Item Clause3_IntoIter)
    (bj : core.borrow.Borrow Clause3_Item P) (_ : core.clone.Clone P)
    (scalars : I) (points : J) : Result P := do
  let ps ← collect ij bj.borrow points
  let r ← inst.optional_multiscalar_mul ii bi (listIntoIterator (Option P)) scalars
    (ps.map some)
  match r with
  | some p => ok p
  | none => fail .panic

/-! ### Pod lengths -/

@[rust_const "solana_zk_sdk_pod::UNIT_LEN"]
def solana_zk_sdk_pod.UNIT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::RISTRETTO_POINT_LEN"]
def solana_zk_sdk_pod.RISTRETTO_POINT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::SCALAR_LEN"]
def solana_zk_sdk_pod.SCALAR_LEN : Result Std.Usize := ok 32#usize

/-! ### Randomness (the prover's; off the verify path) -/

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

@[rust_fun "rand_core::{rand_core::CryptoRngCore<@T>}::as_rngcore"]
opaque rand_core.CryptoRngCore.Blanket.as_rngcore {T : Type} (_ : rand_core.CryptoRng T)
    (_ : rand_core.RngCore T) :
  T → Result (Dyn (fun d => rand_core.RngCore d) × (Dyn (fun d => rand_core.RngCore d) → T))

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::try_fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.try_fill_bytes :
  rand_core.os.OsRng → Slice Std.U8 →
    Result (core.result.Result Unit rand_core.error.Error × rand_core.os.OsRng × Slice Std.U8)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.fill_bytes :
  rand_core.os.OsRng → Slice Std.U8 → Result (rand_core.os.OsRng × Slice Std.U8)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u64"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u64 :
  rand_core.os.OsRng → Result (Std.U64 × rand_core.os.OsRng)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u32"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u32 :
  rand_core.os.OsRng → Result (Std.U32 × rand_core.os.OsRng)

/-! ### The crate's own opaque items -/

/-- The proofs' own serialisation: off the verify path (`opaque_extra` in `scopes/ZkSdk.toml`). -/
opaque solana_zk_sdk.sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof.to_bytes :
  sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof →
    Result (Array Std.U8 160#usize)

opaque solana_zk_sdk.sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof.to_bytes :
  sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof →
    Result (Array Std.U8 192#usize)

end
