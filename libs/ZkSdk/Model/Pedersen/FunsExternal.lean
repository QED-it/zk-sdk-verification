-- External-function bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Every curve25519-dalek and `subtle` external is bound to `ZkSdk.Interface.Curve`, so the
-- model computes with the interface's arithmetic and encodings, `G`, `*H` and
-- `multiscalar_mul` included. Formatting, randomness and `Option::map` stay uninterpreted,
-- keeping the template signature verbatim as `opaque` rather than `axiom`: `Interface/`
-- holds the development's axioms, and an uninterpreted function proves nothing either way.
import Aeneas
import ZkSdk.Model.Pedersen.Types
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `G`, `H`, `msm` and point equality are noncomputable. -/
noncomputable section

@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T := ok

@[rust_fun
  "core::fmt::builders::{core::fmt::builders::DebugTuple<'a, 'b>}::field"]
opaque core.fmt.builders.DebugTuple.field
  :
  core.fmt.builders.DebugTuple → Dyn (fun _dyn => core.fmt.Debug _dyn) →
    Result (core.fmt.builders.DebugTuple × (core.fmt.builders.DebugTuple →
    core.fmt.builders.DebugTuple) × (core.fmt.builders.DebugTuple →
    core.fmt.builders.DebugTuple → (core.fmt.builders.DebugTuple ×
    core.fmt.builders.DebugTuple)))

@[rust_fun
  "core::fmt::builders::{core::fmt::builders::DebugTuple<'a, 'b>}::finish"]
opaque core.fmt.builders.DebugTuple.finish
  :
  core.fmt.builders.DebugTuple → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.builders.DebugTuple ×
    (core.fmt.builders.DebugTuple → core.fmt.builders.DebugTuple))

@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple"]
opaque core.fmt.Formatter.debug_tuple
  :
  core.fmt.Formatter → Str → Result (core.fmt.builders.DebugTuple ×
    (core.fmt.builders.DebugTuple → core.fmt.Formatter))

@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
opaque Str.Insts.CoreFmtDebug.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

@[rust_fun "core::option::{core::option::Option<@T>}::map"]
opaque core.option.Option.map
  {T : Type} {U : Type} {F : Type} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) :
  Option T → F → Result (Option U)

@[rust_const "curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT"]
def curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT
  : Result curve25519_dalek.ristretto.RistrettoPoint := ok G

/-! ### Scalar arithmetic: `Scalar` is `ZMod ell`, so the field operations. -/

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar →
    Result curve25519_dalek.scalar.Scalar := liftFun2 (· * ·)

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Mul<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar →
    Result curve25519_dalek.scalar.Scalar := liftFun2 (· * ·)

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar →
    Result curve25519_dalek.scalar.Scalar := liftFun2 (· * ·)

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Add<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar →
    Result curve25519_dalek.scalar.Scalar := liftFun2 (· + ·)

@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Sub<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub"]
def Shared0Scalar.Insts.CoreOpsArithSubSharedAScalarScalar.sub :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar →
    Result curve25519_dalek.scalar.Scalar := liftFun2 (· - ·)

@[rust_fun
  "curve25519_dalek::scalar::{core::default::Default<curve25519_dalek::scalar::Scalar>}::default"]
def curve25519_dalek.scalar.Scalar.Insts.CoreDefaultDefault.default
  : Result curve25519_dalek.scalar.Scalar := ok 0

@[rust_fun
  "curve25519_dalek::scalar::{core::convert::From<curve25519_dalek::scalar::Scalar, u64>}::from"]
def curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from
  : Std.U64 → Result curve25519_dalek.scalar.Scalar := liftFun1 (fun n => ofNat n.val)

@[rust_fun
  "curve25519_dalek::scalar::{core::clone::Clone<curve25519_dalek::scalar::Scalar>}::clone"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar := ok

/-- Overwrites with zero; the model has no memory to wipe. -/
@[rust_fun
  "curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize"]
def curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar := fun _ => ok 0

@[rust_fun
  "curve25519_dalek::scalar::{subtle::ConstantTimeEq<curve25519_dalek::scalar::Scalar>}::ct_eq"]
def curve25519_dalek.scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result subtle.Choice :=
  liftFun2 (fun a b => decide (a = b))

/-! ### Scalar encoding: 32 canonical little-endian bytes. -/

@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::to_bytes"]
def curve25519_dalek.scalar.Scalar.to_bytes (s : curve25519_dalek.scalar.Scalar) :
    Result (Array Std.U8 32#usize) :=
  ok (arrayOf (scalarBytes s) (by simp [scalarBytes_length]))

@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
def curve25519_dalek.scalar.Scalar.as_bytes (s : curve25519_dalek.scalar.Scalar) :
    Result (Array Std.U8 32#usize) :=
  ok (arrayOf (scalarBytes s) (by simp [scalarBytes_length]))

/-- `Some` exactly on a canonical encoding, a value below `ell` (which clears the high bit). -/
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes"]
def curve25519_dalek.scalar.Scalar.from_canonical_bytes (b : Array Std.U8 32#usize) :
    Result (subtle.CtOption curve25519_dalek.scalar.Scalar) :=
  let n := leNat (bytesOf b.val)
  ok (if n < ell then some (ofNat n) else none)

@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random
  {R : Type} (rand_coreCryptoRngCoreInst : rand_core.CryptoRngCore R) :
  R → Result (curve25519_dalek.scalar.Scalar × R)

/-! ### Points: the group, scalar multiplication, and the wire encoding. -/

@[rust_fun
  "curve25519_dalek::ristretto::{core::ops::arith::Add<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::add"]
def Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add :
    curve25519_dalek.ristretto.RistrettoPoint → curve25519_dalek.ristretto.RistrettoPoint →
    Result curve25519_dalek.ristretto.RistrettoPoint := liftFun2 (· + ·)

@[rust_fun
  "curve25519_dalek::ristretto::{core::ops::arith::Sub<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::sub"]
def Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub :
    curve25519_dalek.ristretto.RistrettoPoint → curve25519_dalek.ristretto.RistrettoPoint →
    Result curve25519_dalek.ristretto.RistrettoPoint := liftFun2 (· - ·)

@[rust_fun
  "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.ristretto.RistrettoPoint →
    Result curve25519_dalek.ristretto.RistrettoPoint := liftFun2 (· • ·)

@[rust_fun
  "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul :
    curve25519_dalek.scalar.Scalar → curve25519_dalek.ristretto.RistrettoPoint →
    Result curve25519_dalek.ristretto.RistrettoPoint := liftFun2 (· • ·)

/-- dalek asserts the two `size_hint`s are exact and equal; on the exact-size iterators the
    sdk passes (arrays, vecs, chains of those) that is a length check, modeled here. An
    inexact iterator such as `filter` would panic in dalek and may succeed here. -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::multiscalar_mul"]
def
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
  {I J Clause0_Item Clause0_IntoIter Clause2_Item Clause2_IntoIter : Type}
  (ii : core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
  (bi : core.borrow.Borrow Clause0_Item curve25519_dalek.scalar.Scalar)
  (ij : core.iter.traits.collect.IntoIterator J Clause2_Item Clause2_IntoIter)
  (bj : core.borrow.Borrow Clause2_Item curve25519_dalek.ristretto.RistrettoPoint)
  (scalars : I) (points : J) : Result curve25519_dalek.ristretto.RistrettoPoint := do
  let si ← ii.into_iter scalars
  let ss ← drain ii.iteratorInst (Usize.max + 1) si
  let ss ← ss.mapM bi.borrow
  let pi ← ij.into_iter points
  let ps ← drain ij.iteratorInst (Usize.max + 1) pi
  let ps ← ps.mapM bj.borrow
  if ss.length = ps.length then ok (msm ss ps) else fail .panic

/-- The identity. -/
@[rust_fun
  "curve25519_dalek::ristretto::{core::default::Default<curve25519_dalek::ristretto::RistrettoPoint>}::default"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreDefaultDefault.default
  : Result curve25519_dalek.ristretto.RistrettoPoint := ok 0

@[rust_fun
  "curve25519_dalek::ristretto::{core::cmp::PartialEq<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCmpPartialEqRistrettoPoint.eq :
    curve25519_dalek.ristretto.RistrettoPoint → curve25519_dalek.ristretto.RistrettoPoint →
    Result Bool := liftFun2 (fun a b => decide (a = b))

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress"]
def curve25519_dalek.ristretto.RistrettoPoint.compress :
    curve25519_dalek.ristretto.RistrettoPoint → Result curve25519_dalek.ristretto.CompressedRistretto :=
  liftFun1 ZkSdk.Curve.compress

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress"]
def curve25519_dalek.ristretto.CompressedRistretto.decompress :
    curve25519_dalek.ristretto.CompressedRistretto → Result (Option curve25519_dalek.ristretto.RistrettoPoint) :=
  liftFun1 ZkSdk.Curve.decompress

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.to_bytes
    (c : curve25519_dalek.ristretto.CompressedRistretto) : Result (Array Std.U8 32#usize) :=
  ok (arrayOf (cpBytes c) (by simp [cpBytes, c.length_eq]))

/-- Errors on any length but 32, the only way `cpFromSlice` fails. -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice"]
def curve25519_dalek.ristretto.CompressedRistretto.from_slice (s : Slice Std.U8) :
    Result (core.result.Result curve25519_dalek.ristretto.CompressedRistretto
      core.array.TryFromSliceError) :=
  ok (match cpFromSlice (bytesOf s.val) with | some c => .Ok c | none => .Err ())

@[rust_fun
  "curve25519_dalek::ristretto::{core::fmt::Debug<curve25519_dalek::ristretto::RistrettoPoint>}::fmt"]
opaque curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreFmtDebug.fmt
  :
  curve25519_dalek.ristretto.RistrettoPoint → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-! ### Randomness, `subtle`, the pod constant, and the crate's own opaque items. -/

@[rust_fun "rand_core::{rand_core::CryptoRngCore<@T>}::as_rngcore"]
opaque rand_core.CryptoRngCore.Blanket.as_rngcore
  {T : Type} (CryptoRngInst : rand_core.CryptoRng T) (RngCoreInst :
  rand_core.RngCore T) :
  T → Result ((Dyn (fun _dyn => rand_core.RngCore _dyn)) × (Dyn (fun _dyn =>
    rand_core.RngCore _dyn) → T))

@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::try_fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.try_fill_bytes
  :
  rand_core.os.OsRng → Slice Std.U8 → Result ((core.result.Result Unit
    rand_core.error.Error) × rand_core.os.OsRng × (Slice Std.U8))

@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.fill_bytes
  :
  rand_core.os.OsRng → Slice Std.U8 → Result (rand_core.os.OsRng × (Slice
    Std.U8))

@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u64"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u64
  : rand_core.os.OsRng → Result (Std.U64 × rand_core.os.OsRng)

@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u32"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u32
  : rand_core.os.OsRng → Result (Std.U32 × rand_core.os.OsRng)

@[rust_const "solana_zk_sdk_pod::encryption::PEDERSEN_COMMITMENT_LEN"]
def solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN : Result Std.Usize := ok 32#usize

@[rust_fun "subtle::{subtle::Choice}::unwrap_u8"]
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok (if c then 1#u8 else 0#u8)

@[rust_fun "subtle::{subtle::CtOption<@T>}::into_option"]
def subtle.CtOption.into_option {T : Type} (o : subtle.CtOption T) : Result (Option T) := ok o

def encryption.pedersen.HPoint.Insts.CoreOpsDerefDerefRistrettoPoint.deref
  (_ : encryption.pedersen.HPoint) : Result curve25519_dalek.ristretto.RistrettoPoint :=
  ok H

opaque encryption.pedersen.PedersenOpening.Insts.CoreFmtDebug.fmt
  :
  encryption.pedersen.PedersenOpening → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end
