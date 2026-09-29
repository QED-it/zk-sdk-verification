-- External-function bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- As in `Model/Pedersen/FunsExternal.lean`: every curve25519-dalek and `subtle` external is
-- bound to `ZkSdk.Interface.Curve`, `Option`'s `map` and `?` are their `core` meaning, and the
-- pod lengths are their values. Formatting, randomness and the `discrete_log` solver (opaque
-- by scope; A1.4's round trip is at the group-element level) stay uninterpreted, as `opaque`
-- rather than the template's `axiom`.
import Aeneas
import ZkSdk.Model.ElGamal.Types
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `G`, `H`, `msm`, inversion and point equality are noncomputable. -/
noncomputable section

@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T := ok

/- The result of a `fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-! ### `Option`: `map` and the `?` operator. -/

@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def core.option.Option.map {T U F : Type} (fn : core.ops.function.FnOnce F T U) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => do let y ← fn.call_once f x; ok (some y)

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<core::convert::Infallible>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) : Option core.convert.Infallible → Result (Option T) := fun _ => ok none

@[rust_const "curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT"]
def curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT : Result Point := ok G

/-! ### Scalars: `Scalar` is `ZMod ell`, so the field operations; 32 canonical LE bytes. -/

@[rust_fun "curve25519_dalek::scalar::{core::clone::Clone<curve25519_dalek::scalar::Scalar>}::clone"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone : Scalar → Result Scalar := ok

@[rust_fun "curve25519_dalek::scalar::{core::cmp::PartialEq<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::eq"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq :
    Scalar → Scalar → Result Bool := liftFun2 (fun a b => decide (a = b))

@[rust_fun "curve25519_dalek::scalar::{subtle::ConstantTimeEq<curve25519_dalek::scalar::Scalar>}::ct_eq"]
def curve25519_dalek.scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq :
    Scalar → Scalar → Result subtle.Choice := liftFun2 (fun a b => decide (a = b))

@[rust_fun "curve25519_dalek::scalar::{core::convert::From<curve25519_dalek::scalar::Scalar, u64>}::from"]
def curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from : Std.U64 → Result Scalar :=
  liftFun1 (fun n => ofNat n.val)

/-- Overwrites with zero; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize"]
def curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize : Scalar → Result Scalar :=
  fun _ => ok 0

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ZERO"]
def curve25519_dalek.scalar.Scalar.ZERO : Result Scalar := ok 0

/-- dalek's `invert` is `self^(ℓ-2)`, so `0` inverts to `0`, as in `ZMod`. -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::invert"]
def curve25519_dalek.scalar.Scalar.invert : Scalar → Result Scalar := liftFun1 (·⁻¹)

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::to_bytes"]
def curve25519_dalek.scalar.Scalar.to_bytes : Scalar → Result (Array Std.U8 32#usize) :=
  liftFun1 scalarArray

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
def curve25519_dalek.scalar.Scalar.as_bytes := curve25519_dalek.scalar.Scalar.to_bytes

/-- `Some` exactly on a canonical encoding, a value below `ell` (which clears the high bit). -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes"]
def curve25519_dalek.scalar.Scalar.from_canonical_bytes (b : Array Std.U8 32#usize) :
    Result (subtle.CtOption Scalar) :=
  let n := leNat (bytesOf b.val)
  ok (if n < ell then some (ofNat n) else none)

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

/-! ### Points: the group, scalar multiplication, and the wire encoding. -/

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Add<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::add"]
def Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add :
    Point → Point → Result Point := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Sub<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::sub"]
def Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub :
    Point → Point → Result Point := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulRistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def SharedARistrettoPoint.Insts.CoreOpsArithMulScalarRistrettoPoint.mul :
    Point → Scalar → Result Point := liftFun2 (fun p s => s • p)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul :
    Point → Scalar → Result Point := liftFun2 (fun p s => s • p)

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

/-- The identity. -/
@[rust_fun "curve25519_dalek::ristretto::{core::default::Default<curve25519_dalek::ristretto::RistrettoPoint>}::default"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreDefaultDefault.default : Result Point :=
  ok 0

@[rust_fun "curve25519_dalek::ristretto::{core::cmp::PartialEq<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCmpPartialEqRistrettoPoint.eq :
    Point → Point → Result Bool := liftFun2 (fun a b => decide (a = b))

/-- Overwrites with the identity; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::ristretto::{zeroize::Zeroize<curve25519_dalek::ristretto::RistrettoPoint>}::zeroize"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.ZeroizeZeroize.zeroize :
    Point → Result Point := fun _ => ok 0

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress"]
def curve25519_dalek.ristretto.RistrettoPoint.compress : Point → Result CompressedPoint :=
  liftFun1 ZkSdk.Curve.compress

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress"]
def curve25519_dalek.ristretto.CompressedRistretto.decompress :
    CompressedPoint → Result (Option Point) := liftFun1 ZkSdk.Curve.decompress

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.to_bytes :
    CompressedPoint → Result (Array Std.U8 32#usize) := liftFun1 cpArray

/-- Errors on any length but 32, the only way `cpFromSlice` fails. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice"]
def curve25519_dalek.ristretto.CompressedRistretto.from_slice (s : Slice Std.U8) :
    Result (core.result.Result CompressedPoint core.array.TryFromSliceError) :=
  ok (match cpFromSlice (bytesOf s.val) with | some c => .Ok c | none => .Err ())

@[rust_fun "curve25519_dalek::ristretto::{core::fmt::Debug<curve25519_dalek::ristretto::RistrettoPoint>}::fmt"]
opaque curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreFmtDebug.fmt :
  Point → core.fmt.Formatter → FmtResult

/-! ### Randomness, `subtle`, `zeroize`, the pod lengths, and the crate's own opaque items. -/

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

@[rust_fun "subtle::{subtle::Choice}::unwrap_u8"]
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok (if c then 1#u8 else 0#u8)

@[rust_fun "subtle::{subtle::CtOption<@T>}::into_option"]
def subtle.CtOption.into_option {T : Type} (o : subtle.CtOption T) : Result (Option T) := ok o

@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) : Z → Result (zeroize.Zeroizing Z) :=
  ok

@[rust_fun "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type} (_ : zeroize.Zeroize Z) :
    zeroize.Zeroizing Z → Result Z := ok

@[rust_const "solana_zk_sdk_pod::encryption::DECRYPT_HANDLE_LEN"]
def solana_zk_sdk_pod.encryption.DECRYPT_HANDLE_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_CIPHERTEXT_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_CIPHERTEXT_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_PUBKEY_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_PUBKEY_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_KEYPAIR_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::PEDERSEN_COMMITMENT_LEN"]
def solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN : Result Std.Usize := ok 32#usize

opaque encryption.discrete_log.DiscreteLog.new_for_g : Point → Result encryption.discrete_log.DiscreteLog

opaque encryption.discrete_log.DiscreteLog.decode_u32 :
  encryption.discrete_log.DiscreteLog → Result (Option Std.U64)

def encryption.pedersen.pedersen_h : Result Point := ok H

end
