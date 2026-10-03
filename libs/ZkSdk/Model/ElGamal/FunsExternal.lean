-- External-function bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The curve25519-dalek, `subtle` and pod bindings are shared, in
-- `Model/CommonFunsExternal.lean`. Here: `Option`'s `?` (its `core` meaning),
-- `multiscalar_mul`, whose `Borrow` clauses are this target's types, and `Zeroizing`;
-- randomness and the `discrete_log` solver (opaque by scope; A1.4's round trip is at the
-- group-element level) stay uninterpreted, as `opaque` rather than the template's `axiom`.
import Aeneas
import ZkSdk.Model.ElGamal.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `G`, `H`, `msm`, inversion and point equality are noncomputable. -/
noncomputable section

/- The result of a `fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-! ### `Option`: `map` and the `?` operator. -/

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<core::convert::Infallible>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) : Option core.convert.Infallible → Result (Option T) := fun _ => ok none

/-! ### Scalars: `Scalar` is `ZMod ell`, so the field operations; 32 canonical LE bytes. -/

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

/-! ### Points: the group, scalar multiplication, and the wire encoding. -/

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

@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) : Z → Result (zeroize.Zeroizing Z) :=
  ok

@[rust_fun "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type} (_ : zeroize.Zeroize Z) :
    zeroize.Zeroizing Z → Result Z := ok

opaque encryption.discrete_log.DiscreteLog.new_for_g : Point → Result encryption.discrete_log.DiscreteLog

opaque encryption.discrete_log.DiscreteLog.decode_u32 :
  encryption.discrete_log.DiscreteLog → Result (Option Std.U64)

end
