-- External-function bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Here: `Option`'s `?` and `Zeroizing`.
-- Opaque (not `axiom`): randomness and `discrete_log`.
import ZkSdk.Model.ElGamal.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/-! ### `Option`: the `?` operator. -/

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) : Option Never → Result (Option T) := fun _ => ok none

/-! ### Randomness, `zeroize`, and the crate's own opaque items. -/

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

@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) : Z → Result (zeroize.Zeroizing Z) :=
  ok

@[rust_fun "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type} (_ : zeroize.Zeroize Z) :
    zeroize.Zeroizing Z → Result Z := ok

opaque encryption.discrete_log.DiscreteLog.new_for_g : Point → Result encryption.discrete_log.DiscreteLog

opaque encryption.discrete_log.DiscreteLog.decode_u32 :
  encryption.discrete_log.DiscreteLog → Result (Option Std.U64)
