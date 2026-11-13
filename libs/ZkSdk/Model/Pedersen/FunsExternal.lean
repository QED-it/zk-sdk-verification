-- External-function bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Opaque (not `axiom`): formatting and randomness.
import ZkSdk.Model.Pedersen.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- The result of a `Debug::fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple"]
opaque core.fmt.Formatter.debug_tuple : core.fmt.Formatter → Str →
  Result (core.fmt.builders.DebugTuple × (core.fmt.builders.DebugTuple → core.fmt.Formatter))

@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
opaque Str.Insts.CoreFmtDebug.fmt : Str → core.fmt.Formatter → FmtResult

/-! ### Randomness and the crate's own opaque items. -/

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

opaque encryption.pedersen.PedersenOpening.Insts.CoreFmtDebug.fmt :
  encryption.pedersen.PedersenOpening → core.fmt.Formatter → FmtResult
