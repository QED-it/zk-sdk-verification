-- External-function bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The curve25519-dalek, `subtle` and pod bindings, `G` and `*H` included, are shared, in
-- `Model/CommonFunsExternal.lean`. Here: `multiscalar_mul`, whose `Borrow` clauses are this
-- target's types, and formatting and randomness, uninterpreted as `opaque` rather than the
-- template's `axiom`: `Interface/` holds the development's axioms.
import Aeneas
import ZkSdk.Model.Pedersen.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `G`, `H`, `msm` and point equality are noncomputable. -/
noncomputable section

/- The result of a `Debug::fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple"]
opaque core.fmt.Formatter.debug_tuple : core.fmt.Formatter → Str →
  Result (core.fmt.builders.DebugTuple × (core.fmt.builders.DebugTuple → core.fmt.Formatter))

@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
opaque Str.Insts.CoreFmtDebug.fmt : Str → core.fmt.Formatter → FmtResult

/-! ### Scalar arithmetic: `Scalar` is `ZMod ell`, so the field operations. -/

/-! ### Scalar encoding: 32 canonical little-endian bytes. -/

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

/-! ### Points: the group, scalar multiplication, and the wire encoding. -/

/-- dalek asserts the two `size_hint`s are exact and equal; on the exact-size iterators the
    sdk passes (arrays, vecs, chains of those) that is a length check, modeled here. An
    inexact iterator such as `filter` would panic in dalek and may succeed here. -/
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

/-! ### Randomness, `subtle`, the pod constant, and the crate's own opaque items. -/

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

end
