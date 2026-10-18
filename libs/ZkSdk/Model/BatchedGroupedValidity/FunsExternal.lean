-- External-function bridge for the `BatchedGroupedValidity` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Here: array iteration, `multiscalar_mul` (as in `Model/ElGamal`), the scalar/point identities,
-- `is_identity`, the pod lengths; merlin bound to `ZkSdk.Interface.Transcript` and the crate's
-- label helpers written as their Rust bodies over it (as in `Model/Transcript`), including the
-- `aeneas_merlin` wrappers (validity-context-labels.patch, validity-transcript-labels.patch).
-- Opaque (not `axiom`): randomness, slice chunking.
import ZkSdk.Model.BatchedGroupedValidity.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `msm`, `G`, `H` and the transcript squeeze are noncomputable. -/
noncomputable section

/-! ### merlin, bound to `ZkSdk.Interface.Transcript` (as in `Model/Transcript/FunsExternal.lean`). -/

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_message"]
def merlin.transcript.Transcript.append_message (t : Transcript.State)
    (label message : Slice Std.U8) : Result Transcript.State :=
  ok (ZkSdk.Transcript.absorb t (bytesOf label.val) (bytesOf message.val))

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_u64"]
def merlin.transcript.Transcript.append_u64 (t : Transcript.State) (label : Slice Std.U8)
    (n : Std.U64) : Result Transcript.State :=
  ok (ZkSdk.Transcript.absorbU64 t (bytesOf label.val) n.val)

/-- Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s length. -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes (t : Transcript.State)
    (label dest : Slice Std.U8) : Result (Transcript.State × Slice Std.U8) :=
  let out := ZkSdk.Transcript.squeeze t (bytesOf label.val) dest.val.length
  ok (out.1, Slice.from ((out.2.map u8).take dest.val.length) (by simp [dest.property]))

/-! ### The target's externals. -/

/-- The array's remaining elements, front first. -/
@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize} :
    core.array.iter.IntoIter T N → Result (Option T × core.array.iter.IntoIter T N)
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

@[rust_fun "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) := ok a.val

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type} (fn : core.ops.function.FnOnce F T (Option U)) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => fn.call_once f x

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map"]
def core.result.Result.map {T E U F : Type} (fn : core.ops.function.FnOnce F T U) :
    core.result.Result T E → F → Result (core.result.Result U E)
  | .Ok x, f => do let y ← fn.call_once f x; ok (.Ok y)
  | .Err e, _ => ok (.Err e)

@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next"]
opaque
  core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  {T : Type} :
  core.slice.iter.Chunks T → Result ((Option (Slice T)) ×
    (core.slice.iter.Chunks T))

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type} (s : Slice T) : Result (Option T) := ok s.val.head?

@[rust_fun "core::slice::{[@T]}::chunks"]
opaque core.slice.Slice.chunks
  {T : Type} : Slice T → Std.Usize → Result (core.slice.iter.Chunks T)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Add<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::CompressedRistretto>}::clone"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.CoreCloneClone.clone :
    CompressedPoint → Result CompressedPoint := ok

/-- The identity. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::RistrettoPoint>}::identity"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result Point := ok 0

@[rust_fun "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::RistrettoPoint>}::ct_eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq :
    Point → Point → Result subtle.Choice := liftFun2 (fun a b => decide (a = b))

/-- As in `Model/ElGamal/FunsExternal.lean`: dalek's exact-`size_hint` assertion is the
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

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Neg<&'0 curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg"]
def Shared0Scalar.Insts.CoreOpsArithNegScalar.neg : Scalar → Result Scalar := liftFun1 (fun s => -s)

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE"]
def curve25519_dalek.scalar.Scalar.ONE : Result Scalar := ok 1

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

/-- Compares its argument against the `Identity` instance's `identity` (as in
    `Model/Transcript/FunsExternal.lean`). -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ct : subtle.ConstantTimeEq T) (ident : curve25519_dalek.traits.Identity T) (x : T) :
    Result Bool := ident.identity >>= ct.ct_eq x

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

@[rust_const "solana_zk_sdk_pod::UNIT_LEN"]
def solana_zk_sdk_pod.UNIT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::RISTRETTO_POINT_LEN"]
def solana_zk_sdk_pod.RISTRETTO_POINT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::SCALAR_LEN"]
def solana_zk_sdk_pod.SCALAR_LEN : Result Std.Usize := ok 32#usize

/-- `TranscriptProtocol::append_scalar`: `append_message(label, scalar.as_bytes())`
    (validity-transcript-labels.patch). -/
def aeneas_merlin.append_scalar (t : Transcript.State) (label : Slice Std.U8) (s : Scalar) :
    Result Transcript.State := do
  let b ← curve25519_dalek.scalar.Scalar.as_bytes s
  merlin.transcript.Transcript.append_message t label b.to_slice

/-- `TranscriptProtocol::append_point`: `append_message(label, point.as_bytes())`. -/
def aeneas_merlin.append_point (t : Transcript.State) (label : Slice Std.U8)
    (p : CompressedPoint) : Result Transcript.State := do
  let b ← curve25519_dalek.ristretto.CompressedRistretto.as_bytes p
  merlin.transcript.Transcript.append_message t label b.to_slice

/-- `TranscriptProtocol::validate_and_append_point`: rejects the identity encoding, else
    `append_message(label, point.as_bytes())`. -/
def aeneas_merlin.validate_and_append_point (t : Transcript.State) (label : Slice Std.U8)
    (p : CompressedPoint) :
    Result (core.result.Result Unit errors.TranscriptError × Transcript.State) := do
  let i ← curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  let b ← curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq p i
  if b then ok (.Err .ValidationError, t)
  else do
    let t1 ← aeneas_merlin.append_point t label p
    ok (.Ok (), t1)

/-- `TranscriptProtocol::challenge_scalar`: 64 challenge bytes, reduced wide
    (`Scalar::from_bytes_mod_order_wide`, as `CommonFunsExternal` binds it). -/
def aeneas_merlin.challenge_scalar (t : Transcript.State) (label : Slice Std.U8) :
    Result (Scalar × Transcript.State) := do
  let (t1, s) ← merlin.transcript.Transcript.challenge_bytes t label
    (Array.repeat 64#usize 0#u8).to_slice
  ok (ofBytesWide (bytesOf s.val), t1)

/-- `transcript.append_u64(b"handles", handles)` (transcript-dom-sep.patch). -/
def transcript.append_u64_handles (t : Transcript.State) (handles : Std.U64) :
    Result Transcript.State :=
  merlin.transcript.Transcript.append_u64 t
    (arrayOf (n := 7#usize) b!"handles" rfl).to_slice handles

/-- `transcript.append_message(b"dom-sep", separator)` (transcript-dom-sep.patch). -/
def transcript.append_dom_sep (t : Transcript.State) (separator : Slice Std.U8) :
    Result Transcript.State :=
  merlin.transcript.Transcript.append_message t
    (arrayOf (n := 7#usize) b!"dom-sep" rfl).to_slice separator

/-- `transcript.append_message(label, message)` (validity-context-labels.patch). -/
def aeneas_merlin.append_message (t : Transcript.State) (label message : Slice Std.U8) :
    Result Transcript.State :=
  merlin.transcript.Transcript.append_message t label message

end
