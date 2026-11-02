-- External-function bridge shared by every target (hand-written; imported only by each
-- target's FunsExternal.lean: the generated template redeclares these names).
--
-- Here: the dalek, `subtle` and pod bindings, against `ZkSdk.Interface.Curve`; merlin's, against
-- `ZkSdk.Interface.Transcript`; and the `TranscriptProtocol` methods built on them.
-- Opaque (not `axiom`): `RistrettoPoint`'s `Debug`.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result
open ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `G`, `H`, inversion, point equality and `squeeze` are noncomputable. -/
noncomputable section

/- The result of a `fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T := ok

@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def core.option.Option.map {T U F : Type} (fn : core.ops.function.FnOnce F T U) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => do let y ← fn.call_once f x; ok (some y)

@[rust_const "curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT"]
def curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT : Result Point := ok G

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

@[rust_fun "subtle::{subtle::Choice}::unwrap_u8"]
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok (if c then 1#u8 else 0#u8)

@[rust_fun "subtle::{subtle::CtOption<@T>}::into_option"]
def subtle.CtOption.into_option {T : Type} (o : subtle.CtOption T) : Result (Option T) := ok o

@[rust_const "solana_zk_sdk_pod::encryption::DECRYPT_HANDLE_LEN"]
def solana_zk_sdk_pod.encryption.DECRYPT_HANDLE_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_CIPHERTEXT_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_CIPHERTEXT_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_PUBKEY_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_PUBKEY_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_SECRET_KEY_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_SECRET_KEY_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_KEYPAIR_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::PEDERSEN_COMMITMENT_LEN"]
def solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN : Result Std.Usize := ok 32#usize

def encryption.pedersen.pedersen_h : Result Point := ok H

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Add<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Sub<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub"]
def Shared0Scalar.Insts.CoreOpsArithSubSharedAScalarScalar.sub :
    Scalar → Scalar → Result Scalar := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::scalar::{core::default::Default<curve25519_dalek::scalar::Scalar>}::default"]
def curve25519_dalek.scalar.Scalar.Insts.CoreDefaultDefault.default : Result Scalar := ok 0

@[rust_fun "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::CompressedRistretto>}::ct_eq"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq :
    CompressedPoint → CompressedPoint → Result subtle.Choice :=
  liftFun2 (fun a b => decide (a = b))

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.as_bytes :
    CompressedPoint → Result (Array Std.U8 32#usize) := liftFun1 cpArray

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::CompressedRistretto>}::identity"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result CompressedPoint := ok compressedZero

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
def curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide (b : Array Std.U8 64#usize) :
    Result Scalar := ok (ofBytesWide (bytesOf b.val))

/-! ### merlin

These bindings model the zk-sdk call graph, where appended messages and challenge buffers are
small. Merlin panics when either length exceeds `u32::MAX`; the total Lean bindings omit that
unreachable panic. The public protocol models are source refinements only when their caller-provided
labels fit in `u32`; their internally supplied messages and challenge buffer are fixed and small. -/

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::new"]
def merlin.transcript.Transcript.new (domain : Slice Std.U8) : Result Transcript.State :=
  ok (ZkSdk.Transcript.new (bytesOf domain.val))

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

/-! ### `TranscriptProtocol`: hand-written Lean models

These methods have a `&'static [u8]` label that Aeneas cannot translate. Opaque by scope, each
model is its Rust body over the merlin bindings above. `validate_and_append_point` returns the
target's own `TranscriptError`, so each target fills it. -/

/-- `Transcript::new(TRANSCRIPT_DOMAIN)`, then `append_message(b"dom-sep", label)`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.new_zk_elgamal_transcript
    (label : Slice Std.U8) : Result Transcript.State := do
  let t ← merlin.transcript.Transcript.new
    (arrayOf (n := 34#usize) b!"solana-zk-elgamal-proof-program-v1" rfl).to_slice
  merlin.transcript.Transcript.append_message t (arrayOf (n := 7#usize) b!"dom-sep" rfl).to_slice
    label

/-- `append_message(label, scalar.as_bytes())`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.append_scalar
    (t : Transcript.State) (label : Slice Std.U8) (scalar : curve25519_dalek.scalar.Scalar) :
    Result Transcript.State := do
  let bytes ← curve25519_dalek.scalar.Scalar.as_bytes scalar
  merlin.transcript.Transcript.append_message t label bytes.to_slice

/-- `append_message(label, point.as_bytes())`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.append_point
    (t : Transcript.State) (label : Slice Std.U8)
    (point : curve25519_dalek.ristretto.CompressedRistretto) : Result Transcript.State := do
  let bytes ← curve25519_dalek.ristretto.CompressedRistretto.as_bytes point
  merlin.transcript.Transcript.append_message t label bytes.to_slice

/-- `challenge_bytes(label, &mut [0; 64])`, then `Scalar::from_bytes_mod_order_wide`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.challenge_scalar
    (t : Transcript.State) (label : Slice Std.U8) :
    Result (curve25519_dalek.scalar.Scalar × Transcript.State) := do
  let buf := Array.repeat 64#usize 0#u8
  let (dest, back) ← lift (Array.to_slice_mut buf)
  let (t, dest) ← merlin.transcript.Transcript.challenge_bytes t label dest
  let scalar ← curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide (back dest)
  ok (scalar, t)

end
