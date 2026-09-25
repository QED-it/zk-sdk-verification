-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The four merlin operations are bound to `ZkSdk.Interface.Transcript`, the six
-- curve25519-dalek ones to `ZkSdk.Interface.Curve`, so the extracted code is typed against
-- the trusted interfaces, not fresh axioms.
import Aeneas
import ZkSdk.Model.Transcript.Types
import ZkSdk.Bridge.Common
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `challenge_bytes` is downstream of the noncomputable `ZkSdk.Transcript.squeeze`. -/
noncomputable section

/-! ### merlin -/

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

/-- Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s
    length; the sdk only ever passes 64 bytes (`challenge_scalar`). -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes (t : Transcript.State)
    (label dest : Slice Std.U8) : Result (Transcript.State × Slice Std.U8) :=
  let out := ZkSdk.Transcript.squeeze t (bytesOf label.val)
  ok (out.1, Slice.from ((out.2.map u8).take dest.val.length) (by simp [dest.property]))

/-! ### curve25519-dalek: wire encoding, and the identity check the
    `validate_and_append_point` guard rests on. -/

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

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
def curve25519_dalek.scalar.Scalar.as_bytes : Scalar → Result (Array Std.U8 32#usize) :=
  liftFun1 scalarArray

/-- Compares its argument against the `Identity` instance's `identity`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ct : subtle.ConstantTimeEq T) (ident : curve25519_dalek.traits.Identity T) (x : T) :
    Result Bool := ident.identity >>= ct.ct_eq x
