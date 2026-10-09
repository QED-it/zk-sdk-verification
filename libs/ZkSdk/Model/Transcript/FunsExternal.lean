-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Here: the four merlin operations, bound to `ZkSdk.Interface.Transcript`, and the five `TranscriptProtocol` methods with a `&'static [u8]` label parameter, which Aeneas
-- cannot bind: opaque by scope, each written as its Rust body over the bindings above.
import ZkSdk.Model.Transcript.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Bridge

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

/-- Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s length. -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes (t : Transcript.State)
    (label dest : Slice Std.U8) : Result (Transcript.State × Slice Std.U8) :=
  let out := ZkSdk.Transcript.squeeze t (bytesOf label.val) dest.val.length
  ok (out.1, Slice.from ((out.2.map u8).take dest.val.length) (by simp [dest.property]))

/-! ### `TranscriptProtocol`: the methods with a `&'static [u8]` label parameter. -/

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

/-- `Err(ValidationError)` on the identity, else `append_point(label, point)`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point
    (t : Transcript.State) (label : Slice Std.U8)
    (point : curve25519_dalek.ristretto.CompressedRistretto) :
    Result (core.result.Result Unit errors.TranscriptError × Transcript.State) := do
  -- dalek's blanket `IsIdentity::is_identity`: `ct_eq` against `Identity::identity`.
  let identity ←
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  let isIdentity ← curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq
    point identity
  if isIdentity then ok (.Err .ValidationError, t)
  else do
    let bytes ← curve25519_dalek.ristretto.CompressedRistretto.as_bytes point
    let t' ← merlin.transcript.Transcript.append_message t label bytes.to_slice
    ok (.Ok (), t')

/-- `challenge_bytes(label, &mut [0; 64])`, then `Scalar::from_bytes_mod_order_wide`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.challenge_scalar
    (t : Transcript.State) (label : Slice Std.U8) :
    Result (curve25519_dalek.scalar.Scalar × Transcript.State) := do
  let buf := Array.repeat 64#usize 0#u8
  let (dest, back) ← lift (Array.to_slice_mut buf)
  let (t, dest) ← merlin.transcript.Transcript.challenge_bytes t label dest
  let scalar ← curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide (back dest)
  ok (scalar, t)
