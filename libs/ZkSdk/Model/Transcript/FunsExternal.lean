-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings (curve, merlin, four `TranscriptProtocol` methods): see
-- `Model/CommonFunsExternal.lean`.
-- Here: the crate's three merlin label helpers and
-- `validate_and_append_point`, whose result type is this target's `TranscriptError`.
import ZkSdk.Model.Transcript.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Bridge

/-! ### The crate's merlin helpers (`patches/pre/zk-elgamal-proof/transcript-dom-sep.patch`):
    opaque by scope, each written as its one-line Rust body over the shared merlin bindings. -/

/-- `transcript.append_message(b"dom-sep", separator)`. -/
def transcript.append_dom_sep (t : Transcript.State) (separator : Slice Std.U8) :
    Result Transcript.State :=
  merlin.transcript.Transcript.append_message t
    (arrayOf (n := 7#usize) b!"dom-sep" rfl).to_slice separator

/-- `transcript.append_u64(b"n", n)`. -/
def transcript.append_u64_n (t : Transcript.State) (n : Std.U64) : Result Transcript.State :=
  merlin.transcript.Transcript.append_u64 t (arrayOf (n := 1#usize) b!"n" rfl).to_slice n

/-- `transcript.append_u64(b"handles", handles)`. -/
def transcript.append_u64_handles (t : Transcript.State) (handles : Std.U64) :
    Result Transcript.State :=
  merlin.transcript.Transcript.append_u64 t
    (arrayOf (n := 7#usize) b!"handles" rfl).to_slice handles

/-! ### `TranscriptProtocol::validate_and_append_point` -/

/-- `Err(ValidationError)` if `point.is_identity()`, else `append_message(label, point.as_bytes())`.
    `is_identity` is dalek's blanket `ct_eq(&identity())`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point
    (t : Transcript.State) (label : Slice Std.U8)
    (point : curve25519_dalek.ristretto.CompressedRistretto) :
    Result (core.result.Result Unit errors.TranscriptError × Transcript.State) := do
  let identity ←
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  let isIdentity ←
    curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq point identity
  if isIdentity then ok (.Err .ValidationError, t)
  else do
    let bytes ← curve25519_dalek.ristretto.CompressedRistretto.as_bytes point
    let t' ← merlin.transcript.Transcript.append_message t label bytes.to_slice
    ok (.Ok (), t')
