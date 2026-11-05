-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings (curve, merlin): see `Model/CommonFunsExternal.lean`.
-- Here: the crate's three merlin label helpers.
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

/-! ### dalek's blanket `IsIdentity` -/

/-- `IsIdentity::is_identity`: `self.ct_eq(&T::identity())`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ctEqInst : subtle.ConstantTimeEq T) (identityInst : curve25519_dalek.traits.Identity T)
    (x : T) : Result Bool := do
  let identity ← identityInst.identity
  ctEqInst.ct_eq x identity
