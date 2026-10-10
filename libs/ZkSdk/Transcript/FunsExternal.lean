-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The ten externals the template names: four merlin operations bound to
-- `ZkSdk.Spec.Transcript`, six curve25519-dalek ones bound to `ZkSdk.Spec.Curve`, so the
-- extracted code is typed against the trusted interfaces, not fresh axioms. Signatures
-- copied from the template verbatim.
--
-- Imports the generated `Types` as the template does, not just `TypesExternal`: the
-- `is_identity` blanket takes the two trait structures declared there.
import Aeneas
import ZkSdk.Transcript.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/- `challenge_bytes` is downstream of the noncomputable `ZkSdk.Transcript.squeeze`. -/
noncomputable section

namespace ZkSdk.Bridge

/-- Aeneas byte slice -> spec byte string. -/
def bytesOf (s : Slice Std.U8) : ZkSdk.Bytes := s.val.map (fun x => UInt8.ofNat x.val)

/-- Spec byte -> Aeneas `u8`. Total: `UScalar` is a bit-vector wrapper. -/
def u8 (b : UInt8) : Std.U8 := ⟨ BitVec.ofNat _ b.toNat ⟩

/-- Aeneas fixed-size byte array -> spec byte string. -/
def bytesOfArray {n : Usize} (a : Array Std.U8 n) : ZkSdk.Bytes :=
  a.val.map (fun x => UInt8.ofNat x.val)

/-- Spec byte string of known length -> Aeneas fixed-size byte array. -/
def arrayOf {n : Usize} (b : ZkSdk.Bytes) (h : b.length = n.val) : Array Std.U8 n :=
  Array.from (b.map u8) (by simpa using h)

end ZkSdk.Bridge

open ZkSdk.Bridge

/-- [merlin::transcript::{merlin::transcript::Transcript}::new] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::new"]
def merlin.transcript.Transcript.new (domain : Slice Std.U8) :
    Result merlin.transcript.Transcript :=
  ok (ZkSdk.Transcript.new (bytesOf domain))

/-- [merlin::transcript::{merlin::transcript::Transcript}::append_message] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_message"]
def merlin.transcript.Transcript.append_message
    (t : merlin.transcript.Transcript) (label message : Slice Std.U8) :
    Result merlin.transcript.Transcript :=
  ok (ZkSdk.Transcript.absorb t (bytesOf label) (bytesOf message))

/-- [merlin::transcript::{merlin::transcript::Transcript}::append_u64] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_u64"]
def merlin.transcript.Transcript.append_u64
    (t : merlin.transcript.Transcript) (label : Slice Std.U8) (n : Std.U64) :
    Result merlin.transcript.Transcript :=
  ok (ZkSdk.Transcript.absorbU64 t (bytesOf label) n.val)

/-- [merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes]

    Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s
    length; the sdk only ever passes 64 bytes (`challenge_scalar`). -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes
    (t : merlin.transcript.Transcript) (label dest : Slice Std.U8) :
    Result (merlin.transcript.Transcript × Slice Std.U8) :=
  let out := ZkSdk.Transcript.squeeze t (bytesOf label)
  ok (out.1, Slice.from ((out.2.map u8).take dest.val.length) (by
    simp only [List.length_take, List.length_map]
    exact le_trans (Nat.min_le_left _ _) dest.property))

/- `crate::aeneas_merlin`: the sdk calls Merlin through these wrappers (non-`'static`
   labels, `aeneas_merlin.rs`). Each is defined as the Merlin operation it wraps, so it
   inherits that operation's binding above; that the Rust wrapper is that operation is
   pinned by the module's `*_matches_direct` tests. Signatures copied from the template. -/

/-- [solana_zk_sdk::aeneas_merlin::append_message] -/
def aeneas_merlin.append_message
    (t : merlin.transcript.Transcript) (label message : Slice Std.U8) :
    Result merlin.transcript.Transcript :=
  merlin.transcript.Transcript.append_message t label message

/-- [solana_zk_sdk::aeneas_merlin::challenge_bytes] -/
def aeneas_merlin.challenge_bytes
    (t : merlin.transcript.Transcript) (label dest : Slice Std.U8) :
    Result (merlin.transcript.Transcript × Slice Std.U8) :=
  merlin.transcript.Transcript.challenge_bytes t label dest

/-- [solana_zk_sdk::aeneas_merlin::append_u64] -/
def aeneas_merlin.append_u64
    (t : merlin.transcript.Transcript) (label : Slice Std.U8) (n : Std.U64) :
    Result merlin.transcript.Transcript :=
  merlin.transcript.Transcript.append_u64 t label n

/- curve25519-dalek, bound to `ZkSdk.Spec.Curve`: wire encoding, and the identity check the
   `validate_and_append_point` guard rests on. Each Rust path is on its `rust_fun`. -/

@[rust_fun
  "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::CompressedRistretto>}::ct_eq"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq
    (a b : curve25519_dalek.ristretto.CompressedRistretto) : Result subtle.Choice :=
  ok (decide ((show ZkSdk.Curve.CompressedPoint from a)
    = (show ZkSdk.Curve.CompressedPoint from b)))

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.as_bytes
    (c : curve25519_dalek.ristretto.CompressedRistretto) : Result (Array Std.U8 32#usize) :=
  ok (arrayOf (ZkSdk.Curve.cpBytes c)
    (by simp [ZkSdk.Curve.cpBytes, (c : ZkSdk.Curve.CompressedPoint).length_eq]))

@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::CompressedRistretto>}::identity"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result curve25519_dalek.ristretto.CompressedRistretto :=
  ok ZkSdk.Curve.compressedZero

@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
def curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide (b : Array Std.U8 64#usize) :
    Result curve25519_dalek.scalar.Scalar :=
  ok (ZkSdk.Curve.ofBytesWide (bytesOfArray b))

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
def curve25519_dalek.scalar.Scalar.as_bytes (s : curve25519_dalek.scalar.Scalar) :
    Result (Array Std.U8 32#usize) :=
  ok (arrayOf (ZkSdk.Curve.scalarBytes s) (by simp [ZkSdk.Curve.scalarBytes_length]))

/-- Compares its argument against the `Identity` instance's `identity`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (subtleConstantTimeEqInst : solana_zk_sdk.subtle.ConstantTimeEq T)
    (IdentityInst : solana_zk_sdk.curve25519_dalek.traits.Identity T) (x : T) : Result Bool := do
  let id ← IdentityInst.identity
  let c ← subtleConstantTimeEqInst.ct_eq x id
  ok (c : Bool)
