-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The four merlin operations, bound to `ZkSdk.Spec.Transcript` so the extracted code is
-- typed against the trusted transcript model, not fresh axioms.
--
-- Written ahead of the target extracting: the template is stable even though the
-- sdk-side wrappers still fail to translate. Signatures copied from it verbatim.
import Aeneas
import ZkSdk.Transcript.TypesExternal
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
