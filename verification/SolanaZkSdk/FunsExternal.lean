-- External-function bridge (hand-written; fills Aeneas's FunsExternal template).
--
-- The `ZksdkTranscript` target's FunsExternal template names four merlin operations as
-- the whole transcript boundary. They are bound here to `CtVerification.Spec.Transcript`,
-- so the extracted code will be typed against the trusted transcript model rather than
-- against fresh, disconnected axioms — the same discipline `TypesExternal.lean` applies
-- to curve25519-dalek's types.
--
-- Written ahead of the target extracting: Aeneas emits this boundary from the llbc and it
-- is already stable (extractions/zksdk/ZksdkTranscript/FunsExternal_Template.lean), even
-- though the 5 sdk-side wrappers still fail to translate. The signatures below are copied
-- from that template verbatim.
import Aeneas
import SolanaZkSdk.TypesExternal
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace CT.Bridge

/-- Aeneas byte slice → spec byte string. -/
def bytesOf (s : Slice Std.U8) : CT.Bytes := s.val.map (fun x => UInt8.ofNat x.val)

/-- Spec byte → Aeneas `u8`. Total: `UScalar` is a bit-vector wrapper. -/
def u8 (b : UInt8) : Std.U8 := ⟨ BitVec.ofNat _ b.toNat ⟩

end CT.Bridge

open CT.Bridge

/-- [merlin::transcript::{merlin::transcript::Transcript}::new] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::new"]
def merlin.transcript.Transcript.new (domain : Slice Std.U8) :
    Result merlin.transcript.Transcript :=
  ok (CT.Transcript.new (bytesOf domain))

/-- [merlin::transcript::{merlin::transcript::Transcript}::append_message] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_message"]
def merlin.transcript.Transcript.append_message
    (t : merlin.transcript.Transcript) (label message : Slice Std.U8) :
    Result merlin.transcript.Transcript :=
  ok (CT.Transcript.absorb t (bytesOf label) (bytesOf message))

/-- [merlin::transcript::{merlin::transcript::Transcript}::append_u64] -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_u64"]
def merlin.transcript.Transcript.append_u64
    (t : merlin.transcript.Transcript) (label : Slice Std.U8) (n : Std.U64) :
    Result merlin.transcript.Transcript :=
  ok (CT.Transcript.absorbU64 t (bytesOf label) n.val)

/-- [merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes]

    Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s
    length; the sdk only ever passes 64 bytes (`challenge_scalar`). -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes
    (t : merlin.transcript.Transcript) (label dest : Slice Std.U8) :
    Result (merlin.transcript.Transcript × Slice Std.U8) :=
  let out := CT.Transcript.squeeze t (bytesOf label)
  ok (out.1, ⟨ (out.2.map u8).take dest.val.length, by
    simp only [List.length_take, List.length_map]
    exact le_trans (Nat.min_le_left _ _) dest.property ⟩)
