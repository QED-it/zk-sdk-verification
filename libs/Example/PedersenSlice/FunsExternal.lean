-- External-function bridge (hand-written; fills Aeneas's FunsExternal template).
--
-- The ZkSdk scope's `Transcript` target's FunsExternal template names four merlin
-- operations as the whole transcript boundary. They are bound here to `ZkSdk.Spec.Transcript`,
-- so the extracted code will be typed against the trusted transcript model rather than
-- against fresh, disconnected axioms - the same discipline `TypesExternal.lean` applies
-- to curve25519-dalek's types.
--
-- Written ahead of the target extracting: Aeneas emits this boundary from the llbc
-- (the Transcript target's FunsExternal_Template.lean) and it is already stable, even
-- though the 5 sdk-side wrappers still fail to translate. The signatures below are copied
-- from that template verbatim.
import Aeneas
import Example.PedersenSlice.TypesExternal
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

    Rust fills the caller's `dest` buffer in place. dest length is part of merlin's
    sponge input (`meta_ad` of `LE32(|dest|)`), so it is passed through to `squeeze`
    rather than used to truncate a 64-byte buffer. The sdk only ever passes 64
    (`challenge_scalar`); any other dest is rejected. -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes
    (t : merlin.transcript.Transcript) (label dest : Slice Std.U8) :
    Result (merlin.transcript.Transcript × Slice Std.U8) :=
  if h : dest.val.length = 64 then
    let out := ZkSdk.Transcript.squeeze t (bytesOf label) 64
    ok (out.1, ⟨ out.2.map u8, by
      have hb : out.2 = ZkSdk.Transcript.challengeOf t (bytesOf label) 64 := rfl
      rw [List.length_map, hb, ZkSdk.Transcript.challengeOf_length]
      change 64 ≤ _
      rw [← h]
      exact dest.property ⟩)
  else
    fail Error.assertionFailure
