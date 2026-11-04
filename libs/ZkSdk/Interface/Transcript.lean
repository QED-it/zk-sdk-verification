/-
`Interface/Transcript.lean` - merlin transcript interface, over an axiomatized STROBE sponge.

The transcript lives in the `merlin` crate (3.0.0), STROBE in its `strobe.rs`.
The state is the list of transcript events; `encode` maps it to merlin's STROBE operations.
The `oracle` axiom maps a STROBE operation stream to the squeezed bytes.
A challenge is `oracle` of the new state's operations (`squeeze`).
STROBE keeping operations apart and the sponge as a random oracle are scope assumptions,
not modeled.

Useful references:
* merlin: https://merlin.cool
* STROBE: https://eprint.iacr.org/2017/003
-/
import ZkSdk.Bytes

/- Everything downstream of the `oracle` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-- A transcript label, the `&'static [u8]` first argument of every merlin operation. -/
abbrev Label := Bytes

/-- One transcript event. -/
inductive Item
  /-- `Strobe128::new(protocol)`. -/
  | init (protocol : Bytes)
  /-- `append_message(label, bytes)`. `append_u64` is one too, on the 8-byte LE encoding. -/
  | msg (label : Label) (bytes : Bytes)
  /-- `challenge_bytes(label, dest)`, `len` bytes. Recorded: later challenges depend on it. -/
  | challenge (label : Label) (len : Nat)
  deriving DecidableEq

/-- The transcript state: its events since `Transcript::new`. -/
abbrev State := List Item

/-- `b"dom-sep"`, the label merlin frames domain separators under. -/
def domSep : Label := b!"dom-sep"

/-- merlin's STROBE protocol identifier, `Strobe128("Merlin v1.0")`. -/
def merlinInit : Bytes := b!"Merlin v1.0"

/-! ### The merlin operations (`merlin::Transcript`) -/

/-- `Transcript::new`: STROBE init, then the domain under `b"dom-sep"`. -/
def new (domain : Bytes) : State := [.init merlinInit, .msg domSep domain]

/-- `Transcript::append_message`. -/
def absorb (t : State) (label : Label) (bytes : Bytes) : State := t ++ [.msg label bytes]

/-- `Transcript::append_u64`: `append_message` of the 8-byte LE encoding. -/
def absorbU64 (t : State) (label : Label) (n : Nat) : State := absorb t label (le8 n)

/-! ### STROBE framing (`merlin::Transcript`, `merlin::strobe::Strobe128`) -/

/-- One STROBE operation, as merlin issues it. A call with `more = false` starts a new
    operation: it first absorbs its flags and where the previous one began. A call with
    `more = true` continues the current operation and absorbs only its data. -/
inductive Op
  /-- meta-AD (flags `M | A`): framing data. -/
  | metaAD (data : Bytes)
  /-- AD (flag `A`): a message. -/
  | ad (data : Bytes)
  /-- PRF (flags `I | A | C`): squeezes `len` challenge bytes. -/
  | prf (len : Nat)
  deriving DecidableEq

/-- The STROBE operations merlin issues for one transcript event:
    - `Strobe128::new(protocol)` is meta-AD(`protocol`),
    - `append_message(label, m)` is meta-AD(`label ‖ LE32(|m|)`), then AD(`m`),
    - `challenge_bytes(label, dest)` is meta-AD(`label ‖ LE32(len)`), then PRF(`len`).
    merlin absorbs the label and the length in two `meta_ad` calls, the second with `more = true`,
    so they form one meta-AD. -/
def encodeItem : Item → List Op
  | .init p => [.metaAD p]
  | .msg l m => [.metaAD (l ++ le32 m.length), .ad m]
  | .challenge l n => [.metaAD (l ++ le32 n), .prf n]

/-- The STROBE operations merlin issues for a state, event by event. -/
def encode (t : State) : List Op := t.flatMap encodeItem

/-- The label `l` of a meta-AD's data `l ++ le32 len`: all but its last 4 bytes. -/
def frameLabel (d : Bytes) : Label := d.take (d.length - 4)

/-- Reads a state back from the STROBE operations merlin issues for it (`encode`): a
    meta-AD followed by an AD is a message, followed by a PRF a challenge, and otherwise the
    protocol's `Strobe128::new`. `none` when the stream does not split into events'
    operations. -/
def decode : List Op → Option State
  | [] => some []
  | .metaAD d :: .ad m :: r => (decode r).map (.msg (frameLabel d) m :: ·)
  | .metaAD d :: .prf n :: r => (decode r).map (.challenge (frameLabel d) n :: ·)
  | .metaAD p :: r => (decode r).map (.init p :: ·)
  | _ => none

/-- `decode` reads every state back from its STROBE operations. -/
theorem decode_encode (t : State) : decode (encode t) = some t := by
  induction t with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | init p =>
      cases r with
      | nil => rfl
      | cons y r => cases y <;> simp_all [encode, encodeItem, decode, frameLabel]
    | msg l m => simp_all [encode, encodeItem, decode, frameLabel]
    | challenge l n => simp_all [encode, encodeItem, decode, frameLabel]

/-- A1.6, the encoding of a state into the transcript hash input is injective. STROBE keeps
    operations apart (each absorbs its start position and flags), so distinct states are
    distinct sponge inputs, and a random oracle gives them independent uniform challenges
    (`squeeze`). -/
theorem encode_injective {t₁ t₂ : State} (h : encode t₁ = encode t₂) : t₁ = t₂ :=
  Option.some.inj (by rw [← decode_encode, ← decode_encode t₂, h])

/-! ### Challenges (`Transcript::challenge_bytes`) -/

/-- The one axiom: the `len` bytes squeezed by a STROBE operation stream ending in a PRF of
    `len` bytes. Assumed, not stated in Lean: `oracle` is a random oracle, so distinct
    operation streams give independent uniform bytes (the scope's Fiat-Shamir assumption). -/
axiom oracle : List Op → (len : Nat) → {b : Bytes // b.length = len}

/-- `Transcript::challenge_bytes`: the advanced state `t'`, and the `len` bytes `oracle` draws
    from its operations, those of `t` then meta-AD(`label ‖ LE32(len)`) and PRF(`len`). -/
def squeeze (t : State) (label : Label) (len : Nat) : State × Bytes :=
  let t' := t ++ [.challenge label len]
  (t', (oracle (encode t') len).1)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Transcript.decode_encode' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.decode_encode

/-- info: 'ZkSdk.Transcript.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encode_injective

end ZkSdk.Transcript
