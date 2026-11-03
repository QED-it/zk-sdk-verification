/-
`Interface/Transcript.lean` - the axiomatized merlin transcript (STROBE sponge), and A1.6.
The sdk wrappers, separators, A1.7 and A1.8 are `Spec/Transcript.lean`; the HKDF half of this
interface is `Interface/Kdf.lean`.

The state is the event history, `State := List Item`. Absorbing appends. `encode` is the
stream of STROBE operations merlin issues for a history (`merlin/src/transcript.rs`), and the
one axiom `oracle` maps such a stream to the squeezed bytes: a challenge is `oracle` of the
stream that draws it. The encoding is injective (`encode_injective`, A1.6). Assumed, not
Lean axioms: that STROBE's duplex keeps operation boundaries and flags apart, that a challenge
acts as a hash of its operation stream (the duplex/sponge equivalence), and that this hash is a
random oracle (the scope's Fiat-Shamir assumption).

`encode` follows merlin 3.0.0 operation for operation. merlin's own `equivalence_simple` and
`equivalence_complex` tests replay a transcript as exactly these operations through `strobe-rs`
and get the same challenges.
-/
import ZkSdk.Bytes

/- Everything downstream of the `oracle` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-- A transcript label, the `&'static [u8]` first argument of every merlin operation. -/
abbrev Label := Bytes

/-- One transcript event. `init` is merlin's `Strobe128` protocol string. `challenge` is
    recorded because `challenge_bytes` mutates the state, so later absorptions depend on
    earlier squeezes (the range proof squeezes `y, z, x, w, u`); merlin absorbs its length
    too. `append_u64` is `msg` of the 8-byte LE encoding, not a constructor. -/
inductive Item
  | init (protocol : Bytes)
  | msg (label : Label) (bytes : Bytes)
  | challenge (label : Label) (len : Nat)
  deriving DecidableEq

/-- The transcript state: its event history. -/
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

/-- One STROBE operation, as merlin issues it. A new operation absorbs its flags and where the
    previous one began; merlin's second `meta_ad` call continues the first (`more = true`), so
    a label and its length are one operation. -/
inductive Op
  /-- meta-AD (flags `M | A`): framing data. -/
  | metaAD (data : Bytes)
  /-- AD (flag `A`): a message. -/
  | ad (data : Bytes)
  /-- PRF (flags `I | A | C`): squeezes `len` challenge bytes. -/
  | prf (len : Nat)
  deriving DecidableEq

/-- The STROBE operations merlin issues for one history item:
    `Strobe128::new(protocol)` is meta-AD(`protocol`); `append_message(label, m)` is
    meta-AD(`label ‖ LE32(|m|)`), then AD(`m`); `challenge_bytes(label, dest)` is
    meta-AD(`label ‖ LE32(len)`), then PRF(`len`). -/
def encodeItem : Item → List Op
  | .init p => [.metaAD p]
  | .msg l m => [.metaAD (l ++ le32 m.length), .ad m]
  | .challenge l n => [.metaAD (l ++ le32 n), .prf n]

/-- The STROBE operations merlin issues for a history, item by item. -/
def encodeHistory (h : State) : List Op := h.flatMap encodeItem

/-- The STROBE operations that draw `len` challenge bytes under `l` after history `h`. -/
def encode (h : State) (l : Label) (len : Nat) : List Op :=
  encodeHistory (h ++ [.challenge l len])

/-- The label of merlin's framing data `label ‖ LE32(len)`: all but its last 4 bytes. -/
def frameLabel (d : Bytes) : Label := d.take (d.length - 4)

/-- Reads a history back from the STROBE operations merlin issues for it (`encodeHistory`): a
    meta-AD followed by an AD is a message, followed by a PRF a challenge, and otherwise the
    protocol's `Strobe128::new`. `none` when the stream does not split into items'
    operations. -/
def decodeHistory : List Op → Option State
  | [] => some []
  | .metaAD d :: .ad m :: r => (decodeHistory r).map (.msg (frameLabel d) m :: ·)
  | .metaAD d :: .prf n :: r => (decodeHistory r).map (.challenge (frameLabel d) n :: ·)
  | .metaAD p :: r => (decodeHistory r).map (.init p :: ·)
  | _ => none

/-- `decodeHistory` reads every history back from its STROBE operations. -/
theorem decodeHistory_encodeHistory (h : State) : decodeHistory (encodeHistory h) = some h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | init p =>
      cases t with
      | nil => rfl
      | cons y t => cases y <;> simp_all [encodeHistory, encodeItem, decodeHistory, frameLabel]
    | msg l m => simp_all [encodeHistory, encodeItem, decodeHistory, frameLabel]
    | challenge l n => simp_all [encodeHistory, encodeItem, decodeHistory, frameLabel]

/-- A1.6, the encoding of a (state, label, length) triple into the transcript hash input is
    injective.
    Distinct (state, label, length) triples give distinct STROBE operations.
    STROBE keeps operations apart (each absorbs its start position and flags), so distinct triples
    are distinct sponge inputs, and a random oracle gives them independent uniform challenges. -/
theorem encode_injective {h₁ h₂ : State} {l₁ l₂ : Label} {n₁ n₂ : Nat}
    (h : encode h₁ l₁ n₁ = encode h₂ l₂ n₂) : h₁ = h₂ ∧ l₁ = l₂ ∧ n₁ = n₂ := by
  have he : h₁ ++ [.challenge l₁ n₁] = h₂ ++ [.challenge l₂ n₂] := Option.some.inj (by
    rw [← decodeHistory_encodeHistory, ← decodeHistory_encodeHistory (h₂ ++ _)]
    exact congrArg decodeHistory h)
  obtain ⟨hh, hc⟩ := List.append_inj' he rfl
  simp only [List.cons.injEq, Item.challenge.injEq, and_true] at hc
  exact ⟨hh, hc⟩

/-! ### Challenges (`Transcript::challenge_bytes`) -/

/-- The one axiom: the `len` bytes squeezed by a STROBE operation stream ending in a PRF of
    `len` bytes. -/
axiom oracle : List Op → (len : Nat) → {b : Bytes // b.length = len}

/-- The `len` bytes merlin squeezes from a history and a label: `oracle` of the operations that
    draw them. -/
def challengeOf (t : State) (l : Label) (len : Nat) : {b : Bytes // b.length = len} :=
  oracle (encode t l len) len

/-- `Transcript::challenge_bytes`: the squeezed bytes and the advanced state. -/
def squeeze (t : State) (label : Label) (len : Nat) : State × Bytes :=
  (t ++ [.challenge label len], (challengeOf t label len).1)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Transcript.decodeHistory_encodeHistory' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.decodeHistory_encodeHistory

/-- info: 'ZkSdk.Transcript.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encode_injective

end ZkSdk.Transcript
