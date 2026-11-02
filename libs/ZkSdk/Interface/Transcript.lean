/-
`Interface/Transcript.lean` - the axiomatized merlin transcript (STROBE sponge). The sdk
wrappers, separators and A1.6-A1.8 are `Spec/Transcript.lean`; the HKDF half of this
interface is `Interface/Kdf.lean`.

The state is the event history, `State := List Item`. Absorbing appends; the one axiom
`challengeOf` maps a history, label and length to the squeezed bytes. This models merlin's STROBE
state, whose framing is injective on the absorbed sequence. Collision resistance of the
sponge is a scope assumption (Fiat-Shamir), not a Lean axiom.

Deferred: a byte-level realization of `challengeOf`.
-/
import ZkSdk.Bytes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

/- Everything downstream of the `challengeOf` axiom is noncomputable. -/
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

/-- The one axiom: the `len` bytes merlin squeezes from a history and a label. -/
axiom challengeOf : State → Label → (len : Nat) → {b : Bytes // b.length = len}

/-- `Transcript::challenge_bytes`: the squeezed bytes and the advanced state. -/
def squeeze (t : State) (label : Label) (len : Nat) : State × Bytes :=
  (t ++ [.challenge label len], (challengeOf t label len).1)

/-- The probability that `len` squeezed bytes satisfy `E`, if they are uniform.
    `challengeOf` is deterministic. Uniformity is the scope's Fiat-Shamir assumption
    (random oracle). The `len`-byte strings are counted as `leBytes n len`, `n < 256^len`. -/
def squeezeProbability (len : Nat) (E : Bytes → Prop) [DecidablePred E] : ℚ :=
  ((Finset.range (256 ^ len)).filter (fun n => E (leBytes n len))).card / 256 ^ len

end ZkSdk.Transcript
