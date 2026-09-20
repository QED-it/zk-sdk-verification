/-
`Interface/Transcript.lean` - the axiomatized merlin transcript (STROBE sponge).

The second of the two axiomatized interfaces named by `docs/zk-sdk-scope.md`;
`Interface/Curve.lean` is the first and `Interface/Kdf.lean` this one's HKDF half. Only
merlin's surface is here - the sdk wrappers, separators and A1.6-A1.8 are
`Spec/Transcript.lean`.

**Model.** The transcript state *is* its event history: `State := List Item`. Absorbing is
appending, and one axiom - `challengeOf` - maps a history and a label to squeezed bytes.
merlin's STROBE state is not literally a list, so this is a model of it, justified by the
fact that STROBE's framing is injective on the absorbed sequence; the differential harness
tests the model against the running Rust. Collision resistance of the STROBE sponge is a
named assumption under the scope's Fiat-Shamir / random-oracle item, not a Lean axiom.

`Transcript::new` starts with merlin's STROBE init (`Strobe128("Merlin v1.0")`), then the
domain under `b"dom-sep"`. `append_u64` is sugar for `append_message` of the 8-byte LE
encoding: merlin does not distinguish those at the sponge.

Deferred (this is a first cut): a byte-level realization of `challengeOf`.
-/
import ZkSdk.Bytes

/- Everything downstream of the `challengeOf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-- A transcript label - the `&'static [u8]` first argument of every merlin operation. -/
abbrev Label := Bytes

/-- One transcript event. `init` is merlin's `Strobe128` protocol string, not a labeled
    append. `challenge` is recorded because merlin's `challenge_bytes` mutates the state:
    protocols that squeeze more than once (the range proof squeezes `y, z, x, w, u`) absorb
    into a state that depends on the earlier squeezes. `append_u64` is not a constructor:
    it is `msg` of the 8-byte LE encoding. -/
inductive Item
  | init (protocol : Bytes)
  | msg (label : Label) (bytes : Bytes)
  | challenge (label : Label)
  deriving DecidableEq

/-- The transcript state: its event history. -/
abbrev State := List Item

/-- `b"dom-sep"`, the label merlin frames domain separators under. -/
def domSep : Label := b!"dom-sep"

/-- merlin's STROBE protocol identifier, `Strobe128("Merlin v1.0")`. -/
def merlinInit : Bytes := b!"Merlin v1.0"

/-! ### The merlin operations (`merlin::Transcript`) -/

/-- `Transcript::new` - STROBE init, then the domain absorbed under `b"dom-sep"`. -/
def new (domain : Bytes) : State := [.init merlinInit, .msg domSep domain]

/-- `Transcript::append_message`. -/
def absorb (t : State) (label : Label) (bytes : Bytes) : State := t ++ [.msg label bytes]

/-- `Transcript::append_u64` - merlin implements this as `append_message` of LE8. -/
def absorbU64 (t : State) (label : Label) (n : Nat) : State := absorb t label (le8 n)

/-- **The core axiom of this interface**: the bytes merlin squeezes, as a function of the
    history absorbed so far and the squeeze label. Everything else here is a definition or
    a property of this function. -/
axiom challengeOf : State → Label → Bytes

/-- `Transcript::challenge_bytes` - the squeezed bytes, plus the advanced state. -/
def squeeze (t : State) (label : Label) : State × Bytes :=
  (t ++ [.challenge label], challengeOf t label)

end ZkSdk.Transcript
