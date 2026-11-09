/-
`Interface/Transcript.lean` - merlin (3.0.0) transcript interface over an axiomatized STROBE
sponge. The state is the list of transcript events; `encode` maps it to merlin's STROBE
operations; the `oracle` axiom maps an operation stream to squeezed bytes.
Trusted, not proven: distinct operation streams give distinct sponge inputs (STROBE frames each
operation with its flags and the previous one's start; byte-level proof deferred). The sponge
as a random oracle is a scope assumption (Fiat-Shamir); `squeezeProbability` takes its squeezed
bytes as uniform (A1.8).

References: merlin https://merlin.cool, STROBE https://eprint.iacr.org/2017/003.
-/
import ZkSdk.Bytes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Vector
-- `Fintype UInt8`, via `FinEnum`.
import Mathlib.Data.FinEnum
import Mathlib.Data.Rat.Defs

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
  /-- `challenge_bytes(label, dest)`, with `len = |dest|`. Recorded: later operations depend on
      it. -/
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

/-- One STROBE operation, as merlin issues it. -/
inductive StrobeOp
  /-- meta-AD (flags `M | A`): framing data. -/
  | metaAD (data : Bytes)
  /-- AD (flag `A`): a message. -/
  | ad (data : Bytes)
  /-- PRF (flags `I | A | C`): squeezes `len` challenge bytes. -/
  | prf (len : Nat)
  deriving DecidableEq

/-- The STROBE operations merlin issues for one transcript event:
    - `Strobe128::new(protocol)` is meta-AD(`protocol`),
    - `append_message(label, m)` is meta-AD(`label ++ le32 |m|`), then AD(`m`),
    - `challenge_bytes(label, dest)` is meta-AD(`label ++ le32 |dest|`), then PRF(`|dest|`).
    merlin absorbs the label and the length in two `meta_ad` calls, the second continuing the
    first (`more = true`), so they form one meta-AD. -/
def encodeItem : Item → List StrobeOp
  | .init p => [.metaAD p]
  | .msg l m => [.metaAD (l ++ le32 m.length), .ad m]
  | .challenge l n => [.metaAD (l ++ le32 n), .prf n]

/-- The STROBE operations merlin issues for a state, event by event. -/
def encode (t : State) : List StrobeOp := t.flatMap encodeItem

/-- The label `l` of a meta-AD's data `l ++ le32 len`: all but its last 4 bytes. -/
def metaLabel (d : Bytes) : Label := d.take (d.length - 4)

/-- A left inverse of `encode`. It reads a state back from its STROBE operations. -/
def decode : List StrobeOp → Option State
  | [] => some []
  -- A meta-AD then an AD: a message.
  | .metaAD d :: .ad m :: r => (decode r).map (.msg (metaLabel d) m :: ·)
  -- A meta-AD then a PRF: a challenge.
  | .metaAD d :: .prf n :: r => (decode r).map (.challenge (metaLabel d) n :: ·)
  -- Any other meta-AD: the protocol's `Strobe128::new`.
  | .metaAD p :: r => (decode r).map (.init p :: ·)
  -- Not the operations of any state.
  | _ => none

/-- `decode` inverts `encode`. -/
theorem decode_encode (t : State) : decode (encode t) = some t := by
  induction t with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | init p =>
      cases r with
      | nil => rfl
      | cons y r => cases y <;> simp_all [encode, encodeItem, decode, metaLabel]
    | msg l m => simp_all [encode, encodeItem, decode, metaLabel]
    | challenge l n => simp_all [encode, encodeItem, decode, metaLabel]

/-- A1.6, `encode` is injective: distinct states give distinct operation streams, so distinct
    `oracle` queries. Proven on this interface; merlin itself is trusted base (header). -/
theorem encode_injective {t₁ t₂ : State} (h : encode t₁ = encode t₂) : t₁ = t₂ :=
  Option.some.inj (by rw [← decode_encode, ← decode_encode t₂, h])

/-! ### Challenges (`Transcript::challenge_bytes`) -/

/-- Maps a STROBE operation stream to the `len` squeezed bytes; the random oracle (header). -/
axiom oracle : List StrobeOp → (len : Nat) → {b : Bytes // b.length = len}

/-- Appends the challenge event to `t`. -/
def appendChallenge (t : State) (label : Label) (len : Nat) : State :=
  t ++ [.challenge label len]

/-- `Transcript::challenge_bytes`: appends the challenge event, and `oracle` of the new state's
    operations. -/
def squeeze (t : State) (label : Label) (len : Nat) : State × Bytes :=
  let t' := appendChallenge t label len
  (t', (oracle (encode t') len).1)

/-- `squeeze` returns `len` bytes. -/
@[simp] theorem squeeze_length (t : State) (label : Label) (len : Nat) :
    (squeeze t label len).2.length = len := (oracle _ _).2

/-- The probability that the `len` bytes of `squeeze` satisfy `E`, counted over `[0, 256^len)`
    through `leBytes` (`squeezeProbability_eq`). Assumed: the bytes are uniform (`oracle`). -/
def squeezeProbability (len : Nat) (E : Bytes → Prop) [DecidablePred E] : ℚ :=
  ((Finset.range (256 ^ len)).filter (fun n => E (leBytes n len))).card / 256 ^ len

/-- `squeezeProbability` is the uniform measure on the `len`-byte strings (`256^len` of them):
    `leBytes · len` is a bijection from `[0, 256^len)` onto them. -/
theorem squeezeProbability_eq (len : Nat) (E : Bytes → Prop) [DecidablePred E] :
    squeezeProbability len E =
      (Finset.univ.filter (fun v : List.Vector UInt8 len => E v.toList)).card / 256 ^ len := by
  unfold squeezeProbability
  congr 1
  refine congrArg Nat.cast (Finset.card_nbij' (β := List.Vector UInt8 len)
    (fun n => ⟨leBytes n len, leBytes_length n len⟩) (fun v => leNat v.toList) ?_ ?_ ?_ ?_)
  · intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2⟩
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using leNat_lt v.toList), ?_⟩
    rw [leBytes_leNat v.toList_length]; exact (Finset.mem_filter.mp hv).2
  · intro n hn
    exact (leNat_leBytes n len).trans
      (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
  · intro v _
    exact List.Vector.toList_injective (leBytes_leNat v.toList_length)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/-- info: 'ZkSdk.Transcript.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.decode_encode

/-- info: 'ZkSdk.Transcript.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encode_injective

/--
info: 'ZkSdk.Transcript.squeezeProbability_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.squeezeProbability_eq

end ZkSdk.Transcript
