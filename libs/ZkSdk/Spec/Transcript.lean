/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`. merlin itself is `Interface/Transcript.lean`; nothing
here is assumed.

A1.7 and A1.8's arithmetic half are the theorems marked below; both are lifted to the extracted
code in `Bridge/Transcript.lean`. A1.6 ("the challenge is a function of the absorbed
sequence") is definitional in the interface, where `State` is the history, so its content is
per-verifier: which sequence each absorbs, kept apart by the separators below (DS1-DS3).
Instruction-level domain strings live in the program crate (DS2), not here.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve
import Mathlib.Data.Int.CardIntervalMod

/- Everything downstream of the `challengeOf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-! ## A1: the transcript core (A1.6-A1.8) -/

/-! ### The sdk's transcript usage (`zk-sdk/src/transcript.rs`, `TranscriptProtocol`)

A proof's transcript opens on the global domain and the proof's label. Prover messages are
absorbed under their labels: scalars and points by their canonical 32-byte encodings, after
rejecting the identity where the protocol requires it. Challenges are scalars reduced from
`wideLen` (64) squeezed bytes. -/

/-- The global transcript domain, `solana_zk_sdk::TRANSCRIPT_DOMAIN`. -/
def transcriptDomain : Bytes := b!"solana-zk-elgamal-proof-program-v1"

/-- A proof's transcript: the global domain, then the proof's `label`, both under
    `b"dom-sep"`. -/
def newZkElgamal (label : Label) : State := absorb (new transcriptDomain) domSep label

/-- Absorbs scalar `s` under `l`, as its canonical 32-byte encoding. -/
def appendScalar (t : State) (l : Label) (s : Curve.Scalar) : State :=
  absorb t l (Curve.scalarBytes s)

/-- Absorbs point `p` under `l`, as its 32-byte compressed encoding. -/
def appendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : State :=
  absorb t l (Curve.cpBytes p)

/-- Absorbs point `p` under `l`, or rejects it (`none`) if it is the identity. -/
def validateAndAppendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : Option State :=
  if Curve.isIdentity p then none else some (appendPoint t l p)

/-- Draws a challenge under `l`: squeezes 64 bytes from `t` and reduces them mod `ℓ`.
    Returns `(challenge, transcript)`, the transcript recording that this challenge was drawn. -/
def challengeScalar (t : State) (l : Label) : Curve.Scalar × State :=
  let (t', b) := squeeze t l Curve.wideLen
  (Curve.ofBytesWide b, t')

/-- A1.7, on the encoding: an all-zero encoding (the identity's) is rejected and leaves
    the transcript unchanged; any other is absorbed as is. That a non-zero encoding never
    decompresses to the identity is `Curve.ne_zero_of_not_isIdentity`. -/
theorem validateAndAppendPoint_eq (t : State) (l : Label) (p : Curve.CompressedPoint) :
    validateAndAppendPoint t l p =
      if Curve.isIdentity p then none else some (t ++ [.msg l (Curve.cpBytes p)]) := rfl

/-- A1.8, 64-byte wide reduction, by definition: the challenge is the 64 bytes `b` squeezed
    under `l`, read as a little-endian number `leNat b` and reduced mod `ℓ`. -/
theorem challengeScalar_wide_reduction (t : State) (l : Label) :
    let b := (squeeze t l 64).2
    b.length = 64 ∧ (challengeScalar t l).1 = (leNat b : ZMod Curve.ell) :=
  ⟨(challengeOf t l 64).2, rfl⟩

/-- A1.8, the arithmetic half: wide reduction is near-uniform. Of the `2^512` values a
    `wideLen`-byte string reads as (`leNat`), each residue mod `ℓ` is hit `2^512 / ℓ` or
    `2^512 / ℓ + 1` times, so a uniform squeeze gives each scalar probability within
    `ℓ / 2^512` (about `2^-259`) of another's. The squeeze-then-reduce half is
    `Bridge/Transcript.lean`'s `challenge_scalar_eq`. -/
theorem wide_reduction_count (v : Nat) :
    (2 ^ (8 * Curve.wideLen)).count (· ≡ v [MOD Curve.ell]) =
        2 ^ (8 * Curve.wideLen) / Curve.ell ∨
      (2 ^ (8 * Curve.wideLen)).count (· ≡ v [MOD Curve.ell]) =
        2 ^ (8 * Curve.wideLen) / Curve.ell + 1 := by
  rw [Nat.count_modEq_card _ Curve.ell_prime.pos]
  split_ifs <;> simp

/-! ## A2: domain separators

Not used by A1.6-A1.8: the sigma verifiers (A2) absorb them to keep proof types apart. -/

/-! ### Domain separators (`TranscriptProtocol` `*_domain_separator`)

Each is `Append("dom-sep", name)`, plus `AppendU64("n", n)` or `AppendU64("handles", h)`
when the method is parameterized. Separators only absorb; they never squeeze. -/

def nLabel : Label := b!"n"
def handlesLabel : Label := b!"handles"

def rangeProof : Bytes := b!"range-proof"
def innerProduct : Bytes := b!"inner-product"
def ciphertextCiphertextEquality : Bytes := b!"ciphertext-ciphertext-equality-proof"
def ciphertextCommitmentEquality : Bytes := b!"ciphertext-commitment-equality-proof"
def zeroCiphertext : Bytes := b!"zero-ciphertext-proof"
def validity : Bytes := b!"validity-proof"
def batchedValidity : Bytes := b!"batched-validity-proof"
def percentageWithCap : Bytes := b!"percentage-with-cap-proof"
def pubkey : Bytes := b!"pubkey-proof"

/-- The nine proof-type payloads, in `transcript.rs` declaration order. -/
def sepNames : List Bytes :=
  [rangeProof, innerProduct, ciphertextCiphertextEquality, ciphertextCommitmentEquality,
    zeroCiphertext, validity, batchedValidity, percentageWithCap, pubkey]

def appendDomSep (t : State) (name : Bytes) : State := absorb t domSep name

def rangeProofSep (t : State) (n : Nat) : State :=
  absorbU64 (appendDomSep t rangeProof) nLabel n

def innerProductSep (t : State) (n : Nat) : State :=
  absorbU64 (appendDomSep t innerProduct) nLabel n

def ciphertextCiphertextEqualitySep (t : State) : State :=
  appendDomSep t ciphertextCiphertextEquality

def ciphertextCommitmentEqualitySep (t : State) : State :=
  appendDomSep t ciphertextCommitmentEquality

def zeroCiphertextSep (t : State) : State :=
  appendDomSep t zeroCiphertext

def validitySep (t : State) (handles : Nat) : State :=
  absorbU64 (appendDomSep t validity) handlesLabel handles

def batchedValiditySep (t : State) (handles : Nat) : State :=
  absorbU64 (appendDomSep t batchedValidity) handlesLabel handles

def percentageWithCapSep (t : State) : State :=
  appendDomSep t percentageWithCap

def pubkeySep (t : State) : State :=
  appendDomSep t pubkey

/-! ### Free consequences -/

/-- merlin's `append_u64` is `append_message` of the 8-byte LE encoding. -/
theorem absorbU64_eq (t : State) (l : Label) (n : Nat) :
    absorbU64 t l n = t ++ [.msg l (le8 n)] := rfl

/-- A separator absorbs its proof-type name under `b"dom-sep"`. -/
theorem appendDomSep_eq (t : State) (name : Bytes) :
    appendDomSep t name = t ++ [.msg domSep name] := rfl

/-- A parameterized separator absorbs its name, then the LE8 parameter. -/
theorem appendDomSepU64_eq (t : State) (name : Bytes) (l : Label) (n : Nat) :
    absorbU64 (appendDomSep t name) l n =
      t ++ [.msg domSep name, .msg l (le8 n)] := by
  simp [appendDomSep, absorbU64, absorb]

/-- DS1: the nine proof-type strings are pairwise distinct. -/
theorem sepNames_pairwise_distinct : sepNames.Pairwise (· ≠ ·) := by
  decide

/-- DS2, the half that lives in this crate: the deployment domain is not a proof-type
    name. Instruction labels are not copied here. -/
theorem transcriptDomain_not_sep : transcriptDomain ∉ sepNames := by
  decide

/-- DS3: the two parameterized-separator labels differ. Proof-type names are DS1, and the
    arity half is `le8_inj` (`ZkSdk/Bytes.lean`). -/
theorem nLabel_ne_handlesLabel : nLabel ≠ handlesLabel := by decide

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Transcript.validateAndAppendPoint_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.validateAndAppendPoint_eq

/--
info: 'ZkSdk.Transcript.challengeScalar_wide_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 challengeOf]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.challengeScalar_wide_reduction

/--
info: 'ZkSdk.Transcript.wide_reduction_count' depends on axioms: [propext, Classical.choice, Quot.sound, Curve.ell_prime]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.wide_reduction_count

end ZkSdk.Transcript
