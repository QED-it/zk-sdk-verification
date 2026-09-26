/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`. merlin itself is `Interface/Transcript.lean`; nothing
here is assumed.

A1.7 and A1.8 are the theorems marked below. A1.6 ("the challenge is a function of the
absorbed sequence") is definitional in the interface, where `State` is the history, so its
content is per-verifier: which sequence each absorbs, kept apart by the separators below
(DS1-DS3). Instruction-level domain strings live in the program crate (DS2), not here.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve
import Mathlib.Data.Int.CardIntervalMod

/- Everything downstream of the `challengeOf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-- `solana_zk_sdk::TRANSCRIPT_DOMAIN`. -/
def transcriptDomain : Bytes := b!"solana-zk-elgamal-proof-program-v1"

/-! ### The sdk wrappers (`zk-sdk/src/transcript.rs`, `TranscriptProtocol`) -/

/-- `new_zk_elgamal_transcript`: STROBE init, the global domain, then `label` under
    `b"dom-sep"`. -/
def newZkElgamal (label : Label) : State := absorb (new transcriptDomain) domSep label

/-- `append_scalar`. -/
def appendScalar (t : State) (l : Label) (s : Curve.Scalar) : State :=
  absorb t l (Curve.scalarBytes s)

/-- `append_point`. -/
def appendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : State :=
  absorb t l (Curve.cpBytes p)

/-- `validate_and_append_point` (A1.7). `none` is the `TranscriptError::ValidationError`
    branch: the identity is rejected before anything is absorbed. -/
def validateAndAppendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : Option State :=
  if Curve.isIdentity p then none else some (appendPoint t l p)

/-- `challenge_scalar` (A1.8): squeeze 64 bytes, reduce wide. -/
def challengeScalar (t : State) (l : Label) : State × Curve.Scalar :=
  let (t', b) := squeeze t l
  (t', Curve.ofBytesWide b)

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

/-- A1.7, the definitional half: a rejected point leaves no trace, and an accepted one
    absorbs exactly its encoding. The wire-bytes half is
    `Curve.ne_zero_of_not_isIdentity`. -/
theorem validateAndAppendPoint_eq (t : State) (l : Label) (p : Curve.CompressedPoint) :
    validateAndAppendPoint t l p =
      if Curve.isIdentity p then none else some (t ++ [.msg l (Curve.cpBytes p)]) := rfl

/-- A1.8, the squeezed scalar: the 64 challenge bytes, little-endian, reduced mod `ℓ`.
    Definitional; that dalek's `from_bytes_mod_order_wide` computes this is a binding for
    the bridge that first needs it. -/
theorem challengeScalar_spec (t : State) (l : Label) :
    (challengeScalar t l).2 = (leNat (challengeOf t l) : ZMod Curve.ell) := rfl

/-- A1.8, equidistribution: every residue mod `ℓ` has `⌊2^512/ℓ⌋` or `⌊2^512/ℓ⌋ + 1`
    preimages among the `2^512` inputs of the wide reduction, so over uniform input the
    distance from uniform is below `ℓ/2^512 < 2^-259`. -/
theorem wide_reduction_equidistributed (z : ZMod Curve.ell) :
    Nat.count (fun n => (n : ZMod Curve.ell) = z) (2 ^ 512) = 2 ^ 512 / Curve.ell ∨
    Nat.count (fun n => (n : ZMod Curve.ell) = z) (2 ^ 512) = 2 ^ 512 / Curve.ell + 1 := by
  have hp : (fun n : ℕ => (n : ZMod Curve.ell) = z) = (· ≡ z.val [MOD Curve.ell]) := by
    ext n; rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [hp, Nat.count_modEq_card (hr := Curve.ell_prime.pos)]
  by_cases h : z.val % Curve.ell < 2 ^ 512 % Curve.ell
  · exact Or.inr (by rw [if_pos h])
  · exact Or.inl (by rw [if_neg h, Nat.add_zero])

end ZkSdk.Transcript
