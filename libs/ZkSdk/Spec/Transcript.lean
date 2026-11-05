/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`. merlin itself is `Interface/Transcript.lean`; nothing
here is assumed.

A1.6: `challengeScalar_query_injective` below, the sdk half; the merlin half is
`encode_injective`. Also here: the sequence each verifier absorbs, kept apart by the separators
(DS1-DS3). Instruction-level domain strings live in the program crate (DS2), not here.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve

/- Everything downstream of the `oracle` axiom is noncomputable. -/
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
def challengeScalar (t : State) (l : Label) : Curve.Scalar × State :=
  let (t', b) := squeeze t l Curve.wideLen
  (Curve.ofBytesWide b, t')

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

/-- A1.6, sdk half: `challengeScalar`'s operation stream determines its state and label. -/
theorem challengeScalar_query_injective {t₁ t₂ : State} {l₁ l₂ : Label}
    (h : encode (appendChallenge t₁ l₁ Curve.wideLen) =
      encode (appendChallenge t₂ l₂ Curve.wideLen)) :
    t₁ = t₂ ∧ l₁ = l₂ := by
  obtain ⟨ht, hl⟩ := List.append_inj' (encode_injective h) rfl
  exact ⟨ht, by simpa using hl⟩

-- Axiom pin.
/--
info: 'ZkSdk.Transcript.challengeScalar_query_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.challengeScalar_query_injective

end ZkSdk.Transcript
