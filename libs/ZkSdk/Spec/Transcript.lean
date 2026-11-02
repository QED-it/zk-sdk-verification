/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. merlin itself is `Interface/Transcript.lean`; nothing here is a Lean
axiom.

A1.7 is the theorem marked below, stated on the definitions here;
`Bridge/Transcript.lean` refines each `TranscriptProtocol` method to its counterpart. A1.6 has
no theorem yet. The domain separators (A2, DS1-DS3) keep different proofs' sequences apart.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve

/- Everything downstream of the `challengeOf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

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

/-- A1.7, the definitional half: a rejected point leaves no trace, and an accepted one
    absorbs exactly its encoding. The wire-bytes half is
    `Curve.ne_zero_of_not_isIdentity`. -/
theorem validateAndAppendPoint_eq (t : State) (l : Label) (p : Curve.CompressedPoint) :
    validateAndAppendPoint t l p =
      if Curve.isIdentity p then none else some (t ++ [.msg l (Curve.cpBytes p)]) := rfl

/-! ## A2: domain separators

Not used by A1.6-A1.8: the sigma verifiers (A2) absorb them to keep proof types apart. -/

/-! ### Domain separators (`TranscriptProtocol` `*_domain_separator`)

Each is `Append("dom-sep", name)`, plus `AppendU64("n", n)` or `AppendU64("handles", h)`
when the method is parameterized. Separators only absorb; they never squeeze. -/

/-- The label of the range and inner-product separators' parameter `n`. -/
def nLabel : Label := b!"n"
/-- The label of the validity separators' parameter, the number of handles. -/
def handlesLabel : Label := b!"handles"

/-- The range proof's separator name. -/
def rangeProof : Bytes := b!"range-proof"
/-- The inner-product proof's separator name. -/
def innerProduct : Bytes := b!"inner-product"
/-- The ciphertext-ciphertext equality proof's separator name. -/
def ciphertextCiphertextEquality : Bytes := b!"ciphertext-ciphertext-equality-proof"
/-- The ciphertext-commitment equality proof's separator name. -/
def ciphertextCommitmentEquality : Bytes := b!"ciphertext-commitment-equality-proof"
/-- The zero-ciphertext proof's separator name. -/
def zeroCiphertext : Bytes := b!"zero-ciphertext-proof"
/-- The grouped-ciphertext validity proof's separator name. -/
def validity : Bytes := b!"validity-proof"
/-- The batched grouped-ciphertext validity proof's separator name. -/
def batchedValidity : Bytes := b!"batched-validity-proof"
/-- The percentage-with-cap proof's separator name. -/
def percentageWithCap : Bytes := b!"percentage-with-cap-proof"
/-- The pubkey validity proof's separator name. -/
def pubkey : Bytes := b!"pubkey-proof"

/-- The nine proof-type payloads, in `transcript.rs` declaration order. -/
def sepNames : List Bytes :=
  [rangeProof, innerProduct, ciphertextCiphertextEquality, ciphertextCommitmentEquality,
    zeroCiphertext, validity, batchedValidity, percentageWithCap, pubkey]

/-- Absorbs the separator name `name` under `b"dom-sep"`. -/
def appendDomSep (t : State) (name : Bytes) : State := absorb t domSep name

/-- The range proof's separator, for an aggregate bit length `n`. -/
def rangeProofSep (t : State) (n : Nat) : State :=
  absorbU64 (appendDomSep t rangeProof) nLabel n

/-- The inner-product proof's separator, for vectors of length `n`. -/
def innerProductSep (t : State) (n : Nat) : State :=
  absorbU64 (appendDomSep t innerProduct) nLabel n

/-- The ciphertext-ciphertext equality proof's separator. -/
def ciphertextCiphertextEqualitySep (t : State) : State :=
  appendDomSep t ciphertextCiphertextEquality

/-- The ciphertext-commitment equality proof's separator. -/
def ciphertextCommitmentEqualitySep (t : State) : State :=
  appendDomSep t ciphertextCommitmentEquality

/-- The zero-ciphertext proof's separator. -/
def zeroCiphertextSep (t : State) : State :=
  appendDomSep t zeroCiphertext

/-- The grouped-ciphertext validity proof's separator, for `handles` decrypt handles. -/
def validitySep (t : State) (handles : Nat) : State :=
  absorbU64 (appendDomSep t validity) handlesLabel handles

/-- The batched grouped-ciphertext validity proof's separator, for `handles` decrypt
    handles. -/
def batchedValiditySep (t : State) (handles : Nat) : State :=
  absorbU64 (appendDomSep t batchedValidity) handlesLabel handles

/-- The percentage-with-cap proof's separator. -/
def percentageWithCapSep (t : State) : State :=
  appendDomSep t percentageWithCap

/-- The pubkey validity proof's separator. -/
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
/-- info: 'ZkSdk.Transcript.absorbU64_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.absorbU64_eq

/-- info: 'ZkSdk.Transcript.appendDomSep_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.appendDomSep_eq

/-- info: 'ZkSdk.Transcript.appendDomSepU64_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZkSdk.Transcript.appendDomSepU64_eq

/-- info: 'ZkSdk.Transcript.sepNames_pairwise_distinct' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.sepNames_pairwise_distinct

/-- info: 'ZkSdk.Transcript.transcriptDomain_not_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZkSdk.Transcript.transcriptDomain_not_sep

/-- info: 'ZkSdk.Transcript.nLabel_ne_handlesLabel' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.nLabel_ne_handlesLabel

end ZkSdk.Transcript
