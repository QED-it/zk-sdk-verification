/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. merlin itself is `Interface/Transcript.lean`; nothing here is a Lean
axiom (A1.8's probability is over uniform squeezed bytes, `squeezeProbability`).

A1.7 and A1.8 are the theorems marked below, stated on the definitions here;
`Bridge/Transcript.lean` refines each `TranscriptProtocol` method to its counterpart. A1.6 has
no theorem yet. The domain separators (A2, DS1-DS3) keep different proofs' sequences apart.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve
import Mathlib.Data.Int.CardIntervalMod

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

/-- A1.7: the identity point, whose encoding is all zeros, is rejected before absorption.
    That a non-zero encoding never decompresses to the identity is
    `Curve.ne_zero_of_not_isIdentity`. -/
theorem validateAndAppendPoint_eq_none_of_isIdentity (t : State) (l : Label)
    {p : Curve.CompressedPoint} (h : Curve.isIdentity p) :
    validateAndAppendPoint t l p = none := by
  simp [validateAndAppendPoint, h]

/-- A1.8, 64-byte wide reduction, by definition: the challenge is the 64 bytes `b` squeezed
    under `l`, read as a little-endian number `leNat b` and reduced mod `ℓ`. -/
theorem challengeScalar_wide_reduction (t : State) (l : Label) :
    let b := (squeeze t l 64).2
    b.length = 64 ∧ (challengeScalar t l).1 = (leNat b : ZMod Curve.ell) :=
  ⟨(challengeOf t l 64).2, rfl⟩

/-- `P(challenge = s)`, for 64 uniform squeezed bytes. -/
def challengeProbability (s : Curve.Scalar) : ℚ :=
  squeezeProbability 64 (fun b => Curve.ofBytesWide b = s)

-- norm_num evaluates 2 ^ 512, above the default exponent threshold (256).
set_option exponentiation.threshold 512 in
/-- A1.8, unbiased: the challenge is within statistical distance `2^-260` of uniform. -/
theorem challengeProbability_close_to_uniform :
    (1 / 2 : ℚ) * ∑ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell| ≤ 1 / 2 ^ 260 := by
  -- Each term is at most `1 / N`, with `N = 2^512` kept symbolic.
  have hterm : ∀ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell| ≤ 1 / 2 ^ 512 := by
    intro s
    have hdec : (Finset.range (256 ^ 64)).filter
        (fun n => Curve.ofBytesWide (leBytes n 64) = s) =
        (Finset.range (256 ^ 64)).filter (fun n : ℕ => (n : ZMod Curve.ell) = s) :=
      Finset.filter_congr fun n hn => by
        rw [Curve.ofBytesWide, leNat_leBytes, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
    unfold challengeProbability squeezeProbability
    rw [hdec, ← Nat.cast_ofNat (R := ℚ) (n := 256), ← Nat.cast_pow,
      show (2 : ℚ) ^ 512 = ((256 ^ 64 : ℕ) : ℚ) by norm_num]
    have hN : 0 < (256 : ℕ) ^ 64 := by positivity
    generalize (256 : ℕ) ^ 64 = N at hN ⊢
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    have hl : (0 : ℚ) < Curve.ell := by exact_mod_cast Curve.ell_prime.pos
    -- The count is `q` or `q + 1` (`q = ⌊N / ℓ⌋`), so `P(challenge = s)` is `q / N` or
    -- `(q + 1) / N`.
    have hc : ((Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s)).card
        = N / Curve.ell ∨
        ((Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s)).card
        = N / Curve.ell + 1 := by
      have key : (Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s) =
          (Finset.range N).filter (· ≡ s.val [MOD Curve.ell]) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro _
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      rw [key, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ Curve.ell_prime.pos]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    -- `q ℓ ≤ N < (q + 1) ℓ`, so `q / N ≤ 1 / ℓ ≤ (q + 1) / N`, hence
    -- `|P(challenge = s) - 1 / ℓ| ≤ 1 / N`.
    set q := N / Curve.ell
    have hlo : (q : ℚ) * Curve.ell ≤ N := by exact_mod_cast Nat.div_mul_le_self N Curve.ell
    have hhi : (N : ℚ) < q * Curve.ell + Curve.ell := by
      exact_mod_cast Nat.lt_div_mul_add (a := N) Curve.ell_prime.pos
    have h1 : (q : ℚ) / N ≤ 1 / Curve.ell := by
      rw [div_le_div_iff₀ hNq hl]; linarith
    have h2 : 1 / (Curve.ell : ℚ) ≤ q / N + 1 / N := by
      rw [← add_div, div_le_div_iff₀ hl hNq]; linarith
    have hD : (0 : ℚ) < 1 / N := by positivity
    rcases hc with h | h
    · -- `P(challenge = s) = q / N`.
      rw [h, abs_sub_le_iff]
      constructor <;> linarith
    · -- `P(challenge = s) = (q + 1) / N`.
      rw [h, Nat.cast_add_one, add_div, abs_sub_le_iff]
      constructor <;> linarith
  -- Summing the `ℓ` terms: the distance is at most `ℓ / 2^513 < 2^-260`.
  calc (1 / 2 : ℚ) * ∑ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell|
      ≤ 1 / 2 * ∑ _s : Curve.Scalar, (1 / 2 ^ 512 : ℚ) := by
        gcongr with s; exact hterm s
    _ = 1 / 2 * (Curve.ell * (1 / 2 ^ 512)) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ 1 / 2 ^ 260 := by unfold Curve.ell; norm_num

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
/--
info: 'ZkSdk.Transcript.validateAndAppendPoint_eq_none_of_isIdentity' depends on axioms:
 [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.validateAndAppendPoint_eq_none_of_isIdentity

/--
info: 'ZkSdk.Transcript.challengeScalar_wide_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 challengeOf]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.challengeScalar_wide_reduction

/--
info: 'ZkSdk.Transcript.challengeProbability_close_to_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.challengeProbability_close_to_uniform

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
