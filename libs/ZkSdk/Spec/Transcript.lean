/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`. merlin itself is `Interface/Transcript.lean`.

A1.6 is `encode_injective` (`Interface/Transcript.lean`) and `challengeScalar_query_injective`.
A1.7 is `validateAndAppendPoint_eq_none_of_isIdentity`, plus `Curve.ne_zero_of_not_isIdentity`
for wire bytes.
A1.8 is `challengeScalar_wide_reduction` and `challengeProbability_close_to_uniform`.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve
import Mathlib.Data.Int.CardIntervalMod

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

/-! ### A1.6-A1.8 -/

/-- A1.6 for `challengeScalar`: its oracle query determines its state and label. -/
theorem challengeScalar_query_injective {t₁ t₂ : State} {l₁ l₂ : Label}
    (h : encode (appendChallenge t₁ l₁ Curve.wideLen) =
      encode (appendChallenge t₂ l₂ Curve.wideLen)) :
    t₁ = t₂ ∧ l₁ = l₂ := by
  obtain ⟨ht, hl⟩ := List.append_inj' (encode_injective h) rfl
  exact ⟨ht, by simpa using hl⟩

/-- A1.7: the identity point is rejected before absorption. -/
theorem validateAndAppendPoint_eq_none_of_isIdentity (t : State) (l : Label)
    {p : Curve.CompressedPoint} (h : Curve.isIdentity p) :
    validateAndAppendPoint t l p = none := by
  simp [validateAndAppendPoint, h]

/-- A1.8, 64-byte wide reduction, by definition: the challenge is the 64 bytes `b` squeezed
    under `l`, read as a little-endian number `leNat b` and reduced mod `ℓ`. -/
theorem challengeScalar_wide_reduction (t : State) (l : Label) :
    let b := (squeeze t l 64).2
    b.length = 64 ∧ (challengeScalar t l).1 = (leNat b : ZMod Curve.ell) :=
  ⟨squeeze_length t l 64, rfl⟩

/-- The probability that the challenge of `challengeScalar` is `s`.
    Assumed: its 64 squeezed bytes are uniform (`oracle`). -/
def challengeProbability (s : Curve.Scalar) : ℚ :=
  squeezeProbability 64 (fun b => Curve.ofBytesWide b = s)

/-- A1.8, the count behind the bound: of `n < N`, each scalar is the reduction of `⌊N / ℓ⌋` or
    `⌊N / ℓ⌋ + 1`; the challenge is the case `N = 2^512`. -/
theorem card_natCast_fiber (N : ℕ) (s : Curve.Scalar) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s)).card = N / Curve.ell ∨
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s)).card =
      N / Curve.ell + 1 := by
  have key : (Finset.range N).filter (fun n : ℕ => (n : ZMod Curve.ell) = s) =
      (Finset.range N).filter (· ≡ s.val [MOD Curve.ell]) :=
    Finset.filter_congr fun n _ => by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [key, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ Curve.ell_prime.pos]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

-- norm_num evaluates 2 ^ 512, above the default exponent threshold (256).
set_option exponentiation.threshold 512 in
/-- A1.8, near-uniform: the challenge distribution (`challengeProbability`) is within
    statistical distance `2^-260` of uniform. -/
theorem challengeProbability_close_to_uniform :
    (1 / 2 : ℚ) * ∑ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell| ≤
      1 / 2 ^ 260 := by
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
    have hc := card_natCast_fiber N s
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

/-! ### A2: domain separators (`TranscriptProtocol` `*_domain_separator`)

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
info: 'ZkSdk.Transcript.challengeScalar_query_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.challengeScalar_query_injective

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
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.challengeScalar_wide_reduction

/--
info: 'ZkSdk.Transcript.card_natCast_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.card_natCast_fiber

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

/--
info: 'ZkSdk.Transcript.transcriptDomain_not_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.transcriptDomain_not_sep

/-- info: 'ZkSdk.Transcript.nLabel_ne_handlesLabel' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.nLabel_ne_handlesLabel

end ZkSdk.Transcript
