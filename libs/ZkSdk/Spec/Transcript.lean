/-
`Spec/Transcript.lean` - the sdk's transcript usage (A1.6-A1.8). Target: `Transcript`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/transcript.rs`, `TranscriptProtocol`, plus
`solana_zk_sdk::TRANSCRIPT_DOMAIN`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. merlin itself is `Interface/Transcript.lean`; nothing here is a Lean
axiom (the A1.6 and A1.8 probabilities assume uniform squeezed bytes, see `collisionProbability`
and `challengeProbability`).

A1.6, A1.7 and A1.8 are the theorems marked below, stated on the definitions here;
`Bridge/Transcript.lean` refines each `TranscriptProtocol` method to its counterpart. The domain
separators (A2, DS1-DS3) keep different proofs' sequences apart.
-/
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Curve
import Mathlib.Data.Int.CardIntervalMod

/- Everything downstream of the `oracle` axiom is noncomputable. -/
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

/-- `P(challenge = s)`: the number of `n < 2^512` with `n mod ℓ = s`, divided by `2^512`.
    Here `n` is the 64 squeezed bytes read as a number (`leNat`). Assumes the 64 squeezed
    bytes are uniform, i.e. merlin's sponge is a random oracle (the scope's Fiat-Shamir
    assumption); `challengeOf` itself has no distribution. -/
def challengeProbability (s : Curve.Scalar) : ℚ :=
  ((Finset.range (2 ^ 512)).filter (fun n : ℕ => (n : ZMod Curve.ell) = s)).card / 2 ^ 512

-- norm_num evaluates 2 ^ 512, above the default exponent threshold (256).
set_option exponentiation.threshold 512 in
/-- A1.8, unbiased: the challenge is within statistical distance `2^-260` of uniform. -/
theorem challengeProbability_close_to_uniform :
    (1 / 2 : ℚ) * ∑ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell| ≤ 1 / 2 ^ 260 := by
  -- Each term is at most `1 / N`, with `N = 2^512` kept symbolic.
  have hterm : ∀ s : Curve.Scalar, |challengeProbability s - 1 / Curve.ell| ≤ 1 / 2 ^ 512 := by
    intro s
    unfold challengeProbability
    rw [← Nat.cast_ofNat (R := ℚ) (n := 2), ← Nat.cast_pow]
    have hN : 0 < (2 : ℕ) ^ 512 := by positivity
    generalize (2 : ℕ) ^ 512 = N at hN ⊢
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

/-! ### A1.6: merlin's transcript framing is injective

A challenge is `oracle` of the STROBE operations that draw it (`Interface/Transcript.lean`).
Those operations determine the history, label and length that produced them: a meta-AD followed
by an AD is a message, followed by a PRF a challenge, and otherwise the protocol's
`Strobe128::new`. Distinct (history, label, length) triples therefore query the oracle at
distinct points.

What carries this is STROBE marking each operation with its flags. The `LE32` length merlin
frames each label with is not needed to decode the operations, and the decoder ignores it: a
message of `2^32` bytes has the same `LE32` as the empty one, yet the two streams still differ. -/

/-- The label of merlin's framing data `label ‖ LE32(len)`: all but its last 4 bytes. -/
def frameLabel (d : Bytes) : Label := d.take (d.length - 4)

/-- Reads a history back from the STROBE operations merlin issues for it (`encodeHistory`).
    `none` when the stream does not split into items' operations. -/
def decodeHistory : List Op → Option State
  | [] => some []
  | .metaAD d :: .ad m :: r => (decodeHistory r).map (.msg (frameLabel d) m :: ·)
  | .metaAD d :: .prf n :: r => (decodeHistory r).map (.challenge (frameLabel d) n :: ·)
  | .metaAD p :: r => (decodeHistory r).map (.init p :: ·)
  | _ => none

/-- The framing data of a label is the label, then 4 bytes: `frameLabel` recovers the label. -/
@[simp] theorem frameLabel_append_le32 (l : Label) (n : Nat) : frameLabel (l ++ le32 n) = l := by
  simp [frameLabel]

/-- Every item's operations start with a meta-AD, so a history's are empty or start with one. -/
theorem encodeHistory_eq_nil_or_metaAD (h : State) :
    encodeHistory h = [] ∨ ∃ d r, encodeHistory h = .metaAD d :: r := by
  cases h with
  | nil => simp [encodeHistory]
  | cons x t => cases x <;> simp [encodeHistory, encodeItem]

/-- A1.6, decoding: `decodeHistory` reads every history back from its STROBE operations. -/
theorem decodeHistory_encodeHistory (h : State) : decodeHistory (encodeHistory h) = some h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    have ih' : decodeHistory (t.flatMap encodeItem) = some t := ih
    cases x with
    | init p =>
      rcases encodeHistory_eq_nil_or_metaAD t with ht | ⟨d, r, ht⟩ <;>
        simp only [encodeHistory] at ht <;>
        simp [encodeHistory, encodeItem, decodeHistory, ht] <;>
        simp_all [encodeHistory, decodeHistory]
    | msg l m => simp [encodeHistory, encodeItem, decodeHistory, ih']
    | challenge l n => simp [encodeHistory, encodeItem, decodeHistory, ih']

/-- A1.6, on histories: distinct histories give distinct STROBE operation streams. No
    side condition: every history, not only those merlin can build, is recovered. -/
theorem encodeHistory_injective : Function.Injective encodeHistory := fun h₁ h₂ h =>
  Option.some.inj (by rw [← decodeHistory_encodeHistory h₁, h, decodeHistory_encodeHistory h₂])

/-- A1.6, injectivity: the STROBE operations that draw a challenge determine its history,
    label and length. -/
theorem encode_injective {h₁ h₂ : State} {l₁ l₂ : Label} {n₁ n₂ : Nat}
    (h : encode h₁ l₁ n₁ = encode h₂ l₂ n₂) : h₁ = h₂ ∧ l₁ = l₂ ∧ n₁ = n₂ := by
  obtain ⟨hh, hc⟩ := List.append_inj' (encodeHistory_injective h) rfl
  simp only [List.cons.injEq, Item.challenge.injEq, and_true] at hc
  exact ⟨hh, hc⟩

/-- A1.6, the oracle: a challenge is `oracle` of the STROBE operations that draw it. -/
theorem challengeOf_eq_oracle (t : State) (l : Label) (n : Nat) :
    challengeOf t l n = oracle (encode t l n) n := rfl

/-- A1.6, distinct queries: distinct (history, label, length) triples query the oracle at
    distinct points. -/
theorem encode_ne_of_ne {h₁ h₂ : State} {l₁ l₂ : Label} {n₁ n₂ : Nat}
    (h : (h₁, l₁, n₁) ≠ (h₂, l₂, n₂)) : encode h₁ l₁ n₁ ≠ encode h₂ l₂ n₂ := by
  intro e
  obtain ⟨rfl, rfl, rfl⟩ := encode_injective e
  exact h rfl

/-- The bytes of a STROBE operation stream with the operation boundaries and flags dropped. -/
def flatten (ops : List Op) : Bytes :=
  ops.flatMap fun
    | .metaAD d => d
    | .ad m => m
    | .prf _ => []

/-- A1.6, the limit of merlin's own framing: without STROBE's operation boundaries, `LE32`
    does not separate transcripts, since labels are not length-prefixed. The message
    `LE32(1) ‖ "z"` under `"x"` and the message `"z"` under `"x" ‖ LE32(5)` flatten to the same
    bytes. So A1.6 rests on STROBE keeping operations apart, a scope assumption. -/
theorem not_flatten_injective :
    flatten (encodeHistory [.msg b!"x" (le32 1 ++ b!"z")]) =
      flatten (encodeHistory [.msg (b!"x" ++ le32 5) b!"z"]) ∧
    ([.msg b!"x" (le32 1 ++ b!"z")] : State) ≠ [.msg (b!"x" ++ le32 5) b!"z"] := by
  decide

/-- `P(two n-byte challenges collide)`: the fraction of pairs of `n`-byte strings that are
    equal. Assumes the two challenges are independent and uniform: `oracle` is a random oracle
    (the scope's Fiat-Shamir assumption), queried at distinct points by `encode_ne_of_ne`.
    `oracle` itself has no distribution. -/
def collisionProbability (n : Nat) : ℚ :=
  ((Finset.univ : Finset (Fin n → Fin 256)).diag.card : ℚ) /
    (Fintype.card (Fin n → Fin 256)) ^ 2

/-- A1.6, collisions: two `n`-byte challenges of distinct triples collide with probability
    `2^(-8n)`. -/
theorem collisionProbability_eq (n : Nat) : collisionProbability n = 1 / 2 ^ (8 * n) := by
  have hpos : (0 : ℚ) < 256 ^ n := by positivity
  simp only [collisionProbability, Finset.diag_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_mul, show ((2 : ℚ) ^ 8) = 256 by norm_num, sq, div_mul_cancel_left₀ hpos.ne',
    one_div]

/-! ### Domain separators (`TranscriptProtocol` `*_domain_separator`)

Each is `Append("dom-sep", name)`, plus `AppendU64("n", n)` or `AppendU64("handles", h)`
when the method is parameterized. Separators only absorb; they never squeeze. Not used by
A1.6-A1.8: the sigma verifiers (A2) absorb them to keep proof types apart. -/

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
info: 'ZkSdk.Transcript.validateAndAppendPoint_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkSdk.Transcript.validateAndAppendPoint_eq

/--
info: 'ZkSdk.Transcript.challengeScalar_wide_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 oracle]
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

/--
info: 'ZkSdk.Transcript.frameLabel_append_le32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.frameLabel_append_le32

/-- info: 'ZkSdk.Transcript.encodeHistory_eq_nil_or_metaAD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encodeHistory_eq_nil_or_metaAD

/--
info: 'ZkSdk.Transcript.decodeHistory_encodeHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.decodeHistory_encodeHistory

/--
info: 'ZkSdk.Transcript.encodeHistory_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encodeHistory_injective

/--
info: 'ZkSdk.Transcript.encode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encode_injective

/-- info: 'ZkSdk.Transcript.challengeOf_eq_oracle' depends on axioms: [oracle] -/
#guard_msgs in #print axioms ZkSdk.Transcript.challengeOf_eq_oracle

/--
info: 'ZkSdk.Transcript.encode_ne_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.encode_ne_of_ne

/-- info: 'ZkSdk.Transcript.not_flatten_injective' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Transcript.not_flatten_injective

/--
info: 'ZkSdk.Transcript.collisionProbability_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Transcript.collisionProbability_eq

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
