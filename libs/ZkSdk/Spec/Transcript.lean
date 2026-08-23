/-

  ---------------------------------------------------------------------------
  WHAT IS TRUSTED HERE

  One primitive is axiomatized: STROBE-128, restricted to the operations
  merlin uses, as an operation-granular sponge.

  Everything else - merlin's framing layer, the zk-sdk TranscriptProtocol
  implementation, the domain-separator table - is an ordinary Lean definition
  over it.

  ---------------------------------------------------------------------------
  SOURCES

  - Official protocol specifications:
      - STROBE spec v1.0.2: https://strobe.sourceforge.io/specs/
      - Merlin: merlin.cool/use/protocol.html
  - Protocol instantiation constants:
      - merlin/src/constants.rs (commit: baecd1c): MERLIN_PROTOCOL_LABEL
      - zk-sdk/src/lib.rs (commit: baecd1c): the transcript domain
      - zk-sdk/src/transcript.rs (commit: baecd1c): domain separators, method shapes

-/

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Abs
import ZkSdk.Spec.Curve

namespace CT.Merlin

/-- ASCII literal as bytes.

TODO: Check Mathlib's string to bytes / utf8 functions to see if we can reuse
them out of the box. The logic below only works b/c the domain separators used
in merlin and the zk-sdk are strings of letters and numbers [a-z0-9]
-/
def ascii (s : String) : Bytes :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- For ASCII strings the UTF-8 encoding is the identity on code
points.  Needed only to connect `ascii` to the actual Rust byte literals; the
harness checks it concretely on the label set. -/
theorem ascii_eq_utf8 (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    ascii s = s.toUTF8.toList := by
  sorry

/-! TRUSTED INTERFACE: STROBE-128

Provenance: STROBE spec v1.0.2, restricted to the operations
merlin's documented protocol uses.

`more = true` continues the immediately preceding operation rather than
starting a new one.  This flag is what makes the interface operation-granular
-/

/-- ## 1. STROBE-128 as merlin uses it.

A `class` rather than bare `axiom`s so that the differential harness can
supply a SECOND, UNTRUSTED, EXECUTABLE instance (a plain Keccak-f[1600] +
STROBE-128 in Lean) while all proofs run against the axiomatized `Sponge`
below.  The scope asks for "an executable instantiation of the specification";
this is the socket it plugs into.  `Spec/` must never import that instance. -/
class SpongeOps (S : Type) where
  /-- STROBE init with a protocol label. -/
  init   : Bytes → S
  /-- meta-AD: absorb framing/metadata. -/
  metaAd : S → Bytes → Bool → S
  /-- AD: absorb data. -/
  ad     : S → Bytes → Bool → S
  /-- KEY: rekey.  Prover-side only (merlin build_rng).  See header. -/
  key    : S → Bytes → Bool → S
  /-- PRF: squeeze `n` bytes and advance the state. -/
  prf    : S → (n : Nat) → Bytes × S
  /-- PRF fills the whole requested buffer.  Required by A1.8 (section 7) and
      not derivable from anything else here. -/
  prf_length : ∀ (s : S) (n : Nat), (prf s n).1.length = n

/-- The trusted STROBE-128 state.  Opaque on purpose: no theorem below inspects
    it, and no theorem below may. -/
axiom Sponge : Type

/-- TRUSTED.  Differentially tested against the running Rust (merlin 3.0 with
    `debug-transcript`) and against strobe-rs vectors.  Not proven from
    source. -/
axiom instSpongeOps : SpongeOps Sponge

attribute [instance] instSpongeOps

/-! ## 2. Encodings

Concrete, so they can be proven injective.  Provenance: merlin's documented
`encode_u64` / `encode_usize_as_u32`, both little-endian. -/

/-- `n`-byte little-endian encoding of `k`. -/
def leBytes (n k : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat ((k >>> (8 * i)) % 256)

/-- LE32, as used for every length field in merlin's framing. -/
def le32 (k : Nat) : Bytes := leBytes 4 k

/-- LE64, as used by `append_u64`. -/
def le64 (x : UInt64) : Bytes := leBytes 8 x.toNat

theorem leBytes_length (n k : Nat) : (leBytes n k).length = n := by
  simp [leBytes]

@[simp] theorem le32_length (k : Nat) : (le32 k).length = 4 := leBytes_length 4 k

@[simp] theorem le64_length (x : UInt64) : (le64 x).length = 8 := leBytes_length 8 x.toNat

/-- PROOF.  Injectivity of LE encoding below the representable bound. -/
theorem leBytes_inj {n k₁ k₂ : Nat} (h₁ : k₁ < 2 ^ (8 * n)) (h₂ : k₂ < 2 ^ (8 * n))
    (h : leBytes n k₁ = leBytes n k₂) : k₁ = k₂ := by
  sorry

/-- PROOF. -/
theorem le32_inj {k₁ k₂ : Nat} (h₁ : k₁ < 2 ^ 32) (h₂ : k₂ < 2 ^ 32)
    (h : le32 k₁ = le32 k₂) : k₁ = k₂ :=
  leBytes_inj (by simpa using h₁) (by simpa using h₂) h

/-- PROOF. -/
theorem le64_inj {x y : UInt64} (h : le64 x = le64 y) : x = y := by
  sorry

/-! ### The 2^32 panic-freedom side condition

merlin's `encode_usize_as_u32` ASSERTS `x <= u32::MAX` and panics otherwise.
The section-3 model is therefore faithful only for messages shorter than 2^32
bytes.  Every zk-sdk message is a 32-byte scalar, a 32-byte compressed point,
or an 8-byte u64, so this discharges trivially at every call site - but it is a
genuine hypothesis of the refinement lemma and a panic-freedom obligation for
the Step-2 gap inventory, not a `simp` lemma to be waved through. -/

/-- A merlin operation whose length field fits in the LE32 encoding.
    Precondition of faithfulness, not a property of the sdk. -/
def LenRepresentable (m : Bytes) : Prop := m.length < 2 ^ 32

/-! ## 3. The merlin layer, as DEFINITIONS

Provenance: merlin 3.0 documented transcript protocol.  See the header note on
the status of this section (modeled, differentially tested, not proven).

The transcript IS its operation log.  Nothing here is opaque; the only opaque
thing in scope is `Sponge`. -/

/-- merlin's `MERLIN_PROTOCOL_LABEL`, see src/constants.rs in pinned Merlin repository -/
def merlinProtocolLabel : Bytes := ascii "Merlin v1.0"

/-- A merlin label: `&'static [u8]` in merlin's API. -/
abbrev Label := Bytes

/-- A merlin-level transcript operation.  `msg` covers append_message (and
    hence append_u64); `chal` covers challenge_bytes. -/
inductive Op where
  | msg  (label : Label) (message : Bytes) : Op
  | chal (label : Label) (len : Nat)       : Op
  deriving DecidableEq, Repr

/-- A merlin transcript, modeled as its log of operations.

Deliberately transparent. An opaque state here would make
A1.6 a tautology. -/
structure Transcript where
  log : List Op
  deriving DecidableEq, Repr

namespace Op

/-- Well-formedness: every length field is LE32-representable. -/
def LenOk : Op → Prop
  | .msg _ m  => LenRepresentable m
  | .chal _ n => n < 2 ^ 32

end Op

open SpongeOps

/-- The STROBE state transition for one merlin operation.

`msg`:  meta_ad(label, false); meta_ad(LE32(len), true); ad(message, false)
`chal`: meta_ad(label, false); meta_ad(LE32(len), true); prf(dest, false)

Provenance: merlin.cool/use/protocol.html.

`noncomputable`: `Sponge` and its `SpongeOps` instance are axioms. -/
noncomputable def stepState (s : Sponge) : Op → Sponge
  | .msg l m  => ad (metaAd (metaAd s l false) (le32 m.length) true) m false
  | .chal l n => (prf (metaAd (metaAd s l false) (le32 n) true) n).2

/-- The sponge state reached by a log. -/
noncomputable def stateOf (log : List Op) : Sponge :=
  log.foldl stepState (init merlinProtocolLabel)

/-- Coherence: `stateOf` is a fold, so appending an op steps the state.
    Used implicitly by every log lemma in A2/A3. -/
@[simp] theorem stateOf_append (log : List Op) (o : Op) :
    stateOf (log ++ [o]) = stepState (stateOf log) o := by
  simp [stateOf, List.foldl_append]

/-! ## 4a. zk-sdk CONSTANTS -/

/-- merlin's own `b"dom-sep"`, used both by `Transcript::new` and by every
zk-sdk domain separator.  Defined ONCE here; it was previously duplicated as a
`where` clause on `new` and again as a top-level `def`, which is two constants
that happen to be equal rather than one constant. -/
def domSep : Label := ascii "dom-sep"

/-- Solana's transcript domain, see zk-sdk/src/lib.rs -/
def transcriptDomain : Bytes := ascii "solana-zk-elgamal-proof-program-v1"

/-- zk-sdk error type. -/
inductive TranscriptError where
  | ValidationError : TranscriptError
  deriving DecidableEq, Repr

/-! ## 3b / 4b. The transcript methods

Everything from here to `end Transcript` is a projection of `Transcript` and so
MUST live in the `Transcript` namespace.

Labels are `ascii` literals -/

namespace Transcript

/-- `Transcript::new(label)`: STROBE init with MERLIN_PROTOCOL_LABEL, then
    append_message(b"dom-sep", label). -/
def new (label : Label) : Transcript := ⟨[.msg domSep label]⟩

def appendMessage (t : Transcript) (l : Label) (m : Bytes) : Transcript :=
  ⟨t.log ++ [.msg l m]⟩

/-- merlin defines this as `append_message(label, &encode_u64(x))`.  Modeled the
    same way; see `appendU64_eq_appendMessage` for the aliasing consequence. -/
def appendU64 (t : Transcript) (l : Label) (x : UInt64) : Transcript :=
  t.appendMessage l (le64 x)

/-- Squeeze `n` challenge bytes and advance.  Returns the bytes and the
    successor transcript. -/
noncomputable def challengeBytes (t : Transcript) (l : Label) (n : Nat) : Bytes × Transcript :=
  let s := metaAd (metaAd (stateOf t.log) l false) (le32 n) true
  ((prf s n).1, ⟨t.log ++ [.chal l n]⟩)

@[simp] theorem challengeBytes_length (t : Transcript) (l : Label) (n : Nat) :
    (t.challengeBytes l n).1.length = n := by
  simp [challengeBytes, SpongeOps.prf_length]

/-- The successor state agrees with the fold.  Sanity check that
    `challengeBytes` and `stepState` tell the same story. -/
theorem challengeBytes_state (t : Transcript) (l : Label) (n : Nat) :
    stateOf (t.challengeBytes l n).2.log = stepState (stateOf t.log) (.chal l n) := by
  simp [challengeBytes]

/-- append_u64 is append_message of the LE64 bytes. -/
theorem appendU64_eq_appendMessage (t : Transcript) (l : Label) (x : UInt64) :
    t.appendU64 l x = t.appendMessage l (le64 x) := rfl

/-- One `msg` op appended under a fixed label determines its payload. -/
theorem appendMessage_log_inj {t : Transcript} {l : Label} {m₁ m₂ : Bytes}
    (h : (t.appendMessage l m₁).log = (t.appendMessage l m₂).log) : m₁ = m₂ := by
  simp only [appendMessage] at h
  have h1 : [Op.msg l m₁] = [Op.msg l m₂] := List.append_cancel_left h
  rw [List.cons.injEq, Op.msg.injEq] at h1
  exact h1.1.2

/-- `Transcript::new_zk_elgamal_transcript`. -/
def newZkElgamal (label : Label) : Transcript :=
  (new transcriptDomain).appendMessage domSep label

/-- `append_scalar`. -/
noncomputable def appendScalar (t : Transcript) (l : Label) (s : Curve.Scalar) : Transcript :=
  t.appendMessage l (Curve.Scalar.toBytes s)

/-- `append_point`. -/
noncomputable def appendPoint (t : Transcript) (l : Label) (p : Curve.CompressedPoint) :
    Transcript :=
  t.appendMessage l (Curve.CompressedPoint.toBytes p)

/-- `validate_and_append_point`. -/
noncomputable def validateAndAppendPoint (t : Transcript) (l : Label)
    (p : Curve.CompressedPoint) : Except TranscriptError Transcript :=
  if Curve.CompressedPoint.isIdentity p then
    .error .ValidationError
  else
    .ok (t.appendPoint l p)

/-- `challenge_scalar`: 64 bytes, wide-reduced.

Written with a plain `let` on the pair rather than `let (buf, t') := ...`: the
destructuring form elaborates to a `match`, which `simp only [challengeScalar]`
cannot see through, and section 7 needs to see through it. -/
noncomputable def challengeScalar (t : Transcript) (l : Label) : Curve.Scalar × Transcript :=
  let r := t.challengeBytes l 64
  (Curve.Scalar.fromBytesModOrderWide r.1, r.2)

/-! ### The domain-separator table

Verbatim from the nine `*_domain_separator` methods in `impl TranscriptProtocol for Transcript {...}`
in the file zk-sdk/src/transcript.rs
-/

def rangeProofDomSep (t : Transcript) (n : UInt64) : Transcript :=
  (t.appendMessage domSep (ascii "range-proof")).appendU64 (ascii "n") n

def innerProductDomSep (t : Transcript) (n : UInt64) : Transcript :=
  (t.appendMessage domSep (ascii "inner-product")).appendU64 (ascii "n") n

def ctCtEqualityDomSep (t : Transcript) : Transcript :=
  t.appendMessage domSep (ascii "ciphertext-ciphertext-equality-proof")

def ctCommitmentEqualityDomSep (t : Transcript) : Transcript :=
  t.appendMessage domSep (ascii "ciphertext-commitment-equality-proof")

def zeroCiphertextDomSep (t : Transcript) : Transcript :=
  t.appendMessage domSep (ascii "zero-ciphertext-proof")

def groupedValidityDomSep (t : Transcript) (handles : UInt64) : Transcript :=
  (t.appendMessage domSep (ascii "validity-proof")).appendU64 (ascii "handles") handles

def batchedGroupedValidityDomSep (t : Transcript) (handles : UInt64) : Transcript :=
  (t.appendMessage domSep (ascii "batched-validity-proof")).appendU64 (ascii "handles") handles

def percentageWithCapDomSep (t : Transcript) : Transcript :=
  t.appendMessage domSep (ascii "percentage-with-cap-proof")

def pubkeyDomSep (t : Transcript) : Transcript :=
  t.appendMessage domSep (ascii "pubkey-proof")

end Transcript

/-! ## 5. Framing injectivity

Flatten a log to the STROBE operation stream it induces, then show the flattening
injective.  With the sponge modeled as a random oracle (TODO: we need to add it to
Assumption.lean, Fiat-Shamir in the ROM), injectivity is exactly the no-collision
property that A1.6 is asserting.

That `meta_ad(label, false); meta_ad(LE32(len), true)` equals a single
`meta_ad(label ++ LE32(len))` is the documented meaning of the continuation
flag, and is independently confirmed by merlin's own `TestTranscript`, which
builds `metadata = label || LE32(len)` and issues one `meta_ad`.  We rely on
that equality to make `encode` two ops per `Op` rather than three.

These are log-level, not `Transcript`-level, so they stay OUT of the
`Transcript` namespace. -/

inductive StrobeOp where
  | metaAd (b : Bytes) : StrobeOp
  | ad     (b : Bytes) : StrobeOp
  | prf    (n : Nat)   : StrobeOp
  deriving DecidableEq, Repr

def encode : Op → List StrobeOp
  | .msg l m  => [.metaAd (l ++ le32 m.length), .ad m]
  | .chal l n => [.metaAd (l ++ le32 n),       .prf n]

def stream (log : List Op) : List StrobeOp := log.flatMap encode

@[simp] theorem encode_length (o : Op) : (encode o).length = 2 := by
  cases o <;> simp [encode]

/-- PROOF.  Each `Op` emits exactly two `StrobeOp`s, so the stream parses into
pairs unambiguously; within a pair the second component discriminates `msg`
(`ad`) from `chal` (`prf`) and supplies the length; the length field is
fixed-width (4 bytes) and TRAILING, so the label is `take (size - 4)` of the
meta-AD payload.  `le32_inj` closes the length field.

This is the theorem that rules out cross-protocol and cross-message collisions
modulo the sponge.  It is the one substantive proof obligation in this file. -/
theorem stream_injective : Function.Injective stream := by
  sorry

/-- PROOF.  Corollary in the form A2/A3 will cite. -/
theorem log_inj_of_stream_eq {l₁ l₂ : List Op} (h : stream l₁ = stream l₂) : l₁ = l₂ :=
  stream_injective h

/-- The nine zk-sdk domain-separator strings are pairwise distinct.

Kernel `decide`; `native_decide` is banned by CI.  If this ever gets slow on a
toolchain bump, replace with an explicit first-differing-byte argument rather
than reaching for `native_decide`. -/
theorem domain_separators_nodup :
    ([ "range-proof"
     , "inner-product"
     , "ciphertext-ciphertext-equality-proof"
     , "ciphertext-commitment-equality-proof"
     , "zero-ciphertext-proof"
     , "validity-proof"
     , "batched-validity-proof"
     , "percentage-with-cap-proof"
     , "pubkey-proof" ].map ascii).Nodup := by
  decide

/-- 2-handle and 3-handle grouped validity share the string `validity-proof`
and are separated ONLY by the trailing `append_u64 b"handles"`.  A2.4/A2.5 are
on the never-reduced CT-critical path, so this is stated explicitly rather than
left to the reader of the table.  Raise at the Step-7 freeze. -/
theorem grouped_handles_separated {t : Transcript} {h₁ h₂ : UInt64} (h : h₁ ≠ h₂) :
    (t.groupedValidityDomSep h₁).log ≠ (t.groupedValidityDomSep h₂).log := by
  intro hc
  simp only [Transcript.groupedValidityDomSep, Transcript.appendU64] at hc
  exact h (le64_inj (Transcript.appendMessage_log_inj hc))

/-- Grouped and batched-grouped are separated by string, for any handle counts. -/
theorem grouped_vs_batched_separated (t : Transcript) (h₁ h₂ : UInt64) :
    (t.groupedValidityDomSep h₁).log ≠ (t.batchedGroupedValidityDomSep h₂).log := by
  intro hc
  simp only [Transcript.groupedValidityDomSep, Transcript.batchedGroupedValidityDomSep,
    Transcript.appendU64, Transcript.appendMessage, List.append_assoc,
    List.cons_append, List.nil_append] at hc
  have h1 :
      [Op.msg domSep (ascii "validity-proof"), Op.msg (ascii "handles") (le64 h₁)]
        = [Op.msg domSep (ascii "batched-validity-proof"),
           Op.msg (ascii "handles") (le64 h₂)] :=
    List.append_cancel_left hc
  rw [List.cons.injEq, Op.msg.injEq] at h1
  exact absurd h1.1.2 (by decide)

/-! ## 6. A1.6 and A1.7

A1.6 splits into a definitional half (stated, so nobody mistakes it for the
deliverable) and the substantive half, which is section 5 plus the per-verifier
log lemmas of section 6.3. -/

/-- A1.6, definitional half.  CARRIES NO CONTENT: it holds because
`challengeScalar` is a function in Lean.  Stated only so that the
"challenges are a function of the absorbed sequence" phrasing in the scope has
a literal referent.  The content of A1.6 is `stream_injective` plus the log
lemmas. -/
theorem challenge_determined_by_log {t₁ t₂ : Transcript} {l : Label}
    (h : t₁.log = t₂.log) : t₁.challengeScalar l = t₂.challengeScalar l := by
  simp [Transcript.challengeScalar, Transcript.challengeBytes, h]

/-- A1.6, substantive half.  Distinct absorbed sequences give distinct STROBE
streams, hence (under the ROM assumption of Assumption.lean) distinct
challenges.  The ROM step is an ASSUMPTION, not proven here; this theorem is
the part we owe. -/
theorem distinct_logs_distinct_streams {t₁ t₂ : Transcript} (h : t₁.log ≠ t₂.log) :
    stream t₁.log ≠ stream t₂.log :=
  fun hc => h (stream_injective hc)

/-! ### A1.7: the identity point is rejected before absorption -/

/-- A1.7 (a): the guard fires. -/
theorem validate_rejects_identity {t : Transcript} {l : Label} {p : Curve.CompressedPoint}
    (h : Curve.CompressedPoint.isIdentity p = true) :
    t.validateAndAppendPoint l p = .error .ValidationError := by
  simp [Transcript.validateAndAppendPoint, h]

/-- A1.7 (b): "BEFORE absorption".  The rejecting path yields no successor
transcript at all, so nothing is absorbed.  This is the half that matters and
the half whose refinement counterpart is nontrivial: see the note on
`validateAndAppendPoint`. -/
theorem validate_no_absorb_on_reject {t t' : Transcript} {l : Label}
    {p : Curve.CompressedPoint} (h : Curve.CompressedPoint.isIdentity p = true) :
    t.validateAndAppendPoint l p ≠ .ok t' := by
  simp [Transcript.validateAndAppendPoint, h]

/-- A1.7 (c): the accepting path absorbs exactly one `msg` op, and its payload
is the point's canonical encoding. -/
theorem validate_absorbs_on_accept {t : Transcript} {l : Label}
    {p : Curve.CompressedPoint} (h : Curve.CompressedPoint.isIdentity p = false) :
    t.validateAndAppendPoint l p =
      .ok ⟨t.log ++ [.msg l (Curve.CompressedPoint.toBytes p)]⟩ := by
  simp [Transcript.validateAndAppendPoint, Transcript.appendPoint,
    Transcript.appendMessage, h]

/-- A1.7 (d): THE STATEMENT THE SCOPE ACTUALLY CLAIMS.  Not "a particular
32-byte string is rejected" (true and useless) but "the identity POINT cannot
enter a transcript".  Depends on two Curve obligations, `isIdentity_spec` and
`decompress_eq_zero`; see section 10.  Without them A1.7 is a tautology about
byte strings. -/
theorem identity_point_never_absorbed {t : Transcript} {l : Label}
    {p : Curve.CompressedPoint} {P : Curve.Point}
    (hd : Curve.CompressedPoint.decompress p = some P) (hP : P = 0) :
    ∀ t', t.validateAndAppendPoint l p ≠ .ok t' := by
  intro t'
  refine validate_no_absorb_on_reject ?_
  rw [Curve.isIdentity_spec]
  exact decide_eq_true ((Curve.decompress_eq_zero p P hd).mp hP)

/-! ### A1.6 deliverables proper: per-verifier log lemmas

The shipped content of A1.6 is one lemma per verifier, pinning the exact
absorbed sequence.  Those live in the A2/A3 spec files (`Spec/Sigma/*.lean`,
`Spec/RangeProof.lean`) because the sequences come from each verifier's
`verify`, not from transcript.rs, which knows only the alphabet.

They can be written NOW, before any A2/A3 target extracts, and given that all
twelve A2/A3 targets are `no-lean` today this is the part of A1 that can
actually be finished.  Shape: -/

section LogLemmaShape

/-- Template.  Instantiate per verifier in the A2/A3 files.  Example shape for
ciphertext-commitment equality (A2.1); the label/order list is UNKNOWN until
sigma_proofs/ciphertext_commitment_equality.rs is read at the pin, so this is
`Prop`-level illustration only, not a claim. -/
example (mk : Transcript → Transcript) (expected : List Op) : Prop :=
  ∀ t : Transcript, (mk t).log = t.log ++ expected

end LogLemmaShape

/-! ## 7. A1.8: unbiased challenge reduction

A1.8 is mostly NOT a transcript theorem, and the file says so rather than
letting it look like it proves more than it does.  It splits three ways:

  (a) the transcript delivers 64 fully-written bytes  -- here, from prf_length;
  (b) 512-bit-to-ZMod ell reduction is near-uniform    -- arithmetic over
      Spec/Curve.lean, no sponge involved;
  (c) sponge output is uniform                         -- ASSUMPTION
      (Fiat-Shamir/ROM, Assumption.lean).  Not proven, here or anywhere.

Only (a) and (b) are owed. -/

/-- A1.8 (a): the transcript's entire contribution.  64 bytes, all written. -/
theorem challengeScalar_reads_64_bytes (t : Transcript) (l : Label) :
    (t.challengeBytes l 64).1.length = 64 := by
  simp

/-- A1.8 (b): wide reduction is near-uniform.

Pure counting, and stated as such: over `ℕ` with an explicit `%`, not over
`ZMod Curve.ell`.  Two reasons.  (i) `fun u => ((u : ZMod Curve.ell) = s)` does
NOT mean what it looks like - `(u : T)` on a fresh binder is a type ascription,
so it forces `u : ZMod Curve.ell` and the filter no longer applies to
`Finset.range`.  (ii) even written correctly it makes the statement's
`DecidablePred` instance depend on `ZMod.decidableEq` resolving through the
`def Curve.ell`, which is a needless hostage.  `Nat.decEq` is unconditional.

The content: writing `2 ^ 512 = q * ell + t` with `t < ell`, the residue class
of `r` has `q + 1` preimages below `2 ^ 512` when `r < t` and `q` otherwise, so
every fiber is within 1 of `q = 2 ^ 512 / ell`.  With ell ~ 2^252 the induced
statistical distance is ~2^-260.  This is why 64-byte wide reduction is the
right construction and 32-byte `from_bytes_mod_order` would not be.

Requires `Curve.ell : Nat` and `NeZero Curve.ell`; both are concrete in
Curve.lean, so `ZMod.val` and the `%` here agree. -/
theorem wide_reduction_near_uniform (s : ZMod Curve.ell) :
    |(((Finset.range (2 ^ 512)).filter (fun u : ℕ => u % Curve.ell = s.val)).card : ℤ)
      - ((2 ^ 512 / Curve.ell : ℕ) : ℤ)| ≤ 1 := by
  sorry

/-- A1.8, assembled: the challenge scalar is the wide reduction of the squeezed
bytes.  Combined with (b) and the ROM assumption this is the A1.8 the scope
lists.  The ROM step is cited from Assumption.lean, never discharged. -/
theorem challengeScalar_spec (t : Transcript) (l : Label) :
    Curve.Scalar.toZMod (t.challengeScalar l).1
      = (leToNat (t.challengeBytes l 64).1 : ZMod Curve.ell) := by
  simp only [Transcript.challengeScalar]
  exact Curve.Scalar.fromBytesModOrderWide_spec _ (by simp)

end CT.Merlin
