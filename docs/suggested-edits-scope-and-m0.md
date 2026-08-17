# Suggested edits: `zk-sdk-scope.md` and `m0.md`

Review artifact, not the scope of record. The two source files are unchanged.
Accept or reject each item; items marked **call** need a decision before wording is final.

Notation: `S*` = edit to `docs/zk-sdk-scope.md`. `M*` = edit to `docs/m0.md`.
Line numbers refer to the current files.

---

## Open calls

These are encoded as recommendations in the diffs below. Flip any of them and the
dependent wording changes.

| # | Call | Recommendation | If you flip it |
| --- | --- | --- | --- |
| C1 | Completeness (A2 pairs, A3.2) | In scope only when the Rust `new`/`create` is in the extracted model. A hand-written Lean prover is out. If `create` does not extract, completeness is a named inventory obligation, not a silent substitute. | Either extract every `create`, or drop completeness from the base engagement. |
| C2 | A4 vs A6 | A4 = ciphertext-commitment equality, grouped-ciphertext validity, percentage-with-cap. A6 = the other four modules. | If batched validity is the fee/transfer third, swap it with percentage-with-cap. |
| C3 | U256 | In A3.4 as the third POD size of `RangeProof::verify`. Native-program instructions stay out. | Write an explicit exclusion. Transfer-with-fee uses U256. |
| C4 | Grouped ElGamal | No new theorem id. Homomorphism is A1.1+A1.4. | Add A1.9 if you want a standalone well-formedness statement. |
| C5 | M0-A vs M0-F | M0-A does not require compiling Lean for every `verify`. That is an A1-entry risk. M0-F is the Solana freeze. No-`sorry` and the axiom whitelist are A1-entry, shown at M0-F. | If M0 must include compiling models of every subject, say so and treat M0 as blocked on Aeneas. |
| C6 | Never-reduced A2 | A2.1, A2.2, A2.4, A2.5, A2.6. | Drop A2.2 if "equality" meant commitment-equality only. |
| C7 | Transcript model | Two oracles in one file (merlin/STROBE and SHA3-512), not one sponge. | Keep one file; do not collapse the oracles. |

---

# Part 1 - `docs/zk-sdk-scope.md`

## S1 - Opening sentence understates A1

**Where:** Scope, lines 5-6.

**Current:**

```
The base engagement establishes verifier correctness: the verifiers are functionally
correct implementations of their documented checks.
```

**Proposed:**

```
The base engagement establishes two things: (1) correctness of the encryption and
transcript core the verifiers rest on, and (2) verifier correctness - each `verify`
accepts if and only if its documented algebraic checks hold.
```

**Why:** A1.1-A1.8 are not verifier theorems. A1.2 is a binding reduction. If the
contract says only "verifier correctness," a later audit can treat A1 as out of
scope or, worse, treat A1.2 as a soundness result you promised not to do. High-quality
engagements name every class of theorem in the first paragraph (see the seL4 / CompCert
habit: say what is proved, in the same sentence as what is assumed).

Also add, after the existing soundness/confidentiality sentence:

```
Knowledge glosses ("hides the same value", "knows the secret key") describe the
protocol, not the Lean statement. They belong in A4/A6, not in A2/A3.
```

**Why:** The A2 table currently states knowledge claims in parentheses. Those are
exactly the extractors parked in A4/A6. Without this sentence, a reader (or a
skeleton stub) will write `knows_sk P sk` as the A2.8 predicate, and the
"verifier correctness only" claim is false.

---

## S2 - Method: three layers, or the tests are not about the proofs

**Where:** Method, line 9 (the executable-instantiation sentence).

**Current:**

```
An executable instantiation of the specification is differentially tested against
the running Rust and against independently verified Fiat-Crypto and HACL* vectors,
including negative cases such as identity-point rejection.
```

**Proposed:** keep that sentence, then add:

```
Each specification has three layers, and the proven artifact is not the tested
one until they are connected:

1. Abstract spec - Mathlib groups, modules, predicates (`Prop`). Theorems are
   stated here.
2. Executable instantiation - computable types (bytes, field representatives)
   on which tests run.
3. Refinement - a proven or axiomatized correspondence between (1) and (2).

Curve field/scalar ops are checked against Fiat-Crypto and HACL*; Ristretto group
ops against RFC 9496. Dalek-vs-model tests are consistency checks against the
implementation being axiomatized, not independent evidence. The Charon/Aeneas
translation is trusted at the pinned commits. "Differentially tested" applies to
layer (2) and to the bindings from extracted externals onto the two interfaces,
not to executing extracted `verify` over axiomatized `Point`/`Scalar`.
```

**Why:** `Spec/Curve.lean` is `axiom Scalar : Type` / `axiom Point : Type`. That
cannot run. Fiat-Crypto and HACL* verify field / Edwards arithmetic, not the
Ristretto quotient; RFC 9496 is the independent group-level oracle. Testing the
model against dalek is testing the axiom surface against the code it stands in
for - useful as a bug hunt, not as independent evidence. CompCert, Fiat-Crypto,
and HACL* all keep abstract spec, executable model, and refinement as distinct
objects. If you skip the refinement, a passing harness does not speak to the
theorems, and a kernel-checked theorem does not speak to the bytes the validator
runs. That is the single most common silent gap in translation-based FV.

Also extend the CI sentence (line 9) to name the other kernel holes:

```
CI: no `sorry`, a reviewed axiom whitelist, a `native_decide` ban, and bans on
`admit`, `implemented_by`, `extern`, `uncheckedCast`, `Lean.ofReduceBool`.
```

**Why:** `sorry` and a whitelist are necessary but not sufficient. `native_decide`
and `Lean.ofReduceBool` close goals by running compiled code. `implemented_by` /
`extern` attach opaque native implementations. Those are how a "kernel-checked"
development grows a second TCB. Name them in the contract.

---

## S3 - Code under verification is the crate, not the repo

**Where:** Milestones, line 15.

**Current:**

```
`solana-program/zk-elgamal-proof` (the `zk-sdk` encryption, sigma proofs, range
proof, and transcript).
```

**Proposed:**

```
The `zk-sdk` crate of `solana-program/zk-elgamal-proof`: `encryption` (except
`auth_encryption.rs` and `discrete_log.rs`), `sigma_proofs`, `range_proof`, and
`transcript`. The native program, POD instruction wrappers, and `rustc`/LLVM that
produce the validator builtin are not under verification; the compiler is in the
trusted base.
```

**Why:** The repo also contains the program, `pod`, and `interface`. A3.4 as
currently written ("u64 and u128 batched entry points") is easy to read as the
native instructions `VerifyBatchedRangeProofU64|U128|U256`. Source-level
verification of `RangeProof::verify` does not traverse `rustc`. If the compiler
is trusted, say so (the README already does; the scope of record does not).
Otherwise a reviewer will ask why the builtin binary is not in the theorem.

---

## S4 - Counting and completeness, stated once

**Where:** new paragraph after "Proof artifact" (line 17), before M0.

**Proposed insert:**

```
**Counting.** Seven sigma *modules*; eight A2 *statement ids* (2-handle and 3-handle
grouped validity are split). Each A2 id is a pair: `verify_ok_iff_equations` and,
when the Rust `new`/`create` is in the extracted model, `completeness`.
Completeness about a hand-written Lean prover is out of scope. If `create` does
not extract, completeness is a named obligation in the gap inventory, not a
silent substitute.
```

**Why:** The document currently says "seven sigma verifiers," "eight theorem
pairs," and "A2's seven verifiers" (schedule). That is not a counting bug you
can paper over: A2.4/A2.5 are two `verify`s in one module, A2.6 is two more.
Completeness quantifies over the prover. `zksdk.toml` maps A2/A3 to `::verify`.
A theorem `verify (create w) = Ok` about a Lean-written `create` is a theorem
about a different program. The parked CT scope already puts client-side
generation out of scope. Pick one rule and apply it to every pair, including
A3.2. (Call C1.)

---

## S5 - M0 acceptance is not "compiling models of every verify"

**Where:** M0, lines 21-23.

**Current acceptance:**

```
a clean pipeline run from pinned commits, all statement stubs compiling, both
differential-test harnesses passing, guardrails demonstrated on seeded violations.
```

**Proposed** (keep the deliverable list, replace acceptance):

```
**Acceptance:** toolchain run from pinned commits and a complete gap inventory
(not: every target emits compiling Lean); all statement stubs compiling; both
executable-layer harnesses passing; seeded-violation demos of the guardrails
M0 owns (`native_decide` now; no-`sorry` and the axiom whitelist before A1,
once the skeleton is stable). Compiling models of every A1-A3 subject are an
A1-entry risk, recorded in the inventory, not an M0 gate.
```

Also add to the M0 body, next to the pipeline sentence:

```
Every function reachable from a `verify` in scope is translated, listed on one
of the two interfaces, or a named hand-model. A skipped body on that path means
the extracted `verify` is not the Rust `verify`.
```

**Why:** Eleven of twelve `zksdk.toml` targets are `no-lean` today. "Clean
pipeline" is undefined: Charon success, Aeneas emission, or `lake build` of the
subject? If it means the last, M0 is blocked on upstream Aeneas and the
milestone is mis-named "foundations." If it means the first two plus a named
inventory, M0 is doable and honest. The verify-path rule is the extraction
analogue of "no silent `sorry`": Aeneas skipping `verification_scalars` (on
`RangeProof::verify`) means A3.1 would be a theorem about a different function.
High-quality translation work (Aeneas papers, rust-core-models) treats a hole
on the subject path as a first-class TCB entry, not a toolchain footnote.
(Call C5.)

Also replace "modeled as a deterministic sponge" in the M0 body with "merlin/STROBE
and the SHA3-512 KDF as two oracles in one file, not one sponge." Reason in S12.

---

## S6 - A1 table: say the actual obligations

**Where:** A1 table, lines 31-38. Add a one-line note under the A1 heading.

**Proposed heading note:**

```
The scheme is twisted ElGamal (Pedersen commitment plus decryption handle).
Grouped ElGamal (`grouped_elgamal.rs`) is that product over several handles;
its homomorphism is A1.1+A1.4, no extra theorem.
```

**Proposed rows:**

| # | Proposed statement |
| --- | --- |
| A1.1 | `Pedersen::with x r` equals `x·G + r·H`, and `commit` is an additive homomorphism |
| A1.2 | Binding: a collision of openings for distinct messages yields a discrete log between `G` and `H` (uses the named DL assumption; not a verifier theorem) |
| A1.3 | Twisted-ElGamal keypair well-formedness (zero scalar rejected) |
| A1.4 | Twisted-ElGamal round-trip at the group-element level (no discrete-log amount recovery) and the ciphertext homomorphism used downstream |
| A1.5 | Key derivation is a deterministic function of the seed and the version domain separator (relative to the SHA3-512 oracle) |
| A1.6 | The sdk absorbs the documented labels and objects in the documented order; challenges are then a function of that sequence (relative to the merlin oracle) |
| A1.7 | (unchanged) |
| A1.8 | Challenge reduction of 64 uniform bytes modulo the Ristretto order is statistically close to uniform (wide reduction; the reduction itself lives in dalek) |

**Why, per row:**

- **A1.1.** The current line is the spec equation. The code theorem is about
  `Pedersen::with`. Those are different. `commit_add` follows from module laws
  of `Spec/Curve.lean` with no reference to `pedersen.rs`. Calling that A1.1
  discharged is proving the spec against itself - the failure mode the Method
  section exists to prevent.
- **A1.2.** Binding is a reduction, not verifier correctness. It needs a named
  DL assumption and that the group is cyclic of prime order. `Field Scalar` +
  `AddCommGroup Point` does not give you that, and the current assumption list
  dropped DL (the parked CT scope still has it). Without the axiom, the
  statement cannot be stated, let alone proved.
- **A1.3, A1.4, A5.** The crate is twisted ElGamal. A5 already says so. Using
  two names for one scheme is how the wrong IND-CPA game gets written later.
- **A1.4.** The TCB paragraph already restricts this to group elements because
  `discrete_log.rs` is out of scope. The table does not. The table is what
  people stub.
- **A1.5 / A1.6.** If Transcript is two oracles (S12), these theorems must
  name which one. A1.6 as "challenges are a function of the absorbed sequence"
  is true of any deterministic sponge and is not the load-bearing claim. The
  Method section already says the content is absorb-order; the table should
  match.
- **A1.8.** "Unbiased" is false. Wide reduction of 64 bytes modulo the
  Ristretto order is statistically close to uniform. The reduction is
  `Scalar::from_bytes_mod_order_wide` in dalek, so part of the theorem lives
  on the Curve interface. State both, or the stub will be written as a
  Transcript-only lemma that cannot be proved.

Grouped ElGamal: A2.4-A2.6 talk about grouped ciphertexts; the construction is
`encryption/grouped_elgamal.rs` and is absent from A1. Either a one-line
"product, no extra theorem" (C4) or A1.9. Silence is the third, worse, option.

---

## S7 - A2: equations, not knowledge; fix A2.7

**Where:** A2 lead-in and table, lines 44-57.

**Proposed lead-in:**

```
Seven modules, eight statement ids. For each id: `verify` returns `Ok` if and
only if the documented algebraic equations hold on the decoded statement and
proof, over the transcript-derived challenges, with the documented identity
guards. Completeness is the second theorem of the pair, subject to S4.
Predicates cite the anza zk-docs / crate module docs, not the Rust body.
```

**Proposed rows** (keep the names; replace the parentheticals):

| # | Proposed statement |
| --- | --- |
| A2.1 | `verify` iff the documented equations (intended meaning: same opening; not the theorem) |
| A2.2 | `verify` iff the documented equations (two ciphertexts, possibly under different keys) |
| A2.3 | `verify` iff the documented equations |
| A2.4 | `verify` iff the documented equations |
| A2.5 | `verify` iff the documented equations |
| A2.6 | `verify` iff the documented equations, for both the 2-handle and 3-handle entry points (two `verify`s, one id) |
| A2.7 | `verify` iff the documented OR-composition: the percentage commitment opens to `max_value`, or the delta and claimed commitments open to the same scalar. Not the fee formula `min(amount * rate / 10000, cap)`. Provenance: anza `percentage_with_cap` spec |
| A2.8 | `verify` iff the documented equations (intended meaning: knowledge of the secret key; not the theorem) |

**Proposed acceptance:** "all eight correctness theorems closed (and completeness
where `create` is in the model)" - not "all eight theorem pairs" as if
completeness were unconditional.

**Why:** The lead-in is already the right theorem (`accepts exactly when the
equations hold`). The parentheticals undo it. A2.8's "the prover knows the
secret key" is special soundness. Writing that as the stub means either you
prove A4 inside A2, or you `sorry` a knowledge statement and ship it as
verifier correctness.

A2.7 is factually wrong relative to `percentage_with_cap.rs` at pin `baecd1c`.
The proof is an OR-composition. The crate's own security warning says the fee
equation is caller-side and holds only in the scalar field without a range
proof. The anza PDF is cited in that file. Stubbing the fee formula would
"prove" a property the verifier does not check - the circular-spec failure
mode, with a stronger predicate than the code.

Provenance: `sigma_proofs/mod.rs` and the percentage module already point at
the anza zk-docs. "Reviewed with Solana where no external spec exists" is for
the residual, not the default. If the predicate is copied from the Rust
`verify` body, you are proving the code against itself regardless of the
Method slogan.

---

## S8 - A3: match `RangeProof::verify`, include U256

**Where:** A3 table and acceptance, lines 65-70.

**Proposed rows:**

| # | Proposed statement |
| --- | --- |
| A3.1 | `verify` returns `Ok` iff the aggregated verification equation (the dalek-style mega-check, including the inner-product scalars) holds over the transcript-derived challenges, after the documented identity and length guards |
| A3.2 | Completeness: `verify` accepts `RangeProof::new` on in-range values, subject to S4 |
| A3.3 | `verify` rejects a length mismatch between commitments and bit-lengths, an identity commitment, and a bit-length sum that is not a power of two. Individual bit-lengths are in `(0, 64]` at proof generation. Size-vs-U64/U128/U256 matching is the POD wrapper, not this function |
| A3.4 | The U64, U128, and U256 POD entry points invoke the same `verify` at aggregate sizes 64, 128, and 256. U256 is in scope (transfer-with-fee); excluding it needs an explicit write-down |

Add under the A3 heading: the subject is `RangeProof::verify` in
`range_proof::range`. Native-program instructions are out of scope (S3).

**Proposed acceptance:** tests on U64, U128, and U256, including the A3.3
rejecting cases.

**Why:**

- **A3.1.** "The" Bulletproofs equation is not unique. The crate implements the
  dalek mega-check (one MSM). The spec must name that equation, written from
  the paper / dalek notes, not recovered by reading `verify`. "Including the
  inner-product argument check" is right only if the IPA is unfolded to the
  same MSM, which is what the code does.
- **A3.2.** Same completeness rule as A2. `RangeProof::new` is a large function
  (OsRng, bit decomposition). If it does not extract, you do not get A3.2 for
  free by writing an honest prover in Lean.
- **A3.3.** `RangeProof::verify` at `baecd1c` checks `comms.len() !=
  bit_lengths.len()`, identity commitments, and `!nm.is_power_of_two()`. It
  does not check "sum matches the U64/U128/U256 aggregate size." That check is
  in the POD `TryFrom` / instruction layer. A theorem about a check the
  function does not perform is a vacuous or unprovable stub.
- **A3.4.** The program enum has `VerifyBatchedRangeProofU256`. Transfer-with-fee
  uses it. Omitting it without an exclusion is an incomplete claim about the
  crate you said you were verifying. The three POD wrappers are the same
  `verify` at three sizes; that is a consistency theorem, not three copies of
  A3.1. (Call C3.)

---

## S9 - Name the A4 / A6 protocols

**Where:** Not included, lines 76-80.

**Current:** "the three CT-critical sigma protocols" / "the remaining four."

**Proposed:**

```
A4: ciphertext-commitment equality, grouped-ciphertext validity,
percentage-with-cap.

A6: ciphertext-ciphertext equality, zero-ciphertext, batched
grouped-ciphertext validity, pubkey validity.
```

**Why:** "Three" + "four" = seven modules, which matches S4, but unnamed sets
are not a scope. Two reviewers will pick two different thirds. Percentage-with-cap
is the fee-path protocol; batched validity is an efficiency variant of grouped
validity. Recommendation is C2. The names must appear in the scope of record,
not only in this review.

---

## S10 - Split unused assumptions from the TCB

**Where:** Assumptions, lines 82-95.

**Current:** one "cryptographic assumptions" paragraph plus a "foundational
trusted base," then "every delivered theorem's printed assumptions must draw
only from this list."

**Proposed structure:**

```
Two lists. Only list B may appear in `#print axioms` of an A1-A3 theorem.
List A is recorded so it is not later mistaken for a theorem; A1-A3 do not
import it.

A. Unused by A1-A3: soundness of all sigma protocols and of the Bulletproofs
   range proof; HVZK; twisted-ElGamal amount-hiding under DDH; Fiat-Shamir
   soundness in the ROM.

B. Foundational TCB: Curve; Transcript; Charon+Aeneas plus external bindings;
   hand-models at a stated grade; Lean kernel + `propext` / `Quot.sound` /
   `Classical.choice`; Mathlib and the Aeneas prelude (no extra axioms);
   `rustc`/LLVM.
```

Then tighten the B bullets as S11-S13. Close with: printed assumptions are a
*subset* of B; the whitelist *is* B.

**Why:** A1-A3 verifier-correctness proofs do not use sigma soundness, HVZK,
DDH, or FS-in-ROM. If those are `axiom`s imported into the graph, they appear
in `#print axioms` and you have claimed unused cryptographic assumptions as
dependencies. If they are `axiom`s that nothing imports, they are dead and the
whitelist story is confused. The parked CT scope already had Tier 1 vs Tier 2.
That is the correct split. "Draw only from this list" is a subset constraint
and is right; mixing A into the same list makes people expect equality with
`#print axioms`, which will fail in both directions.

FS-in-ROM is a use of the Transcript *model* for soundness proofs you are not
doing. The sponge/STROBE model belongs in B (Transcript). FS soundness belongs
in A.

---

## S11 - Curve TCB: MSM, H, DL, what the harness may claim

**Where:** first foundational bullet, line 88.

**Proposed replacements / additions inside that bullet:**

- MSM is axiomatized as equal to the mathematical sum (sigma and range proofs
  call `vartime_multiscalar_mul`; a second, disconnected MSM axiom is a hole).
- `G` is the Ristretto basepoint. `H` is an independent generator. The crate's
  `H = hash_from_bytes::<Sha3_512>(G.compress())` is out of the model.
- Named assumption used by A1.2: no efficient discrete log between `G` and `H`;
  the group is cyclic of prime order.
- Constant-time and `unsafe` are out of scope (functional correctness only).
- Harness split as in S2 (Fiat-Crypto/HACL* for field/scalar; RFC 9496 for group).

**Why:** An MSM that is not the fold of scalar muls makes every sigma/range
equation a statement about a different operation than the math spec. Treating
`H` as `hash_to_point(G)` pulls SHA3 and a hash-to-curve construction into
A1.1; treating it as an opaque generator is the right cut for binding, but
only if you say the construction is out. DL must be an assumption A1.2 can
cite, not a comment on `axiom H`. Constant-time is the usual silent
overclaim on a dalek axiom surface.

---

## S12 - Transcript is two oracles

**Where:** same bullet, "modeled as a deterministic sponge"; also M0 body; also
`m0.md` Step 3 (M6).

**Proposed:**

```
`Spec/Transcript.lean`: two oracles, merlin/STROBE and SHA3-512 for key
derivation. A1.5 is relative to the latter; A1.6-A1.8 to the former
(A1.8 also uses the dalek wide reduction on the Curve interface).
```

**Why:** merlin is STROBE (Keccak-f[1600]). SHA3-512 is a different function,
used for the KDF and for the crate's `H`. Collapsing them into one sponge
lets a theorem about A1.5 use absorb-order facts from A1.6, or the reverse,
without a domain-separation argument. That is an unsound modeling step. One
*file* is fine; one *oracle* is not. (Call C7.)

---

## S13 - Hand-models are two trust grades; refinement is undefined

**Where:** hand-modeled bullet, line 90.

**Current:** "a proven refinement where a translation exists, a differentially
tested modeling claim where it does not."

**Proposed:** keep both grades, as separate inventory columns, and define
refinement:

```
Grade (i): Lean definition plus a stated refinement to the source. Default
relation: extensional equality of the extracted I/O, unless a row names
another. Grade (ii): differentially tested modeling claim, no translation.
(i) and (ii) are not interchangeable.
```

Also name forced-opaque crates (`subtle`, `zeroize`, `core`, `alloc`) and serde
excludes as this bullet or out of scope, not silent.

**Why:** A proven refinement and a test-backed axiom are different TCB
entries. seL4-style reviews reject conflating them. "Refinement" without a
relation is a slogan: observational equivalence, forward simulation, and
extensional equality of Lean functions are different proof obligations and
different things you may conclude. Default to I/O extensional equality
because that is what Aeneas's functional model gives you. Opaque/exclude
decisions are TCB; leaving them only in `zksdk.toml` means the scope of
record is incomplete.

---

## S14 - Schedule: eight ids, never-reduced list named

**Where:** Schedule, line 99.

**Current:** "A2's seven verifiers" / "the equality and validity verifiers in A2."

**Proposed:**

```
A2's eight statement ids are independent proof tasks (they share Curve,
Transcript, and A1). Never reduced: A1.6-A1.8 and A2.1, A2.2, A2.4, A2.5,
A2.6. A3 is its own milestone and is not shed inside A2.
```

**Why:** "Seven" vs "eight" again. "Equality and validity" does not say
whether A2.2 or A2.6 is included. A3 is more CT-critical than pubkey
validity; the current text only protects A2. Name the ids. (Call C6.)

---

# Part 2 - `docs/m0.md`

`m0.md` is the plan and the status log. It must not contradict the scope, and
it must not call a weaker artifact "done" for a stronger step. Status tables
can stay; the step definitions, gates, risks, and progress lines need to move.

## M1 - Two gates, not "infrastructure only"

**Where:** preamble, lines 3-4.

**Current:** "Infrastructure only, no proof work."

**Proposed:**

```
Infrastructure and statement-stubbing; not discharging A1-A3.

Two gates: **M0-A** is mechanical acceptance. **M0-F** is Step 7 (Solana
freeze). A1 does not start until both pass.
```

**Why:** Step 5 *is* proof-shaped work (writing the statements). Calling M0
"no proof work" then counting `commit_add` as A1.1 progress (line 149) is how
spec lemmas get mistaken for code theorems. Splitting M0-A / M0-F matches
what the file already tries to do at lines 104-106, and matches S5. "Not
required by the scope / kept as the freeze gate" (line 91) becomes a named
gate instead of a hedge.

---

## M2 - Step 1: named holes, not compiling subjects

**Where:** Step 1, lines 13-19.

**Current:** pin the repo; emit Lean that compiles once the boundary is filled;
acceptance = "a clean pipeline run."

**Proposed:**

```
- Pin published `solana-zk-sdk 7.0.1` (`baecd1c`). A semantics-preserving
  source patch (the range-proof `.cloned()` workaround) is a different pin
  and a freeze-agenda item.
- Run Charon/Aeneas over every `zksdk.toml` / `zksdk-pedersen.toml` target.
  Success is: the run finishes, LLBC is emitted where Charon can, and every
  hole is named (`FunsExternal`/`TypesExternal`, skipped bodies, `sorry`,
  aborts). Compiling Lean for a target is required only after Steps 2-3 fill
  that target's boundary, and is not the Step 1 gate.
- Acceptance contribution: a recorded pipeline run from the pinned commit,
  with per-target verdicts.
```

**Why:** Step 1 as written is already false for 11/12 targets, yet Progress
calls it done on `errors.rs`. That is two different claims sharing one name.
Verifying a patched tree is a different theorem than verifying crates.io
7.0.1; CompCert-style work pins the exact sources the theorems mention.
Recording verdicts is the artifact; "clean" is not a predicate.

---

## M3 - Step 2: five resolutions, verify-path holes are fatal

**Where:** Step 2, lines 23-26.

**Current:** binary axiomatize (tests) vs hand-model (refinement).

**Proposed:** enumerate every gap, and every skipped body on a `verify` path.
Classify each as exactly one of:

1. axiomatize into Curve or Transcript (only two interfaces), harness-backed;
2. hand-model, grade (i) - definition + stated refinement (default: I/O extensional equality);
3. hand-model, grade (ii) - differentially tested modeling claim, no translation;
4. upstream refactor of the Rust, semantics-preserving, agreed with Solana;
5. wait on Charon/Aeneas, with a named issue and a fallback.

Incomplete for any target that still aborts; those rows stay in (4) or (5).

**Why:** The inventory later in this same file already uses (4) (the
`.cloned()` workaround) and (5) (uncaught OCaml exceptions). The step text
does not admit them. Freezing a binary classification before Aeneas emits
Lean freezes an incomplete TCB. A skipped `verification_scalars` on the
verify path is not "a language gap"; it is "A3.1 is about the wrong
function" until (2), (4), or (5) lands. Two hand-model grades: see S13.

---

## M4 - Step 3 Curve harness; H is opaque

**Where:** Step 3 Curve paragraph, lines 33-38.

**Proposed additions** (keep the dalek-not-from-source justification):

- Interface also includes MSM (= math sum), identity, compress/decompress as needed.
- `H` is an opaque independent generator; the SHA3-512 hash-to-point construction
  is out of the model.
- Harness: field/scalar vs Fiat-Crypto and HACL*; group vs RFC 9496.
  Dalek-vs-model is consistency only.
- The file is not done until there is an executable instantiation (S2). The
  current `axiom Point : Type` first cut cannot host the harness.

**Why:** see S2 and S11. Step 3 as written promises a harness that the
current `Curve.lean` architecture cannot satisfy. That is a planning error,
not a progress lag.

---

## M5 - Step 3 Transcript: two oracles

**Where:** lines 39-42.

**Current:** "the merlin sponge and the sha3 key derivation, modeled as one
deterministic sponge. A1.5-A1.8 are proven relative to this model."

**Proposed:** two oracles in one file. A1.5 relative to SHA3-512; A1.6-A1.8
relative to merlin; A1.8 also uses dalek wide reduction on Curve.

**Why:** see S12. The current sentence assigns A1.5-A1.8 to one model. A1.5
is the KDF. A1.7 is an sdk wrapper (`validate_and_append_point`), not a
sponge property. One model that erases those cuts will produce theorems that
type-check and mean the wrong thing.

---

## M6 - Step 4 is two lists, not "the complete assumption set"

**Where:** Step 4, lines 46-52.

**Current:** enumerate the crypto assumptions; "it is the enumerated trusted
base and nothing more."

**Proposed:** match S10. List A (unused by A1-A3) and list B (TCB / whitelist).
Do not import A from A1-A3. Include the DL assumption on B, for A1.2.

**Why:** The current paragraph contradicts itself: it lists only crypto
assumptions, then calls that the entire TCB. The scope's foundational bullets
(translation, hand-models, kernel) would then live nowhere. "Nothing more"
was written for the single-track refocus; it does not make the TCB smaller,
it just stops writing it down.

---

## M7 - Step 5: one theorem per claim; spec algebra is not A1.1

**Where:** Step 5, lines 56-59.

**Current:** "every theorem A1.1 -> A3.4 (20 statements)"; review with Solana
where no external spec exists.

**Proposed:**

```
- One named theorem per independently checkable claim, not one `sorry` per
  table row. A2 ids are a pair (`verify_ok_iff_equations`, plus `completeness`
  only if `create` is in the model). A2.6 is two `verify`s.
- Predicates from protocol math + published design (anza zk-docs, crate
  module docs), not from the Rust body. Review with Solana only where no
  such spec exists.
- Spec-level algebra (e.g. `commit_add` from the module laws) is not a code
  theorem and is not A1.1 discharged. A1.1's code obligation is
  `Pedersen::with x r = commit x r`.
```

**Why:** Twenty rows hide A2 pairs, A1.1/A1.4 conjunctions, and A2.6's two
entry points. A skeleton that stubs one `sorry` per row will under-count the
work and over-claim closure. The anza docs exist; defaulting to "review with
Solana" invites predicates reverse-engineered from Rust and then blessed.
The A1.1 sentence is here because Progress (line 149) already made that
mistake; the step definition has to forbid it. In FV terms: a lemma about
`def commit` is a sanity check on the spec, useful, and not a refinement
of `pedersen.rs`.

---

## M8 - Step 6: say which guardrails M0-A owns

**Where:** lines 63-69 (not the Nix paragraph).

**Current:** `lake build` + `native_decide` ban; no-`sorry` and whitelist
deferred; "reconcile at the Step-7 freeze."

**Proposed:**

```
M0-A owns: `lake build`; `native_decide` ban demonstrated on a seeded
violation (a fixture CI expects to reject).

A1-entry (shown at M0-F): no-`sorry`; reviewed axiom whitelist (= list B);
seeded-violation fixtures for both. Commit generated Lean and
re-extract + `git diff --exit-code` (currently gitignored).
```

**Why:** The scope Method already requires no-`sorry` and a whitelist. Deferring
them without renaming the gate makes M0 acceptance in the scope false. A grep
that never runs on a fixture does not "demonstrate" a guardrail; it only
shows the current tree is clean. Generated Lean is the object the theorems
are about. Gitignoring it means a PR can change the proven program without a
reviewable diff. rust-core-models / CompCert commit the artifact or its hash.
The Nix paragraph can stay; it is ops, not a trust claim.

---

## M9 - Acceptance and ordering

**Where:** lines 95-110.

**Proposed M0-A bullets:** recorded pipeline + named-hole inventory (not every
target compiles); stubs compiling (one theorem per claim); both
executable-layer harnesses passing; seeded-violation demo of `native_decide`.

**Proposed M0-F:** gap classification, list A/B, theorem skeleton, and the
`.cloned()` pin decision, agreed with Solana. Opens A1.

**Proposed ordering note:** Step 5 does not need the pipeline (spec-first)
and should not wait on it.

**Why:** Matches S5. Spec-first is the Method's own rule ("predicates not from
the Rust"). Making Step 5 the "long pole" that waits on extraction inverts
that rule and produces predicates scraped from whatever Aeneas emitted.

---

## M10 - Risks: stop contradicting the table

**Where:** Risks 1-3, lines 116-131.

**Proposed:**

1. On the *unmodified* pin, nothing outside the Pedersen *types* yields
   compiling Lean. Eleven targets `no-lean`; Transcript is a 14-`sorry` stub.
   The clean `zksdk-pedersen` slice extracts `PedersenCommitment` and
   `PedersenOpening` only, not `Pedersen::with`. Class 4/5 in Step 2, not a
   failed M0-A.
2. Range proof emits Lean only on a *patched* tree: `include` is in
   `zksdk.toml`; `.cloned()` -> `.map(|x| *x)` is not on `baecd1c`. That is a
   different claim from crates.io 7.0.1. `verification_scalars` skipped on
   the verify path means extracted `verify` is not Rust `verify` until
   resolved. A3 is carried.
3. Long pole: Step 5 stubs plus M0-F. Spec-level A1.1 algebra exists; the
   code theorem and A1.2-A3.4 stubs do not. Do not say "Steps 1-3 are
   largely done."

**Why:** Risk 1 says nothing outside Pedersen yields Lean. Risk 2 says the
range proof emits Lean. The table says `ZksdkRangeProof` is `no-lean`. All
three can be true only if Risk 2 is conditional on a patch. A status document
that contradicts itself cannot be a freeze artifact. The types-only slice is
the other silent overclaim: type equality (`Bridge.lean` `rfl`) is not
`Pedersen::with`.

---

## M11 - Progress: do not mark weaker artifacts as the step

**Where:** Progress, lines 137-154.

**Proposed replacements:**

| Step | Current | Proposed |
| --- | --- | --- |
| 1 | "pipeline: done" (`errors.rs`) | Toolchain done. Compiling models of A1-A3 subjects not done. `errors.rs` and the Pedersen types slice are the e2e evidence. |
| 2 | classify axiomatize vs hand-model | Classify under the five resolutions; zk-sdk-only recount still open. |
| 3 | Curve first cut, bridged | Abstract first cut, types bridged. No MSM, no identity, no executable instantiation, no harness. Transcript not started. |
| 5 | "Pedersen (A1.1) stated" + `commit_add` proven | Spec algebra for A1.1 only. Not `Pedersen::with = commit`. Remaining: that obligation and A1.2-A3.4 stubs. |
| 6 | "done for the current theorem surface" | `lake build` + `native_decide` grep. No seeded-violation fixture. No-`sorry` / whitelist are A1-entry. |

**Why:** A progress line is a claim about a defined step. If Step 1 is
"pipeline over the four source trees emitting models that compile once the
boundary is filled," then `errors.rs` does not close it. If A1.1 is
`Pedersen::with = commit`, then `commit_add` does not close it. This is the
same discipline as `#print axioms`: the label on the artifact must match the
statement. Inflated "done" flags are how a freeze meeting reviews the wrong
object.

---

## M12 - Small factual fixes in the status tail

These do not change the plan; they stop the log from lying.

**M12a.** `zksdk-pedersen` table, line 201, column Proves: `A1.1` ->
`A1.1 types only, not Pedersen::with`.

**M12b.** Gap-class intro, line 230: "axiomatize-vs-hand-model" -> "the five
Step-2 resolutions."

**M12c.** Range-proof `--include` justification, line 259, "the trusted
surface does not grow" -> "the *axiom* surface does not grow; the translation
TCB grows by those modules."

**Why:** (a) see M10. (b) the inventory text already mentions refactor; the
intro should. (c) `--include` of `Option`/`Result`/`Range`/`CompressedRistretto`
means you trust Aeneas to translate them, which you already do for all
translated code. That is a larger translation TCB and a smaller axiom
surface. "Trusted surface does not grow" is the wrong trust sentence and
would fail a TCB review.

---

## What I would not change

- Pin-equivalence paragraph (lines 223-228). That is the right kind of claim
  (byte-identity to crates.io) and should stay.
- Extraction recipe (start-from items, `H` via `FunsExternal`, serde exclude,
  Charon pattern gotchas). Those are operationally precise.
- Per-target tables, once M12a is applied and the pending re-run is done.
  Do not invent new llbc sizes.
- The Nix CI paragraph, except the "commit generated Lean" sentence, which
  M8 promotes from "worth adopting" to A1-entry.

---

## Suggested application order

1. Close C1-C7 (this file, top).
2. Apply S1, S4, S7, S8, S10 - these are the ones that change what a stub
   is allowed to say.
3. Apply S2, S5, S11, S12, S13 - these change the TCB and the harness.
4. Apply the `m0.md` items so the plan matches the new contract (M1-M11,
   then M12).
5. Re-run `scripts/extract.py` on `zksdk` and `zksdk-pedersen` only, and
   replace the pending counts. That is status, not scope.
