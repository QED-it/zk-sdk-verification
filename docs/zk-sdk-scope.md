# Formal Verification of the Solana zk-sdk

## Scope

The base engagement establishes two things: (1) correctness of the encryption and transcript core the verifiers rest on, and (2) verifier correctness - each `verify` accepts if and only if its documented algebraic checks hold. Cryptographic soundness (that an accepting proof implies knowledge of the witness), confidentiality (amount-hiding and zero-knowledge), and Bulletproofs soundness are carried as named assumptions. Soundness extractors and confidentiality are available as separately scoped work, listed under not included below. The complete assumption set is enumerated and enforced mechanically.

## Method

### Translate Source Code from Rust into Lean

Rust is translated to pure Lean models with Charon and Aeneas, pinned to exact versions and exact upstream commits. Any incomplete aspects of the translation are added manually and documented clearly in a `patches/` directory to be scrutinized. The pure Lean models are differentially tested against the running Rust and against RFC 9496's ristretto255 test vectors, including negative cases such as identity-point rejection.

### Specification and Verification

The Lean tree separates layers by directory: `Interface/` holds every `axiom` in the development, `Spec/` the theorem statements, `Model/` the Charon/Aeneas output, `Bridge/` the lemmas tying the two together. Theorem statements are human-only and derived from the protocol math and documented design, never from the Rust, with each predicate annotated with its source. This is what guarantees the code is proven against the intended protocol rather than against itself. Proof construction is LLM-assisted where useful, with the Lean kernel checking every proof and CI guardrails (no `sorry`, an axiom whitelist) keeping the trusted surface exactly as enumerated.

---

# Milestones

**Code under verification.** The `zk-sdk` crate of `solana-program/zk-elgamal-proof`: `encryption` (`pedersen.rs`, `elgamal.rs`, `grouped_elgamal.rs`, `derivation.rs`; not `auth_encryption.rs` or `discrete_log.rs`), `sigma_proofs`, `range_proof`, and `transcript`. The native program, POD instruction wrappers, and `rustc`/LLVM that produce the validator builtin are not under verification; the compiler is in the trusted base.

**Proof artifact.** Lean 4 plus Mathlib. Rust is translated to Lean functional models with Charon/Aeneas. Theorem statements are human-written and reviewed, and proofs may come from any mix of humans, classical automation, and LLM agents, with the kernel as the judge.

### M0 - Foundations

The setup sufficient for the milestones. Charon/Aeneas pipeline over `zk-sdk/src/{encryption, sigma_proofs, range_proof, transcript}` with a translation-gap inventory. The two axiomatized interfaces with their differential-test harnesses: `Interface/Curve.lean` (Ristretto group, scalar field, multiscalar multiplication) and `Interface/{Transcript,Kdf}.lean` (the transcript sponge, modeled as a deterministic sponge, and the HKDF-SHA512 key derivation). `Assumption.lean`, the enumerated assumption set. `patches/`, manual edits to the source Rust (pre-extraction, preferred) and the extracted Lean (post-extraction). `TCB.lean`, the trusted computing base. CI guardrails in place.

**Acceptance:** a clean pipeline run from pinned commits, both differential-test harnesses passing, guardrails demonstrated on seeded violations.

### A1 - Encryption and transcript core

Correctness of the primitives everything else rests on.

| # | Statement |
| --- | --- |
| A1.1 | Pedersen correctness: `commit(x,r) = x·G + r·H`, with additive homomorphism |
| A1.2 | Pedersen binding reduces to discrete log between `G` and `H` |
| A1.3 | ElGamal keypair well-formedness (zero scalar rejected) |
| A1.4 | ElGamal round-trip and the ciphertext homomorphism used downstream |
| A1.5 | Key derivation is deterministic and domain-separated |
| A1.6 | Transcript sponge inputs are injective on the absorbed message sequence |
| A1.7 | The identity point is rejected before absorption |
| A1.8 | Challenge reduction is near-uniform (64-byte wide reduction) |

**Acceptance:** all eight statements closed and axiom-audited, and the executable spec passes the zk-sdk test vectors, including negative cases for identity rejection.

### A2 - Sigma verifier correctness

For each of the seven sigma verifiers: the verifier accepts exactly when the documented algebraic verification equations hold over the transcript-derived challenges, with identity guards in force, and honest proofs are accepted except with negligible probability over the prover's randomness (completeness).

| # | Statement |
| --- | --- |
| A2.1 | Ciphertext-commitment equality: correctness and completeness of `verify` (the proof that a ciphertext and a Pedersen commitment hide the same value) |
| A2.2 | Ciphertext-ciphertext equality: correctness and completeness (two ciphertexts, possibly under different keys, encrypt the same value) |
| A2.3 | Zero-ciphertext: correctness and completeness (a ciphertext encrypts zero) |
| A2.4 | Grouped-ciphertext validity, 2 handles: correctness and completeness (a grouped ciphertext is well-formed for both decryption handles), including that the challenge is bound to the ciphertext the verifier was given, via `GroupedElGamalCiphertext::to_bytes` |
| A2.5 | Grouped-ciphertext validity, 3 handles: correctness and completeness (well-formedness including the auditor handle), with the same binding obligation as A2.4 |
| A2.6 | Batched grouped-ciphertext validity: correctness and completeness of the batched form (both 2- and 3-handle variants), with the same binding obligation over both the `lo` and `hi` ciphertexts |
| A2.7 | Percentage-with-cap: correctness and completeness (the fee commitment opens to the cap, or the delta and claimed commitments open to the same value) |
| A2.8 | Pubkey validity: correctness and completeness (the prover knows the secret key for a stated ElGamal pubkey) |

**Acceptance:** all eight theorem pairs closed, each spec differentially tested against the Rust `verify_proof` on honest proofs and one-field mutations.

### A3 - Range-proof verifier correctness

The Bulletproofs range-proof verifier, the single heaviest theorem in the engagement, carried as its own milestone so that its risk is tracked and reported separately. Functional correctness only: no Bulletproofs-soundness claim is made.

| # | Statement |
| --- | --- |
| A3.1 | Verifier correctness: `verify` accepts exactly when the aggregated Bulletproofs verification equation (including the inner-product argument check) holds over the transcript-derived challenges |
| A3.2 | Completeness: for in-range values with commitments `V_j` that are not the identity, the probability over the prover's nonces that an honestly generated range proof has inner-product points `L`, `R` that are not the identity, challenges `y`, `u_j` that are not zero, and is rejected, is negligible |
| A3.3 | Bit-length enforcement: a bit-length vector whose sum does not match the aggregate proof size is rejected, covering aggregation of multiple values and non-power-of-two bit-lengths |
| A3.4 | Batch-variant consistency: the u64, u128 and u256 batched entry points enforce the same verification equation with their respective aggregate sizes |

**Acceptance:** all four closed and axiom-audited, differential tests against the Rust verifier on u64, u128 and u256 vectors, including rejecting cases for mismatched bit-length vectors.

## Not included

Listed for completeness and available as separately scoped engagements on request.

**A4 - Soundness, capstone, and release.** Special-soundness extractors for the three sigma protocols on the balance-integrity path, the packaged top-level theorem, the auto-generated trust ledger, and the reproducible release build.

**A5 - Confidentiality.** Twisted-ElGamal IND-CPA under DDH, optionally with honest-verifier zero-knowledge simulators.

**A6 - Residual sigma soundness.** Extractors for the remaining four sigma protocols.

## Assumptions - the enumerated trusted base

**Cryptographic assumptions**, carried in `Assumption.lean`: soundness of all sigma protocols and of the Bulletproofs range proof (extractor work is out of the base scope), honest-verifier zero knowledge for all proofs, ElGamal amount-hiding under DDH, hardness of the discrete log of `H` base `G`, Fiat-Shamir soundness in the random-oracle model, and HMAC-SHA512 as a random oracle.

**Foundational trusted base:**

- **Two small axiomatized interfaces**, differentially tested against the Rust they model, not proven from source: `Interface/Curve.lean` (Ristretto group, scalar field, `G` and `H` nonzero, multiscalar multiplication; also against RFC 9496's vectors) and `Interface/{Transcript,Kdf}.lean` (the sponge underlying merlin, modeled as a deterministic sponge, and the HKDF-SHA512 key derivation). Transcript theorems are proven relative to these models; their content is that the sdk absorbs the right data in the right order, and that distinct absorbed sequences give distinct sponge inputs (A1.6's injectivity).
- **The Charon+Aeneas translation**, pinned to exact tool versions and upstream commits, differentially tested - including the enumerated bindings that link each external call in the translated code to its axiomatized interface.
- **Pre-extraction patches** (`patches/pre/`): the translation is of the patched Rust, so that it behaves as upstream's does is assumed. CI runs the sdk's own tests on the patched source; a patch may not drop an upstream test or change what one checks.
- **Post-extraction patches** (`patches/post/`): reviewed edits to the generated Lean; the theorems are about the patched Lean. Each must apply to every target its heading names, or the extraction stops.
- **Hand-modeled code** for source outside the supported Rust subset: a proven refinement where a translation exists, a differentially tested modeling claim where it does not, recorded per item in the M0 translation-gap inventory. The range proof's generator table is one: its control flow is modeled over two uninterpreted point sequences (the SHAKE256 derivation), which carry no property.
- **Uniform nonces**: `random_nonces`, `random_vectors` and `Scalar::random` (`OsRng`) are opaque in the model; the completeness probabilities on the Rust (`new_verify_prob`) take their draws to be uniform (`uniformNonces`; `random_vectors(n)`: two length-`n` vectors), and independent across calls: A2.7's span several calls and also hold its simulated branch's challenge and responses. An idealization: `Scalar::random` reduces 64 `OsRng` bytes mod `ell`, within `2^-260` of uniform per scalar (A1.8's reduction). A modeling assumption, not an axiom.
- **The Lean kernel** and its three standard built-in axioms, the base of the axiom whitelist.

**Excluded by scope, not by axiom:** `auth_encryption.rs` and `discrete_log.rs` sit on the owner-side storage and decryption paths and are unreachable from any `verify` call graph. No theorem depends on them, and no axiom asserts anything about them. A1.4's round-trip is accordingly stated at the group-element level, with discrete-log amount recovery outside it. Exclusion is implemented as an opaque boundary (`opaque_extra` in `targets.toml`), so these items do appear in the whitelist as uninterpreted symbols carrying no properties - expected entries, not drift.

Every delivered theorem's printed assumptions must draw only from this list; the CI axiom whitelist is its mechanical form, and CI fails on anything else.

## Schedule and policy

Three people, milestone-based. The milestones are strictly ordered M0, A1, A2, A3. A2's seven verifiers are independent units, so an overrun sheds an individual verifier to named-assumption status (its statement still ships) rather than slipping the milestone. Never reduced: the A1 transcript theorems and the equality and validity verifiers in A2, since these carry the balance-integrity path.
