# Formal Verification of Solana Confidential Transfers

> **Parked.** The scope of record is [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md), which covers the
> zk-sdk alone - Track A below, in full. This document and [`ct-m0.md`](ct-m0.md) preserve the
> Token-2022 CT track so it is recoverable rather than lost.
>
> **Rule:** the repo carries no CT or Token-2022 trace outside `docs/ct/`. Anything belonging to
> this track, and only to it, goes here - docs keeping a `ct-` filename prefix so a path fragment
> alone identifies the track, non-doc assets (`milestone-flow.png`) CT-only by location. The
> `token22-ct-paths` extraction scope was dropped deliberately (`6e28294`) and survives on
> `master`; `ct-m0.md` says how to restore the repo pin, the patches, and the fetch logic.


## Background

This proposal follows QEDIT's audit of the Token-2022 Confidential Transfer (CT) extension. That work gave us line-level knowledge of the CT verification path and surfaced a class of issues (e.g. composition with other extensions) that testing and human review do not reliably catch, alongside the soundness bugs the ZK ElGamal proof program has already produced (https://solana.com/tr/news/post-mortem-june-25-2025).

We propose a comprehensive formal verification, in Lean, of the on-chain CT verification path. The work has three parts:

1. **Validate the spec with the Solana team**. A key requirements of the FV effort is a clear, verified specification against which the implementation will be tested.
2. **Formal verification of the CT verification path:** machine-checked proofs that the proof checks are sound, that public inputs are correctly extracted, and that the path's encoding and validation invariants hold.
3. **A bounded composability model:** a framework that narrows the apparent $n^2$ interaction between CT and the other Token-2022 extensions to a small, justified set, and proves the invariants of CT composed with each. This covers both the invariants a composition is designed to uphold against and the invariants users implicitly rely upon but that no code enforces - the class behind our audit's permanent-delegate finding ("[Permanent Delegate Bypass via Confidential Transfers](https://app.notion.com/p/Solana-s-Confidential-Transfer-Audit-Final-report-2a0296c1155280b98e7cd2aa204190f4?pvs=21)").

---
## Why this work, and why now

### The bugs found in audits share a cause

**Split verification logic.** Checking a proof is spread across several modules and functions no single component sees the whole statement. Public inputs are not constrained in one place and Fiat-Shamir transcripts do not absorb all instance parameters. Our audit found the same shape in proof generation: constructors trust the caller to configure the transcript correctly, and accept amounts inconsistent with their commitments or bit-lengths, returning a valid-looking proof that can never verify ([**Issue: Invalid Sigma Proof Generation from Unchecked  Parameters [#b13]**](https://app.notion.com/p/Issue-Invalid-Sigma-Proof-Generation-from-Unchecked-Parameters-b13-2a6296c1155280389973cbe09b3b4c15?pvs=21))

**Implicit preconditions in public APIs.** Functions assume callers supply canonical encodings, validated points, and consistent inputs, documenting those assumptions only in comments. The happy path passes every test; the abstraction is not self-contained. This is what a machine-checked precondition makes explicit.

**Composition.** A class of bugs arise where CT meets the runtime, not inside the cryptography. Composition bugs live in the interaction, not in any one file and are hard to check comprehensively. This is what FV is tailored to check.

Testing checks the inputs the devs think of, auditing checks what a human can hold in their head over a few weeks. Neither establishes that *no* input - non-canonical, or malicious - can break soundness by violating invariants. That is the gap formal verification closes.

### The security horizon is long and asymmetric

CT ciphertexts encode balance information and are published on-chain permanently. A soundness break in a range proof or sigma protocol is potential silent inflation or balance forgery in a system whose privacy makes the breakage harder to detect after the fact (e.g. https://forum.zcashcommunity.com/t/the-orchard-counterfeiting-vulnerability-and-next-steps/56015). That asymmetry justifies the heavier tool.

### The tooling is ready

Verifying real Rust against a proof assistant is now tractable for code of this size and style.

- **Aeneas (**https://github.com/AeneasVerif/aeneas) translates a well-behaved subset of Rust into a pure functional model in Lean, so we reason about the actual source rather than a re-model that can drift from it. Where code falls outside the supported subset, we hand-model it and prove a refinement to the source.
- **Lean 4 with Mathlib (**https://github.com/leanprover-community/mathlib4**)** provides the mathematical foundation these proofs rest on - finite groups, finite fields - so the cryptographic layer (commitment binding, sigma-protocol soundness, Fiat-Shamir) is built on solid ground rather than from scratch.
- **Other recent tools**: the Lean ecosystem is growing rapidly with cryptographic and computer-scientific libraries such as [CompPoly](https://github.com/Verified-zkEVM/CompPoly), [Arklib](https://github.com/Verified-zkEVM/ArkLib), [VCV-io](https://github.com/Verified-zkEVM/VCV-io), and [CSLib](https://github.com/leanprover/cslib/). We will also likely use formal verification tools such as [Hax](https://github.com/cryspen/hax) and [Anneal](https://crates.io/crates/cargo-anneal).

---

## Properties to be proven

The objective is machine-checked theorems in Lean about the CT verification path, plus the infrastructure that produces and maintains them. The effort proves CT's **integrity** properties (no inflation, value conservation, correct gating). It does **not** prove CT's **confidentiality**. Amount-hiding (twisted-ElGamal IND-CPA) and zero-knowledge of the proofs are named assumptions rather than theorems (see Trusted base below).

**Cryptographic layer (Track A).** Verifier correctness for every sigma protocol in the zk-sdk ([repo](https://github.com/solana-program/zk-elgamal-proof/tree/main/zk-sdk/src)) and for the Bulletproofs range-proof verifier, together with the encryption and transcript primitives beneath them, is specified in [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md) - a self-contained engagement this document treats as Track A in full. Its statements are not restated here. What matters below is the interface it exposes: each verifier accepts exactly when its documented algebraic verification equations hold over the transcript-derived challenges, with identity-point guards in force, and honest proofs are accepted. Proof-system soundness - the Bulletproofs range guarantee, sigma special soundness, and Fiat-Shamir in the random-oracle model - stays a named assumption unless Track A's separately scoped soundness milestones are taken.

**Public-input extraction and cross-binding.** We prove the token path computes expected public inputs itself rather than trusting submitted ones. This includes accepting a proof context only when its source instruction or account checks out, and the transfer cross-binding that ties the equality, validity, and range proofs to the same commitments and bit-lengths. This is what carries a Track A verifier statement onto the right values, and what feeds the range-proof assumption the exact commitments and bit-lengths it requires - the link that prevents balance and amount overflow attacks.

**Encoding and validation invariants.** We prove that instruction and proof-type ABI encodings are stable and unambiguous at the token-path boundary. The corresponding point-validation properties (identity rejection before absorption, bias-free challenge reduction) are Track A statements.

**Bounded composition safety.** We prove CT's security-relevant invariants are preserved under composition with a fixed, named set of extensions, within the model of Section 4.

Each theorem ships with its statement, its proof, and a note on what remains trusted. That note covers what is assumed without proof: the underlying primitives, the Lean kernel, the Aeneas translation or refinement, and the cryptographic hardness assumptions. So, the full assumption set is visible.

---

## Scope: the bounded composability model

Formally verifying CT against every other extension looks like an O(n²) problem: in principle any extension can be enabled alongside any other, the dispatcher permits all pairwise combinations, and Token-2022 is designed to keep gaining extensions over time ([docs](https://solana.com/docs/tokens/extensions)). 

Verified literally, that target is neither practical nor the right one.

Token-2022 doesn't prevent incompatible extension pairs at activation time. So a mint can be created with CT plus an extension it can't actually work with (e.g., non-transferable). We keep these contradictory pairings in scope and prove they fail safely.

What genuinely prunes the space is **invariant-orthogonality.** CT's soundness rests on two invariant classes: **balance integrity** (encrypted balances stay consistent under transfer, mint, and burn, no inflation or forgery) and **authority/approval** (operating on a confidential balance requires the correct authority). Most extensions that can co-occur with CT act on disjoint state - metadata, interest-bearing, immutable-owner, scaled-UI-amount, the metadata/group pointers, and the like - and cannot touch those invariants. The composition is a non-interaction.

What remains is the **in-scope set**: an extension is in scope for the CT audit **if and only if** it reads or writes encrypted balances, or gates the transfer/approval flow.

For the in-scope set the model works at two levels.

**Specified composed invariants.** Where CT and an extension are designed to work together - or are designed to safely refuse to. We prove the joint code upholds the property the composition is meant to guarantee:

| Extension | Composed invariant |
| --- | --- |
| Confidential transfer | Base case - the CT invariants themselves |
| Confidential transfer fee | Fee is correctly assessed on the confidential amount; balance integrity holds |
| Confidential mint / burn | Supply changes match the encrypted balance changes |
| Pausable | A paused mint cannot move confidential balances |
| Account-state / non-transferable gating | A frozen or non-transferable account is barred from CT deposit, withdraw, and transfer - the operation aborts and no balance moves - even when the mint was created with both extensions set |
| Transfer hook | The hook is invoked on every confidential transfer and its rejection aborts the transfer (with the caveat that the hook receives no plaintext amount) |
| CPI guard | A CPI-guarded account cannot have its confidential balance moved via CPI |
| Memo transfer | A confidential credit to a memo-required account fails unless preceded by a sibling memo instruction |

**Implied composed invariants.** Some extensions coexist with CT on live mints while the property an issuer *relies on* is never established in code - e.g. the "Permanent Delegate Bypass via Confidential Transfers" finding in QEDIT's audit.

Here CT's own invariants stay intact, yet the composed invariant ("the delegate can always act") silently fails. The model's job is to make that implied invariant explicit and prove whether the code satisfies it.

Formalizing implied invariants across the whole extension set is possible, but a substantially larger effort.

**Out of scope:**

- **Transfer-hook callbacks:** when CT triggers a hook into an external program, that program can do anything. We do not verify the external program itself, but we prove that CT's invariants hold regardless of what happens on the other side of that boundary.
- **Client-side proof generation:** ZK proof generation happens on the client side, before submission on-chain. We do not verify this process in depth, we only verify that the encodings it produces are correct and consistent.

---

# Milestones

**Code under verification.** Two repos: `solana-program/zk-elgamal-proof` (the `zk-sdk` encryption, sigma proofs, range proof, and transcript - Track A, scoped in [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md)) and `solana-program/token-2022` (the `confidential_transfer`, `confidential_transfer_fee`, and `confidential_mint_burn` extensions, proof extraction, and the named extension interactions - Track B, scoped below).

**Proof artifact.** Lean 4 plus Mathlib. Rust is translated to Lean functional models with Charon/Aeneas. Theorem statements are human-written and reviewed, and proofs may come from any mix of humans, classical automation, and LLM agents, with the kernel as the judge.

**What we prove, and what we don't.** This effort establishes CT's integrity: no inflation, value conservation, and correct gating. It does not establish confidentiality (amount-hiding and zero-knowledge), which is carried as a named assumption. The complete assumption set is enumerated at the end and enforced in CI.

## Structure:

A foundation step, two linear tracks, and a join. 

**Track A** verifies the cryptography and is specified in full by [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md): M0 foundations, A1 encryption and transcript core, A2 sigma verifier correctness, A3 range-proof verifier correctness. **Track B**, specified below, verifies the token path.

The decoupling device is `Assumption.lean`, a named-assumption file written in M0: every Track B theorem is proven *conditional on* named assumptions about the verifiers, and Track A discharges those its scope covers. What Track A as scoped discharges is verifier *correctness* - that each verifier implements its documented algebraic check. Proof-system *soundness* stays assumed, since the soundness extractors are Track A's separately scoped A4 and A6. The tracks share no dependency and run in parallel, meeting only at the join, which substitutes the discharged results into Track B for the end-to-end theorem.

![image.png](milestone-flow.png)

```
          Track A:  A1 --> A2 --> A3 --+
          |                       |    |
          |                 disch v    |
     M0 --+            [Assumption.lean]+--> C (join)
          |                 cites ^    |
          |                       |    |
          Track B:  B1 --> B2 --> B3 --+
```

## M0 - Foundations

Infrastructure only, and shared by both tracks. Track A's half - the zk-sdk pipeline, the axiomatized `Spec/Curve.lean` and `Spec/Transcript.lean` interfaces with their differential-test harnesses, and the zk-sdk gap inventory - is specified in [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md). This document adds the token-2022 half.

Deliverables here: the Charon/Aeneas pipeline producing compiling Lean models of the token-2022 CT extensions and the proof-extraction path, with a translation-gap inventory. Each gap in this inventory is classified as either axiomatized (with differential testing against reference vectors) or hand-modeled. The classification is agreed with the Solana team and frozen before A1 and B1 begin.

`Assumption.lean`, the complete, enumerated set of named assumptions the development rests on. Track B cites the cryptographic ones, Track A discharges the verifier-correctness entries its scope covers, and everything else remains assumed and is carried verbatim into milestone C's assumption set.

`Spec/` skeleton: every B1-B3 theorem plus the C end-to-end theorem stated, compiling, and stubbed, alongside Track A's own skeleton. Predicates are derived from the protocol math and documented design (not from Rust), each annotated with its source and reviewed with the Solana team where no external spec exists, so deliverables prove the code against the intended protocol rather than against itself.

CI guardrails: no `sorry`, a `#print axioms` whitelist, a `native_decide` ban, and vacuity witnesses per top-level theorem.

**Acceptance:** a clean pipeline run from pinned commits, all stubs compiling, and the guardrails demonstrated.

M0 closes with a presentation to the Solana team covering three things:

- the gap inventory and its proposed resolutions,
- the full theorem skeleton from A1 through C, and
- the complete assumption set in Assumption.lean.

The goal is explicit alignment on what is proven, what is assumed, and how each gap is filled before any proof work begins on either track.

### Track A - Cryptography (zk-elgamal-proof)

Specified in full by [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md), which is the scope of record for
this track: M0 foundations, A1 encryption and transcript core, A2 sigma verifier correctness, and
A3 range-proof verifier correctness. Soundness extractors, confidentiality, and the
residual sigma soundness are listed there as separately scoped work (A4, A5, A6) and are not part
of the base engagement. Track B and milestone C below therefore cite proof-system soundness as a
named assumption, and inherit from Track A only the verifier-correctness statements.

### Track B - Token path

## B1 - Proof extraction and cross-binding

The integration glue that stops a valid proof being used about the wrong values.

| # | Statement |
| --- | --- |
| B1.1 | `decode_proof_instruction_checked`: a sysvar-path context is accepted only if the sibling program id and discriminant match what is expected |
| B1.2 | `context_state_checked`: an account-path context is accepted only if owner and proof type match |
| B1.3 | `transfer_cross_binding`: source pubkey equal across the equality and validity contexts, range commitments equal `[new_source, amount_lo, amount_hi]`, and bit-lengths equal `[64,16,32]` |
| B1.4 | `transfer_with_fee_cross_binding`: the five-proof analogue, including fee-ciphertext binding |
| B1.5 | `mint_cross_binding`: source pubkey equal across the equality and validity contexts, range commitments equal `[new_supply, amount_lo, amount_hi]`, and bit-lengths equal `[64,16,32]` |
| B1.6 | `burn_cross_binding`: source pubkey equal across the equality and validity contexts, range commitments equal `[remaining_balance, amount_lo, amount_hi]`, and bit-lengths equal `[64,16,32]` |
| B1.7 | `withdraw_cross_binding`: range commitments equal `[amount]`, and bit-lengths equal `[64]` |

**Acceptance:** all closed, with B1.3 and B1.4 each given an adversarial vacuity suite of mutated contexts that must be rejected.

## B2 - CT state machine

Balance integrity across the deposit, withdraw, transfer, and apply-pending cycle.

| # | Statement |
| --- | --- |
| B2.1 | `no_overflow_underflow`: counter and balance arithmetic stays in range on every path |
| B2.2 | `value_conservation`: each instruction's encrypted transition conserves plaintext value |
| B2.3 | `remaining_balance_nonneg`: an accepted transfer keeps the source balance non-negative, so there is no inflation by underflow |
| B2.4 | `pending_counter_reconciliation`: apply-pending zeroes pending state and drops no credited transfer |
| B2.5 | `authority_required`: every state-mutating instruction checks the owner or authority before mutation |
| B2.6 | `no_inflation` (capstone): total plaintext supply is invariant except for deposit and withdraw by their public amounts |

**Acceptance:** B2.1 through B2.5 closed individually, B2.6 as a corollary, with assumption sets matched against `Assumption.lean`.

## B3 - Specified composed invariants

CT's integrity is preserved under composition with each extension that touches the CT path.

| # | Statement |
| --- | --- |
| B3.1 | `fee_assessed_correctly`: the fee ciphertext binds to its proof and conservation extends to source = destination + fee |
| B3.2 | `mint_burn_supply`: confidential mint and burn change encrypted supply by exactly the proven amount |
| B3.3 | `paused_blocks_ct`: a paused mint aborts deposit, withdraw, and transfer before any mutation |
| B3.4 | `frozen_nontransferable_gating`: a frozen or non-transferable account is rejected with no balance moved, even on a mint created with both extensions |
| B3.5 | `hook_invoked_and_binding`: the transfer hook is invoked and its failure aborts the transfer, with CT invariants holding for arbitrary hook behavior |
| B3.6 | `cpi_guard_blocks`: a CPI-guarded account's confidential balance cannot move via CPI |
| B3.7 | `memo_required_enforced`: a credit to a memo-required account is rejected without a preceding memo |

**Acceptance:** all seven closed, each with a reachability witness (an accepting trace for the allowed case, a rejecting trace for the blocked case). The transfer hook is treated as an untrusted boundary.

---

## C - Join: composition, ledger, release (depends on Track A and B3)

Substitute Track A's discharged theorems for the cited assumptions to obtain one end-to-end theorem: verifier correctness plus the remaining named assumptions - proof-system soundness chief among them - imply the B2 and B3 invariants for the full instruction-dispatch path. Ship the trust ledger (each theorem mapped to its commit and assumption set, auto-generated from `#print axioms`), a reproducible build, and a third-party-auditable report.

**End-to-end theorem (informal):** under ****the assumptions of `Assumption.lean`, for any valid mint state and any sequence of well-formed CT instructions processed through the full dispatch path, the resulting execution trace satisfies:

- value conservation: every instruction's encrypted transition conserves plaintext value (B2.2),
- no inflation: across the whole sequence, total plaintext supply changes only by the public amounts of deposits and withdrawals (B2.6),
- correct gating holds: no state mutation occurs anywhere in the sequence without the required authority (B2.5), and
- compositional safety: these invariants are preserved at every step under composition with the named in-scope extensions (B3).

**Acceptance:** one top-level theorem whose printed assumptions equal exactly the undischarged Tier 1 plus Tier 2 below, with CI green on a clean clone and the residual assumptions stated prominently rather than buried.

## Assumptions and out of scope

**Tier 1 - cryptographic assumptions** (in `Assumption.lean`): special soundness of all seven sigma proofs, honest-verifier zero-knowledge for all proofs, DL assumption, twisted-ElGamal IND-CPA amount-hiding under DDH, Bulletproofs range-proof soundness, Fiat-Shamir soundness in the random-oracle model, and hashes modelled as ideal sponges. Sigma special soundness is discharged only if Track A's separately scoped soundness milestones (A4, A6) are taken. The zero-knowledge and amount-hiding entries are the confidentiality claim and the chief reason this is an integrity result, not a privacy one.

**Tier 2 - trusted base:** curve25519-dalek arithmetic behind the axiomatized interface (differential-tested, not proven), Aeneas translation faithfulness, hand-written external models, and the Solana runtime.

**Tier 3 - out of scope:** Constant-time and side-channel freedom. Client-side proof generation. Transfer-hook internals and liveness or economic properties.

Milestone C's printed assumption set must equal Tier 1 (undischarged) plus Tier 2 exactly, and CI fails on anything else.

## Schedule - 3 people, 6 months (LLM-assisted)

The personnel include a Lean architecture expert (P1), a cryptographer (P2), and a Rust verification engineer (P3), with P1 and P3 sharing Track B. Total budget is 18 person-months. The Track A rows below are the calendar view of [`docs/zk-sdk-scope.md`](../zk-sdk-scope.md); its own acceptance criteria and reduction policy govern them.

| Milestone | Calendar | Staffing |
| --- | --- | --- |
| M0, foundations | Month 1 | P1, P2, P3 |
| A1, encryption and transcript | Month 2 | P2 |
| A2, sigma verifier correctness | Months 3-4 | P2 |
| A3, range-proof verifier correctness | Month 5 | P2 |
| B1, extraction and cross-binding | Months 2-3 | P1, P3 |
| B2, CT state machine | Months 3-5 | P1, P3 |
| B3, composed invariants | Months 5-6 | P1, P3 |
| C, join and release | Month 6 | P1, P2, P3 |

**The work is organised around a formal-verification team whose primary strength is not only cryptography, but proof engineering at protocol scale.**

- **Lean expert.** A formal-verification expert with deep Lean experience in smart-contract systems, cryptographic primitives, and blockchain protocol verification. This role owns the formal architecture of the project: definitions, theorem boundaries, proof strategy, reusable libraries, and the final composition argument.
- **Cryptographer.** A seasoned cryptographer with production experience in Zcash, shielded assets, and other privacy protocols, and a member of the team that performed the Solana CT audit. This role translates CT's security-critical mechanisms into precise mathematical statements, ensuring the formal model captures the sigma-protocol, range-proof, and balance-conservation structure of the implementation.
- **Rust verification engineer.** A seasoned cryptography engineer with relevant Rust, protocol, and verification background, and a member of the team that performed the Solana CT audit. This role connects the formal model back to the Solana codebase, builds the extraction and checking workflow, and uses automation and LLM-assisted proof engineering to accelerate repetitive proof work without weakening review standards.

