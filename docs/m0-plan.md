# M0 — Foundations: Step Breakdown

Derived from `docs/full-proposal.md` (§ "M0 — Foundations", lines 129–151, plus the
assumptions and schedule sections).

**Nature:** Infrastructure only — no proof work. All three people
(P1 Lean architecture expert, P2 cryptographer, P3 Rust verification engineer),
Month 1. The gap classification, assumptions, and skeleton must be **agreed with
the Solana team and frozen before A1 and B1 begin** (proposal line 131).

---

## Step 1 — Stand up the Charon/Aeneas pipeline

- Pin commits on both repos: `solana-program/zk-elgamal-proof` (the `zk-sdk`:
  encryption, sigma proofs, range proof, transcript) and `solana-program/token-2022`
  (the `confidential_transfer`, `confidential_transfer_fee`, `confidential_mint_burn`
  extensions, proof extraction, and the named extension interactions).
- Run Charon/Aeneas end-to-end so it emits **compiling Lean models** of both codebases.
- *Acceptance contribution:* a clean pipeline run from the pinned commits.

## Step 2 — Produce the translation-gap inventory

- Enumerate every place the Rust falls outside Aeneas's supported safe-Rust subset.
- Classify **each** gap as one of:
  - **axiomatized** — backed by differential testing against reference vectors, or
  - **hand-modeled** — with a refinement proof obligation back to source
    (proposal line 35).
- This classification is the artifact agreed with Solana and **frozen** before
  Tracks A/B begin.

## Step 3 — Write `Spec/Curve.lean` (axiomatized curve arithmetic)

- Define the axiomatized curve-arithmetic interface: Ristretto group, scalar field,
  multiscalar-mul.
- This is the deliberately-not-verified layer (`curve25519-dalek`: `unsafe`, SIMD
  AVX2/AVX512, platform-specific field representations, constant-time bit-twiddling —
  outside Aeneas by design).
- Back it with differential tests against **curve25519-dalek** and
  **Fiat-Crypto/HACL\*** vectors.

## Step 4 — Write `Assumption.lean` (the named-assumption file)

- Enumerate the **complete** assumption set the whole development rests on (this is
  the Track A / Track B decoupling device).
- Structure so that: Track B theorems cite the cryptographic assumptions; Track A
  will later discharge the three CT-critical sigma-soundness entries; everything else
  is carried verbatim into milestone C.
- Should line up with the Tier-1 / Tier-2 lists at the end of the proposal.

## Step 5 — Build the `Spec/` skeleton (all theorems stated + stubbed)

- State, compile, and stub **every** theorem A1.1 → B3.7 **plus** the C end-to-end
  theorem.
- Predicates derived from **protocol math + documented design, not from the Rust**
  (so we prove code against intent, not against itself).
- Each predicate annotated with its source; reviewed with Solana where no external
  spec exists.

## Step 6 — Install CI guardrails

- No `sorry`.
- A `#print axioms` **whitelist**.
- A `native_decide` **ban**.
- **Vacuity witnesses** per top-level theorem (so stubs can't be trivially/vacuously
  "true").

## Step 7 — M0 closing presentation to the Solana team

Explicit alignment before any proof work, covering:

1. the **gap inventory** and proposed resolutions,
2. the **full theorem skeleton** A1 → C, and
3. the **complete assumption set** in `Assumption.lean`.

---

## M0 Acceptance

The proposal's literal acceptance criteria (line 143):

- Clean pipeline run from pinned commits.
- All stubs compiling.
- Guardrails demonstrated.

**Separate precondition — the freeze gate (line 131):** the gap classification,
assumptions, and theorem skeleton are agreed with the Solana team and frozen before
A1 and B1 begin. This is the goal of the Step 7 closing presentation, distinct from
the acceptance criteria above.

---

## Suggested ordering *(not from the proposal — planning inference)*

- Step 1 gates Step 2 (gaps are discovered by running the pipeline).
- Steps 3–6 can run largely in parallel across P1/P2/P3 once the pipeline is up.
- Step 7 is the freeze gate that closes M0 and opens A1/B1.
