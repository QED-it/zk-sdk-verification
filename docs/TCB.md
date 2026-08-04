# Trusted Computing Base (TCB)

Living inventory of what this development **assumes** versus what it **proves**.
Aligned with the tier list in [`full-proposal.md`](full-proposal.md) (§ Assumptions and out of scope).
Milestone C's acceptance criterion: a top-level theorem whose `#print axioms` equals exactly
the undischarged Tier 1 plus Tier 2 below — nothing else.

**Integrity, not confidentiality.** Theorems target no inflation, value conservation, and
correct gating. Amount-hiding and zero-knowledge sit in Tier 1 as named assumptions.

---

## Tier 1 — Cryptographic assumptions

To live in `Assumption.lean` (M0 Step 4; **not yet written**). Track B cites these by name;
Track A discharges the three CT-critical special-soundness entries (A3); the rest carry
into milestone C unchanged.

| Assumption | Disposition |
| --- | --- |
| Special soundness: ciphertext-commitment equality | Discharged in A3.1 |
| Special soundness: grouped-ciphertext validity (3 handles) | Discharged in A3.2 |
| Special soundness: percentage-with-cap | Discharged in A3.3 |
| Soundness of the other four sigma proofs | Carried |
| Honest-verifier zero-knowledge (all proofs) | Carried (confidentiality) |
| Discrete-log assumption | Carried |
| Twisted-ElGamal IND-CPA (amount-hiding under DDH) | Carried (confidentiality) |
| Bulletproofs range-proof soundness | Carried (paper-level; we prove verifier *correctness* / wiring in A2.8) |
| Fiat-Shamir soundness (ROM) | Carried |
| Hashes as ideal sponges | Carried |

---

## Tier 2 — Trusted base

Components we rely on without proving them from first principles. Every axiom that appears
in a theorem's `#print axioms` must be accounted for here (or in Tier 1).

### 2.1 Curve arithmetic (`curve25519-dalek`)

Axiomatized in [`verification/CtVerification/Spec/Curve.lean`](../verification/CtVerification/Spec/Curve.lean)
as `CT.Curve` (`Scalar`, `Point`, field/group/module instances, generators `G`/`H`).

Rationale: dalek is `unsafe`, SIMD, platform-specific field code — outside Aeneas by design.
Backed by differential tests against dalek / Fiat-Crypto / HACL\* vectors (planned; vectors
not yet in-repo). Binding of `H` w.r.t. `G` is a DL statement (A1.2), not a curve axiom.

### 2.2 Hand-written external models and bridges

Aeneas emits opaque holes (`*External_Template.lean`). Filled by hand so the generated
model types against `CT.Curve`, not fresh disconnected axioms:

| File | Role | Status |
| --- | --- | --- |
| `SolanaZkSdk/TypesExternal.lean` | `RistrettoPoint`/`Scalar` ≡ `CT.Curve.Point`/`Scalar` | Present (Pedersen) |
| `SolanaZkSdk/Bridge.lean` | `rfl` checks identifying extracted types with the curve | Present |
| Future `FunsExternal.lean` / other bridges | Opaque bodies (e.g. `H` LazyLock, `multiscalar_mul`) | As gaps appear |
| Gap inventory (M0 Step 2) | Each non-translatable item: axiomatized *or* hand-modelled + refinement | Not frozen |

Each axiomatized gap is Tier 2; each hand model is Tier 2 until its refinement proof lands.

### 2.3 Translation faithfulness (Charon / Aeneas)

Pinned in `repos.lock`: Charon `cb50ff1`, Aeneas `bc2eb6f` (Lean backend requires
`lean-toolchain` **v4.31.0**).

We trust that, for code inside the supported subset, the LLBC→Lean model preserves the
source semantics. Unsupported constructs must surface as named holes (2.2), never silently
drop. Compilers that *deploy* the Rust (sBPF for token-2022; native linkage of the ZK
ElGamal Proof builtin) are also Tier 2: proofs reason about Rust *upstream* of those
compilers, not about bytecode.

### 2.4 Solana runtime

Account model, CPI, instruction dispatch outside the CT path under verification, sysvar
semantics, and anything beyond the scoped Token-2022 / zk-sdk surface. Transfer-hook
*callbacks* are untrusted boundaries: we prove CT invariants hold regardless of hook
behavior, not the hook program itself (see Tier 3).

### 2.5 Proof assistant

Lean 4 kernel (v4.31.0) and the Mathlib fragments imported by the development. CI
(planned, M0 Step 6) will whitelist `#print axioms` and ban `sorry` / `native_decide`.

---

## Tier 3 — Out of scope (not assumed as security claims)

- Constant-time / side-channel freedom
- Client-side proof generation (beyond encoding consistency of what reaches the verifier)
- Transfer-hook internals; liveness / economic properties
- Confidentiality as a theorem (carried in Tier 1 instead)

---

## Repo map (trust vs subject)

```
vendor/zk-elgamal-proof, vendor/token-2022     SUBJECT  (pinned source)
vendor/charon, vendor/aeneas                  TCB 2.3  (translator pins)
verification/SolanaZkSdk/Types.lean           SUBJECT  (generated model; gitignored)
verification/SolanaZkSdk/Funs.lean            SUBJECT  (generated model; gitignored)
verification/SolanaZkSdk/TypesExternal.lean   TCB 2.2  (hand bridge)
verification/SolanaZkSdk/Bridge.lean          checks 2.2 ↔ Spec
verification/CtVerification/Spec/Curve.lean   TCB 2.1  (axiomatized curve)
verification/CtVerification/Spec/Pedersen.lean  SPEC   (protocol math; proved against TCB)
Assumption.lean (planned)                     TCB 1    (named crypto assumptions)
```

**Spec vs TCB.** `Spec/*.lean` states protocol intent. Only the *axiomatic* parts of Spec
(today: `Curve.lean`) are Tier 2. Proved lemmas in Spec (e.g. `CT.Pedersen.commit_add`)
rest on those axioms plus the kernel — they are not additional trust.

---

## Status

| Item | State |
| --- | --- |
| `Spec/Curve.lean` first cut | In tree; Pedersen-scoped |
| TypesExternal / Bridge (Pedersen) | In tree |
| `Assumption.lean` | Not started (M0 Step 4) |
| Full gap inventory + freeze | Not started (M0 Step 2) |
| Differential curve vectors | Not started |
| CI axiom whitelist | Not started (M0 Step 6) |
| Trust ledger (`#print axioms` per theorem) | Milestone C |

When `Assumption.lean` lands, keep this file and that module in lockstep: Tier 1 names here
must match the Lean identifiers Track B cites.
