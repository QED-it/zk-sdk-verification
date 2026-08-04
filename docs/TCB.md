# Trusted Computing Base (TCB)

Living inventory of what this development proves, assumes, or leaves outside its
claims. It refines the tier list in [`full-proposal.md`](full-proposal.md) without
freezing the eventual Lean interface: M0 Step 4 is **in progress**.

The target claim is integrity (no inflation, value conservation, and correct
gating), not confidentiality. An entry belongs in the future `Assumption.lean`
only when a theorem actually consumes it as a logical premise. Toolchain,
deployment, and checker trust remain visible here instead of becoming artificial
cryptographic axioms.

## Tier 1 — candidate logical assumptions

These names and groupings are provisional until the theorem skeleton supplies
stable predicates and makes their dependencies explicit.

| Candidate | Claim relevance | Planned disposition | Status |
| --- | --- | --- | --- |
| Special soundness: ciphertext-commitment equality | CT integrity | Discharge in A3.1 | Predicate not yet defined |
| Special soundness: grouped-ciphertext validity (3 handles) | CT integrity | Discharge in A3.2 | Predicate not yet defined |
| Special soundness: percentage-with-cap | CT integrity | Discharge in A3.3 | Predicate not yet defined |
| Soundness of the other four sigma proofs | Depends on reachable CT verifier use | Carry only where cited | Relevance review pending |
| Bulletproofs range-proof soundness | Range guarantee used by integrity proofs | Carry; A2.8 proves verifier wiring, not the paper | Predicate not yet defined |
| Fiat-Shamir soundness in the random-oracle model | Sigma-proof soundness | Carry where cited | Predicate not yet defined |
| Hashes modelled as ideal sponges | Fiat-Shamir/transcript reasoning | Carry where cited | Exact surface pending |
| Discrete-log assumption | Pedersen binding reduction (A1.2) | Carry where cited | Predicate not yet defined |
| Honest-verifier zero-knowledge | Confidentiality only | Do not attach to integrity theorems without a demonstrated dependency | Relevance review pending |
| Twisted-ElGamal IND-CPA under DDH | Confidentiality only | Do not attach to integrity theorems without a demonstrated dependency | Relevance review pending |

`#print axioms` reports global Lean axiom dependencies; explicit premises also
appear in theorem signatures. The eventual trust ledger must inspect both rather
than forcing every human trust statement into a global Lean axiom.

### Gate for `Assumption.lean`

Do not create the module merely to mirror this table. Add it once:

1. the relevant theorem predicates and their types exist;
2. each candidate is shown to be required by at least one in-scope theorem;
3. names and meanings have been reviewed with Solana; and
4. each entry has a declared outcome: discharged by Track A or carried to C.

## Tier 2 — model and deployment trust

These are components or correspondence claims relied on without proof from first
principles. They are not automatically logical premises of every theorem.

### Curve arithmetic

[`Spec/Curve.lean`](../verification/CtVerification/Spec/Curve.lean) axiomatizes the
Ristretto scalar field, point group, scalar action, and Pedersen generators. The
boundary is deliberate because `curve25519-dalek` uses unsafe, SIMD, and
platform-specific code outside Aeneas's intended subset.

The current interface is Pedersen-scoped. Differential tests against dalek and
independent vectors are planned, not present. The unknown discrete-log relation
between `G` and `H` is a Tier-1 binding premise, not a curve-arithmetic law.

### External models and bridges

Aeneas emits `*External_Template.lean` for opaque or unsupported items. Hand-written
files fill those holes and must be accounted for by the
[`gap decision register`](GAP-DECISIONS.md).

| Artifact | Role | Status |
| --- | --- | --- |
| `SolanaZkSdk/TypesExternal.lean` | Identifies extracted dalek point/scalar types with `CT.Curve` | Present for Pedersen |
| `SolanaZkSdk/Bridge.lean` | Checks those type identifications by reduction | Present |
| Function externals and future bridges | Supply opaque behavior | Not yet classified |

An axiomatized external remains trusted. A hand model remains trusted until its
refinement obligation to the pinned Rust source is discharged.

### Translation and source correspondence

`repos.lock` pins both Charon and Aeneas. We rely on Charon's Rust-to-LLBC lowering
and Aeneas's LLBC-to-Lean translation preserving the supported source semantics.
Unsupported constructs must surface in the generated inventory rather than being
silently treated as verified.

The proofs currently concern pinned Rust source upstream of native and sBPF
compilation. Correspondence between that source and deployed binaries is a separate
deployment assumption; this project does not prove compiler correctness or bytecode
equivalence.

### Solana runtime boundary

The model relies on the scoped semantics of accounts, sysvars, CPI, and instruction
dispatch that cross into the verified CT path. This is not a blanket assumption that
all runtime behavior is correct. Transfer-hook callbacks remain arbitrary: the goal
is to preserve CT invariants for any callback behavior, not to trust the callback.

## Foundational checker trust

Lean's kernel is trusted to check the proof terms. Mathlib proofs are kernel-checked
dependencies, not an additional collection of unverified axioms; any actual axioms
they introduce must still appear in the theorem audit. CI guardrails will separately
ban `sorry` and `native_decide` and review the allowed axiom surface.

## Out of scope — not assumed security claims

- Constant-time and side-channel freedom.
- Client-side proof generation, beyond in-scope encoding consistency.
- Transfer-hook internals, liveness, and economic properties.
- Confidentiality as a proved result.

Out of scope means no theorem is claimed. It must not be converted into a premise
that makes an integrity theorem appear stronger than it is.

## Repository map

```text
vendor/zk-elgamal-proof, vendor/token-2022       SUBJECT (pinned Rust)
vendor/charon, vendor/aeneas                    TCB (translation)
verification/SolanaZkSdk/{Types,Funs}.lean      SUBJECT (generated model)
verification/SolanaZkSdk/TypesExternal.lean     TCB (hand-written bridge)
verification/SolanaZkSdk/Bridge.lean            CHECK between model and spec
verification/CtVerification/Spec/Curve.lean     TCB (axiomatized interface)
verification/CtVerification/Spec/Pedersen.lean  SPEC plus proved lemmas
Assumption.lean                                 DEFERRED logical interface
```

## Current status

| Item | State |
| --- | --- |
| Human TCB ledger | In progress; initial categories and candidates recorded |
| Gap inventory | First full snapshot generated; classification in progress |
| Curve interface | Present, Pedersen-scoped; vectors pending |
| Pedersen type bridge | Present |
| `Assumption.lean` | Deferred until the entry gate above is met |
| CI axiom/trust ledger | M0 Step 6 / milestone C work |

This document, the gap decisions, theorem signatures, and printed Lean axioms must
eventually agree. None is a substitute for the others.
