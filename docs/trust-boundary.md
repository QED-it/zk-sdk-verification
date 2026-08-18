# M0 trust boundary

Generated from `verification/gaps.toml`. Edit the ledger, not this table.

## Translation gaps

| ID | Stage | Classification | Mechanism | Status | Contract |
| --- | --- | --- | --- | --- | --- |
| `GAP-CURVE-EXTERNALS` | external | axiomatized | external-binding | classified | Canonical scalar/point encodings and group operations agree with the byte-level curve backend. |
| `GAP-TRANSCRIPT-EXTERNALS` | external | axiomatized | external-binding | classified | Absorb operations, challenge bytes, and KDF output agree for the same ordered byte messages. |
| `GAP-PEDERSEN-H` | aeneas | axiomatized | external-binding | classified | H is the SHA3-512 hash-to-Ristretto of the compressed canonical generator and Pedersen::with computes x*G+r*H. |
| `GAP-SERDE-DERIVES` | scope | hand-modeled | scope-exclusion | classified | Serialization-only derived implementations are unreachable from every theorem-bearing verifier call graph. |
| `GAP-CHARON-CLONED` | charon | hand-modeled | pre-extraction-patch | classified | Replacing cloned() with map(|x| *x) preserves the sequence for the Copy element types used by the range proof. |
| `GAP-OPAQUE-ADT-CONSTRUCTION` | aeneas | hand-modeled | scope-include | classified | Option, Result, Range, and CompressedRistretto are translated transparently with their source field layout. |
| `GAP-OPTIONAL-SLICE-CLOSURES` | aeneas | hand-modeled | pending | open | The model must preserve None versus Some and the exact borrowed slice contents. |
| `GAP-EARLY-RETURN-LOOPS` | aeneas | hand-modeled | pending | open | The model must return the same first error or the same complete scalar sequence. |
| `GAP-RUST-LIBRARY-MODELS` | external | hand-modeled | external-binding | open | Iterator, slice, option/result, borrow, integer, and vector models preserve Rust's safe-library behavior. |
| `GAP-TRANSCRIPT-IMPLEMENTATION-DEPS` | external | axiomatized | external-binding | classified | These implementation details are hidden behind the single transcript/KDF sponge contract rather than exposed as independent axioms. |
| `GAP-RANGE-HANDMODELS` | aeneas | hand-modeled | pending | open | Each helper preserves success/error behavior, vector order, and scalar/point outputs of the corresponding Rust function. |
| `GAP-POD-CONSTANTS` | external | hand-modeled | external-binding | open | Each Lean natural equals the pinned Rust serialized-size constant. |
| `GAP-PROVER-RNG` | scope | hand-modeled | scope-overapproximation | open | No theorem-bearing verifier call graph reaches OsRng or proof construction. |
| `GAP-ARROW-CLOSURES` | aeneas | hand-modeled | pending | open | Every closure replacement preserves captured values, call order, and produced iterator sequence or constant. |
| `GAP-DISCRIMINANT-READS` | aeneas | hand-modeled | scope-include | open | Included enums preserve their Rust variants and payloads across every match and try operation. |
| `GAP-AENEAS-INTERNALS` | aeneas | hand-modeled | pending | open | Resolution must restore a typed translation without changing source-level results or errors. |
| `GAP-ELGAMAL-SCOPE-OVERREACH` | scope | hand-modeled | scope-overapproximation | open | Signer, seed phrase, JSON/key-file, Debug, and owner-side deserialization APIs are unreachable from the A1.3-A1.4 group-level statements and verifier call graphs. |
| `GAP-PEDERSEN-SCOPE-OVERREACH` | scope | hand-modeled | scope-overapproximation | open | Formatting and unrelated decoding bodies are unreachable from A1.1-A1.2. |
| `GAP-DERIVATION-HANDMODEL` | aeneas | hand-modeled | pending | open | The same signature bytes and derivation label produce identical encryption and authenticated-encryption keys. |
| `GAP-SIGMA-HANDMODELS` | aeneas | hand-modeled | pending | open | Parsing, transcript absorption, verifier equations, and error variants agree exactly with the corresponding pinned Rust functions. |

## Boundary rules

- The checkout named by `repos.lock` is pristine input. Pre-extraction patches are applied only in a detached derived worktree.
- Every source or generated-code patch maps to one ledger entry and records a behavioral contract and evidence.
- Every emitted external declaration must match exactly one classified ledger entry.
- Open entries block M0 acceptance. Differential evidence does not discharge a stated refinement theorem obligation.

## Trusted computing base

The proof TCB consists of the pinned Rust source plus open semantic patch claims, Charon/Aeneas translation, the classified curve and transcript interfaces, classified hand models, the Lean kernel and compiler assumptions. The differential runners and fixture controller are validation infrastructure: they increase confidence but are not proof premises.
