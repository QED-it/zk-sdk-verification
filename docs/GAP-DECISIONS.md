# Translation-gap decision register

Human-reviewed companion to the generated [`GAPS.md`](GAPS.md). The generated
report records what the pinned extraction run observed; this file records what we
propose to do about the resulting semantic boundaries.

This is a **provisional baseline**, not the M0 freeze. An error class may have many
occurrences but represent one root cause. Conversely, a single external template may
need several semantic obligations. Final completeness means every residual in-scope
external item maps to an accepted decision here.

## Decision fields

- **Resolution:** `axiomatize`, `hand-model`, `fix/translate`, `out-of-scope`, or
  `unresolved`. Fixing translation removes the item from the final gap set; every
  residual in-scope gap must ultimately be axiomatized or hand-modelled.
- **Status:** `observed`, `proposed`, `accepted`, or `validated`. Only Solana review
  can move a proposed resolution to accepted; evidence moves it to validated.
- **Evidence obligation:** differential/reference testing for an axiom, or a
  refinement argument/proof back to pinned Rust for a hand model.

## Initial decisions

| ID | Boundary or gap | Affected surface | Resolution | Status | Evidence obligation |
| --- | --- | --- | --- | --- | --- |
| GAP-CURVE-001 | Ristretto scalar/point arithmetic and generators | dalek types/operations, `IsIdentity`, Solana Ristretto host operations | `axiomatize` | proposed | Differential tests against pinned dalek plus independent vectors; cover every exposed operation |
| GAP-BRIDGE-001 | Dalek point/scalar type identification | `TypesExternal.lean`, `Bridge.lean` | `hand-model` | proposed | Keep reduction checks; state and discharge refinement obligations as behavioral externals are added |
| GAP-TRANSCRIPT-001 | Merlin transcript, hash, and `subtle` boundary | transcript target's 12 chosen externals | `unresolved` | observed | Decide the smallest semantic interface before choosing tests or refinement |
| GAP-ABI-001 | Byte/pod decoding and proof-data access | `bytemuck`, pod types, `ProofInstruction::proof_data` | `unresolved` | observed | Establish whether executable Lean models can be related to exact Rust encodings |
| GAP-RUNTIME-001 | Account/sysvar/program-id host functions | proof-extraction runtime externals | `unresolved` | observed | Specify only the runtime properties consumed by B1-B3; validate against Solana semantics |
| GAP-RUSTLIB-001 | `core`/`alloc` iterator, option, result, `Rc`, and `RefCell` externals | proof-extraction and ciphertext arithmetic | `fix/translate` | proposed | Prefer supported Aeneas models or upstream fixes; re-run to show the externals disappear |
| GAP-B1-001 | Missing bodies for proof-context extraction | B1.1-B1.7 target functions | `fix/translate` | proposed | Aeneas fix or reviewed semantics-preserving Rust refactor; re-run must emit the exact bodies |
| GAP-RANGE-001 | Charon `.cloned()` trait-clause mismatch | A2.8 range target | `fix/translate` | proposed | Upstream fix/refactor plus extraction regression demonstrating zero Charon type errors |
| GAP-RANGE-002 | Early returns in `verification_scalars` | A2.8 verification path | `unresolved` | observed | Compare translator fix/refactor with a hand model and refinement obligation |
| GAP-DISPATCH-001 | Excluded CT `process_instruction` dispatchers | B2/B3 program entry points | `unresolved` | observed | Restore extraction after the Charon recursion fix, or hand-model and prove correspondence to each match arm |

## Known incompleteness

- Twelve targets currently emit no Lean, so their eventual external surface is not
  observable yet.
- The 39 unclassified external items in `GAPS.md` have not all been mapped to a
  decision above.
- No proposed decision is accepted or validated yet.
- Repeated translator diagnostics remain raw evidence until root-cause analysis
  shows whether they are primary gaps or cascades.

## Freeze criteria

1. Every scoped theorem maps to an emitted source item with a body, or to an accepted
   hand model with an explicit refinement obligation.
2. Every residual external item maps to exactly one accepted semantic decision.
3. Every axiomatized decision names its differential/reference test suite; every
   hand model names its refinement artifact.
4. `verification/scope.toml`, this register, and the TCB are reviewed together and
   frozen with Solana.
