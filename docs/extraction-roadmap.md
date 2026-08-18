# Extraction work tracker

Use this document to move one extraction target at a time from “Rust reaches Charon” to
“generated Lean independently matches Rust.” It is the operational companion to the diagrams in
[`extraction-infra.md`](extraction-infra.md).

Canonical data stays in its machine-readable source:

- `verification/scopes/*.toml` says what is extracted.
- `verification/gaps.toml` classifies every gap and trust decision.
- `patches/extraction/manifest.toml` records every source/generated transformation.
- Each run's `summary.tsv`, `GAPS.md`, logs, and `run-manifest.json` are the evidence.

This file tracks work order, current position, and downstream updates. Update it when a task moves
state; do not copy raw logs into it.

## What to do next

The next objective is **EX-01: extract an executable Pedersen commitment function**.

The existing narrow Pedersen scope is clean only because it extracts two types. Its `Funs.lean`
is empty. The immediate experiment is to find the smallest `start_from` set that reaches the
commitment operation and its required types without pulling in formatting, serde, or unrelated
decoding code.

```sh
python3 scripts/extract.py \
  --scope zksdk-pedersen \
  --only SolanaZkSdk \
  extractions
```

Success for this step is deliberately small: `Funs.lean` contains the commitment entry point and
the run identifies the next single blocker. It does not require solving all curve externals in the
same change.

## How to work an extraction issue

Repeat this loop for one target and one blocker:

1. **Baseline.** Run only the target and save its `summary.tsv`, `GAPS.md`, and relevant tool log.
2. **Name the first failure.** Choose the earliest failure that prevents the required function
   from appearing. Do not work from the total error count.
3. **Reduce it.** Narrow `start_from` or make a minimal translator reproducer until the failure has
   one understood cause.
4. **Choose one treatment.** Use the decision table below. Do not turn a translator failure into
   an axiom merely to obtain Lean output.
5. **Record the treatment.** Update the scope, gap ledger, or patch manifest before relying on it.
6. **Rerun the same target.** Record the new first failure and confirm that no required body
   disappeared.
7. **Advance its state.** Update the target board only when the exit condition is demonstrated.
8. **Update consumers.** Use the downstream matrix whenever generated types, functions, or
   externals change.

### Treatment decision

| Cause | Treatment | Required evidence |
| --- | --- | --- |
| Unrelated code is reachable | Narrow `start_from` or exclude a demonstrably unreachable item | Theorem-bearing reachability explanation |
| Ordinary safe Rust crashes Aeneas | Minimized reproducer and preferably an upstream Aeneas fix | Clean translation on the pinned toolchain |
| Aeneas lacks a refactorable Rust shape | Small pre-extraction patch in the derived tree | Semantic claim plus pristine/patched Rust comparison |
| Genuine curve/transcript boundary | Explicit Lean external interface | Reviewed contract plus independent vectors/implementation |
| Required body still cannot be translated | Hand model only with a named refinement obligation | Rust/Lean differential cases and eventual refinement proof |
| Standard-library operation is external | Reuse or extend an Aeneas library model | Tests of the reusable model; no ad hoc per-target axiom |

## Target state ladder

Each target advances through these states. Do not call a target “clean” before state 4 or
“differentially tested” before state 6.

| State | Meaning | Exit signal |
| ---: | --- | --- |
| 0 | Scope defined | Target appears in the scope and theorem mapping |
| 1 | LLBC available | Charon succeeds with no errors |
| 2 | Lean emitted | Aeneas writes the expected modules, even if incomplete |
| 3 | Translation clean | Aeneas has no errors/crash, dropped required bodies, or `sorry` |
| 4 | Boundary closed | Every external is intentional, uniquely classified, and concretely bound |
| 5 | Lean executable | The theorem-bearing entry point runs in Lean without Rust delegation |
| 6 | Differential match | Original Rust, patched Rust, and Lean agree on positive and negative cases |
| 7 | Refinement-ready | Generated function is connected to an independent spec/theorem obligation |

## Current target board

Baseline: pinned full run from 2026-08-17. Charon succeeds for every target after the registered
range `.cloned()` patch. Aeneas reports 227 errors in total. Ten targets emit no Lean; transcript
and range emit incomplete stubs.

| Target | State | Current first useful problem | Next move | Work item |
| --- | ---: | --- | --- | --- |
| Narrow `SolanaZkSdk` Pedersen | 3 for types; no function | `Funs.lean` is empty | Reach exact commitment operation | **EX-01 — next** |
| `ZksdkPedersen` | 1 | Module scope reaches formatting/decoding and `H` closure | Replace module scope with exact operations | EX-01/EX-02 |
| `ZksdkTranscript` | 2 | 14 `sorry`; external lookup and type mismatches | Resolve one domain-separator/body path | EX-04 |
| `ZksdkZeroCiphertext` | 1 | Optional-slice closure, discriminants, Aeneas crash | Reuse shared parser fix, then narrow verifier | EX-06 |
| Other six sigma targets | 1 | Same shared helpers plus target verifier bodies | Follow the zero-ciphertext pattern | EX-07 |
| `ZksdkElgamal` | 1 | Owner/file/signer APIs dominate the call graph | Select exact group operations | EX-08 |
| `ZksdkDerivation` | 1 | Dynamic trait input and missing derivation body | Design narrow byte-level adapter/model | EX-09 |
| `ZksdkRangeProof` | 2 | 9 `sorry`, 12 dropped bodies, 185 externals | Remove prover paths, then fix `verification_scalars` | EX-10 |

The raw per-target counts remain in the latest extraction report; this table records only the next
actionable boundary.

## Work queue

### Completed foundation

- [x] **EX-00A — immutable inputs:** exact source/tool pins and pristine-checkout validation.
- [x] **EX-00B — derived patches:** manifest-driven pre/post-extraction transformations and
  provenance hashes.
- [x] **EX-00C — reproducibility:** committed narrow generated files and a local byte-for-byte
  drift checker.
- [x] **EX-00D — gap accounting:** canonical ledger, generated trust report, and observed-gap
  validation.
- [x] **EX-00E — harness skeleton:** versioned JSONL cases, Rust oracle, and Lean boundary adapter.

### CI follow-up

- [ ] **EX-00F — restore fast extraction drift checking in CI.** The first implementation built
  Charon's eight-platform MIR sysroots from scratch on every hosted runner; it exhausted the
  runner disk at full parallelism and remained in the translator build for more than 25 minutes
  with constrained parallelism. Until this item closes, the required local/release check is:

  ```sh
  python3 scripts/extract.py --scope zksdk-pedersen --strict --check --no-publish /tmp/ct-extraction
  python3 verification/tooling/trust_boundary.py /tmp/ct-extraction/zksdk-pedersen
  ```

  - [ ] Cache or publish pinned Charon/Aeneas binaries keyed by `repos.lock` and toolchain inputs.
  - [ ] Verify downloaded tools against recorded revisions/checksums.
  - [ ] Run the existing byte-for-byte extraction and trust-boundary checks using those tools.
  - [ ] Make the job required only after a cold-cache run is reliable and acceptably fast.

### Pedersen vertical slice

- [ ] **EX-01 — emit the commitment function.**
  - [ ] Identify the exact Rust commitment entry point required by A1.1.
  - [ ] Make `start_from` reach that function and the two existing types.
  - [ ] Keep formatting, serde, and unrelated byte decoding out of the target.
  - [ ] Confirm `Funs.lean` contains the entry point; record the new first blocker.
  - Gaps: `GAP-PEDERSEN-SCOPE-OVERREACH`, `GAP-SERDE-DERIVES`.

- [ ] **EX-02 — close the Pedersen external boundary.**
  - [ ] Bind `H` and the required scalar/point operations through the curve interface.
  - [ ] Ensure no accidental core/alloc or formatting axioms remain.
  - [ ] Build the generated function with no `sorry`.
  - Gaps: `GAP-PEDERSEN-H`, `GAP-CURVE-EXTERNALS`, `GAP-RUST-LIBRARY-MODELS`.

- [ ] **EX-03 — make the first real Rust/Lean comparison.**
  - [ ] Add `model.pedersen_with` to the protocol and Rust oracle.
  - [ ] Make `Differential/Main.lean` call the generated Lean function directly.
  - [ ] Compare fixed, boundary, random, invalid-encoding, and error cases.
  - [ ] State the refinement obligation to `CT.Pedersen.commit`.

### Shared transcript and parsing

- [ ] **EX-04 — clean transcript extraction.** Resolve one method at a time: domain separators,
  append operations, identity rejection, challenge bytes, and wide scalar reduction. Remove all
  14 `sorry`s and nine dropped methods before advancing the target beyond state 2.
  - Gaps: `GAP-TRANSCRIPT-EXTERNALS`, `GAP-TRANSCRIPT-IMPLEMENTATION-DEPS`,
    `GAP-AENEAS-INTERNALS`.

- [ ] **EX-05 — clean shared optional-slice parsers.** Translate or equivalently refactor
  `canonical_scalar_from_optional_slice` and `ristretto_point_from_optional_slice`, preserving
  `None`, `Some`, slice contents, invalid encodings, and error results.
  - Gaps: `GAP-OPTIONAL-SLICE-CLOSURES`, `GAP-ARROW-CLOSURES`,
    `GAP-DISCRIMINANT-READS`.

### Verifier targets

- [ ] **EX-06 — zero-ciphertext pilot.** Narrow to `from_bytes`, transcript binding, and `verify`;
  remove Aeneas type/discriminant failures; add a direct Lean `model.*` handler and negative cases.
- [ ] **EX-07 — remaining sigma family.** Apply the established pattern independently to
  pubkey-validity, both equality proofs, percentage-with-cap, grouped validity, and batched grouped
  validity. Each target must reach state 6 on its own corpus.
- [ ] **EX-08 — ElGamal.** Remove owner/file/signer/seed APIs from reachability, extract the scoped
  group operations, and explicitly resolve how the opaque discrete-log table relates to A1.4.
- [ ] **EX-09 — derivation.** Replace or model the dynamic-trait input at a narrow byte boundary;
  compare identical signature bytes, labels, outputs, malformed inputs, and domain separation.
- [ ] **EX-10 — range proof.** Remove prover-only construction/RNG paths, fix
  `verification_scalars`, close helper/POD/library models, make all A3 entry points executable, and
  add direct Lean differential handlers. Range stays last because it depends on the shared curve,
  transcript, parsing, collection, and error models.

## Shared blocker board

`verification/gaps.toml` is authoritative for status and contracts. This view records the next
experiment for open cross-target gaps.

| Gap | Affects | Next experiment | Close when |
| --- | --- | --- | --- |
| `GAP-PEDERSEN-SCOPE-OVERREACH` | Pedersen | Exact function-level `start_from` | No formatting/unrelated decoding in LLBC |
| `GAP-ELGAMAL-SCOPE-OVERREACH` | ElGamal | Exact group-operation entry points | Owner/file/signer APIs disappear |
| `GAP-PROVER-RNG` | Range | Start from verifier entry points only | No `OsRng` or prover construction is reachable |
| `GAP-OPTIONAL-SLICE-CLOSURES` | Sigma | Isolate one helper and test explicit-control-flow rewrite | Both helpers are executable and equivalent |
| `GAP-ARROW-CLOSURES` | Most targets | Classify remaining closures after scope narrowing | Every reachable closure is translated or reviewed |
| `GAP-DISCRIMINANT-READS` | Most targets | Include the first required enum transparently | All required variant matches translate |
| `GAP-AENEAS-INTERNALS` | Most targets | Split each crash signature into a minimal reproducer | No internal exception/type/abstraction failure remains |
| `GAP-RUST-LIBRARY-MODELS` | Most targets, especially range | Inventory again after narrowing | Only reviewed reusable library models remain |
| `GAP-DERIVATION-HANDMODEL` | Derivation | Define the smallest byte-oriented boundary | Generated/refinement-proven Lean matches Rust |
| `GAP-SIGMA-HANDMODELS` | Sigma | Complete zero-ciphertext as the pattern | Every scoped verifier reaches state 6 |
| `GAP-EARLY-RETURN-LOOPS` | Range | Isolate `verification_scalars` | First error and successful scalar sequence match |
| `GAP-RANGE-HANDMODELS` | Range | Walk verifier call graph after shared fixes | Every reachable helper is generated/refinement-proven |
| `GAP-POD-CONSTANTS` | Range | Compare constants with pinned Rust layouts | Lean values are computed or proved equal |

## Downstream update matrix

Use this whenever an extraction change succeeds. It tracks the places outside the extractor that
can become stale.

| Extraction event | Update or review |
| --- | --- |
| Scope or entry point changes | `verification/scopes/*.toml`; theorem mapping; target row and work item here |
| A source transformation is introduced | `patches/extraction/manifest.toml`; patch file; matching `verification/gaps.toml` entry; pristine/patched Rust cases |
| Generated module contents change | Committed `verification/SolanaZkSdk/*.lean` or configured `verification/Generated/<Target>` destination; root imports in `SolanaZkSdk.lean` |
| External template changes | `TypesExternal.lean`/future `FunsExternal.lean`; `CtVerification/Spec/Curve.lean` or future `Spec/Transcript.lean`; `Bridge.lean`; gap ledger |
| Extracted types change | Bridge equalities, serializers used by differential handlers, and all affected specifications |
| First executable function appears | `Differential/Main.lean`; `differential/protocol.md`; Rust oracle; JSONL fixtures; generated-case controller |
| A `model.*` operation is added | Confirm the Lean path calls `SolanaZkSdk.Funs` directly; add positive, negative, boundary, and error cases; update CI command/corpus if needed |
| A target becomes clean | Commit generated files; add/check its `dest`; import/build the module; extend the local re-extraction check and, after EX-00F, CI toward that target |
| A gap changes status | `verification/gaps.toml`; evidence identifiers; regenerate `docs/trust-boundary.md`; update the shared blocker board |
| A refinement obligation becomes expressible | Relevant `CtVerification/Spec/*.lean`; bridge/refinement theorem; eventual axiom whitelist |
| Every target reaches state 6 | Make full-scope extraction/differential checks required in CI; retire any misleading boundary-only comparison claims |

## Current differential limitation

For each `boundary.*` case, `differential/run.py` calls the pristine Rust oracle. It then invokes
`ct-differential`, whose `Differential/Main.lean` calls that same Rust oracle again. Comparing
those two results checks transport and JSON handling, not Lean semantics. The separate
pristine-versus-patched Rust comparison is meaningful.

EX-03 is the point where this changes: a `model.pedersen_with` handler must invoke generated Lean
in `SolanaZkSdk.Funs` without calling Rust. The controller can then compare a Rust-computed result
with an independently Lean-computed result.

## Checklist before marking a work item done

- [ ] The target's state increased, or one named first blocker was removed and the next recorded.
- [ ] Required Rust functions remain reachable; nothing disappeared merely to make the run green.
- [ ] New scope decisions, patches, externals, and hand models are recorded in their canonical files.
- [ ] Charon/Aeneas results and before/after evidence are attached to the change.
- [ ] Generated files build and contain no executable `sorry` or `native_decide`.
- [ ] Every external is uniquely classified and concretely bound.
- [ ] Relevant pristine/patched and Rust/Lean cases pass at the level the target has reached.
- [ ] Every applicable row in the downstream update matrix has been handled.
- [ ] The target board, work queue, and shared blocker board reflect the new first problem.
