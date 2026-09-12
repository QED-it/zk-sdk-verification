# CT M0 delta - Token-2022 confidential transfer

**Parked.** The scope of record is `docs/zk-sdk-scope.md`, which covers zk-sdk only. This file
preserves what M0 looked like while the Token-2022 CT path was in scope, so the work is
recoverable rather than lost.

Read `docs/m0.md` first. The pipeline, the two axiomatized interfaces, `Assumption.lean`, the
statement skeleton, and the CI guardrails are shared and are not repeated here - this is the
delta only. The engagement scope for this track is `docs/ct/ct-token2022-scope.md`.

---

## Delta to Step 1 - the second repo pin

`solana-program/token-2022`: the `confidential_transfer`, `confidential_transfer_fee`, and
`confidential_mint_burn` extensions, proof extraction, and the named extension interactions.

**Restoring it.** Nothing for this track is left in the working tree - the repo keeps no CT or
Token-2022 trace outside this folder. Everything below is recoverable from git history; it was
last present at `c97af7f`, and survives on `master`.

1. The `repos.lock` entry:
   `token-2022  https://github.com/solana-program/token-2022  2ef15740f0d41622f9a06a7446ba0cb10a5e2ba3`
2. The two patches: `git show c97af7f:patches/token-2022.patch`, likewise
   `patches/spl-pod-0.7.3.patch`. The layout has since moved: pre-extraction patches live in
   `patches/pre/<repo>/`, so restore them as `patches/pre/token-2022/token-2022.patch` and
   `patches/pre/spl-pod-0.7.3/spl-pod-0.7.3.patch`.
3. `scripts/fetch-repos.sh`'s `spl-pod` block, gated on token-2022 being fetched: it downloads
   the crates.io tarball for `spl-pod` 0.7.3, checks it against sha256
   `2f9c6e142cdf1e7e77f480053ec9f0ce989890768ddf91f619b50f39d1b456f5`, unpacks it into
   `vendor/patched/spl-pod-0.7.3/` and applies the patch there. That helper needs `sha256()`,
   which is still in the script.

**Host-build fixes** (the two patches above, applied by `fetch-repos.sh` right after
checkout; all metadata-level, no verified source changes):

1. `spl-pod` is patched to a copy whose unused zk-sdk 4.0.0 dependency (backing only
   `OptionalNonZeroElGamalPubkey`, which nothing in the graph uses) is swapped to the
   release-pinned `solana-zk-sdk-pod`, so exactly one zk-sdk lineage exists anywhere.
2. `cdylib` is dropped from the program crate's `[lib]`; its host dylib cannot link, and the
   rlib Charon reads is unchanged.
3. The `token-2022` patch adds a `[patch.crates-io]` block to `vendor/token-2022/Cargo.toml`
   redirecting `solana-zk-sdk`, `solana-zk-sdk-pod`, and `solana-zk-elgamal-proof-interface` to
   the vendored `zk-elgamal-proof` checkout, so both tracks extract the same source. Re-applied
   after any re-fetch; the blocked `program` crate's transitive registry zk-sdk 4.0.0/5.0.1 are
   semver-incompatible and unaffected. The pin-equivalence argument behind it is in `docs/m0.md`.

The three per-extension `process_instruction` dispatchers overflow Charon's stack even at 64MB
(upstream bug; minimized repro `--start-from <module>::processor::process_instruction`). They are
thin match dispatch, excluded in `token22-ct-paths.toml`, to be specified directly rather than
extracted. Result: an 82M llbc covering all three CT extensions.

Freeze-agenda items: upstream the spl-pod swap; file the Charon stack-overflow bug.

## Delta to Step 5 - the skeleton

B1.1 -> B3.7 plus the C end-to-end theorem, on top of the zk-sdk A1.1 -> A3.4.

## Extraction targets (`token22-ct-paths.toml`)

Per crate, unlike the zk-sdk scope's per-verifier split.

| Target | crate / `start_from` | Proves | llbc | Verdict |
| --- | --- | --- | --- | --- |
| `ProofExtraction` | `confidential/proof-extraction` | B1.1-B1.7 | 2.9M | stub, 6 `sorry` |
| `CiphertextArithmetic` | `confidential/ciphertext-arithmetic` | feeds B2 | 0.9M | clean |
| `Token2022Program` | `program::extension::confidential_transfer{,_fee,_mint_burn}` | B2, B3 | 82.2M | no-lean |
| `ProofGeneration` | `confidential/proof-generation` | - | - | out-of-scope |

## Gap classes specific to this track

From the combined 2026-08-13 run, which recorded 40 `[Error]` lines and 12 external items for
this scope:

- **External boundary (axiomatize), the ABI / runtime layer:**
  `bytemuck::{bytes_of,try_from_bytes}`, `next_account_info`, `get_instruction_relative`,
  sysvar / program ids, `ProofInstruction::proof_data`.
- **Aeneas language-feature gaps:** `dyn Trait` ("dynamic trait types", "unsized cast between
  dynamic traits") and the proof-generation closures.

## Risks

1. **B1 extraction is blocked at exactly its target functions.** 6 of 88 functions in
   `proof-extraction` fail with an Aeneas internal error ("6 errors, including 2 unique") - the
   four `{Transfer,TransferWithFee,Mint,Burn}ProofContext::verify_and_extract` bodies,
   `instruction::verify_and_extract_context`, and one `instruction` impl method, i.e. precisely
   B1.1-B1.7's subjects. Hand-modeling them would verify a model instead of the code, so the
   resolution must be an Aeneas fix or a semantics-preserving upstream refactor agreed with
   Solana - an external dependency. Needs a named owner and a fallback at the freeze.
   Translating clean today: `ciphertext-arithmetic`, the whole crate.
2. **Upstream debts behind the B2/B3 extraction path** (the path itself proven 2026-07-19).
   `Token2022Program` extracts through Charon (82M llbc), but on two debts to keep honest at the
   freeze: (a) the three excluded `process_instruction` dispatchers are specified directly
   instead of extracted, so their fidelity to the code is argued rather than machine-checked
   until the Charon stack-overflow bug is fixed; (b) the patched `spl-pod` copy diverges from the
   published crate until Solana ships the same swap - re-validate the 2-line diff on every
   re-pin.
