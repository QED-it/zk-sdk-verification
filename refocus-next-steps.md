# Next steps

## Background

The repo was refocused from the full Token-2022 Confidential Transfer path onto the zk-sdk
alone (commit `7ff845a`, branch `refocus-on-zksdk`).

**Scope of record: `docs/zk-sdk-scope.md`.** The base engagement proves *verifier correctness*
for `solana-program/zk-elgamal-proof`: each verifier accepts exactly when its documented
algebraic check holds. Cryptographic soundness, confidentiality, and Bulletproofs soundness are
named assumptions, not theorems. Milestones are strictly ordered M0 -> A1 (encryption and
transcript core, A1.1-A1.8) -> A2 (seven sigma verifiers, A2.1-A2.8) -> A3 (Bulletproofs range
proof, A3.1-A3.4). Soundness extractors (A4, A6) and confidentiality
(A5) are listed there as separately scoped work and are *not* in the base engagement.

**Parked, not deleted: `docs/ct/ct-token2022-scope.md`** (was `docs/full-proposal.md`) and
`docs/ct/ct-m0.md`. Track A detail is gone from the scope doc, replaced by a pointer to the zk-sdk
scope; Track B (B1-B3) and the join C are intact. The `token22-ct-paths` extraction scope, the
commented-out `token-2022` pin in `repos.lock`, and `patches/` are all still in the tree on
purpose. Do not extend them, do not delete them, and keep Token-2022 out of README.md and
CLAUDE.md - it is named in neither, by choice.

### Vital info

- **Theorem ids moved.** `scopes/ZkSdk.toml` and `docs/m0.md` were renumbered to
  the new scope. Ct-commitment and ct-ct equality swapped (A2.1 / A2.2), grouped validity split
  into A2.4 (2 handles) and A2.5 (3 handles), percentage-with-cap is A2.7, pubkey validity A2.8,
  and the range proof moved from A2.8 to A3.1-A3.4. Any pre-refocus reference to an A-number is
  suspect.
- **Track A no longer discharges soundness.** It discharges verifier correctness only. Anything
  saying otherwise predates the refocus.
- **Two axiomatized interfaces, not one.** `Spec/Curve.lean` (exists) and `Spec/Transcript.lean`
  (does not exist yet). The sha3 KDF sits behind the latter.
- **`auth_encryption.rs` and `discrete_log.rs` are excluded by scope**, unreachable from any
  `verify` call graph. A1.5 is `encryption::derivation` only; A1.4's round-trip is stated at the
  group-element level.
- **Nothing in A2/A3 extracts today.** 11 of `ZkSdk.toml`'s 12 targets are `no-lean` (Aeneas
  aborts on an uncaught OCaml exception; the 12th, `Transcript`, emits Lean only partially).
  Only the `Example` (which is the narrow Pedersen slice) builds end-to-end, and it is the worked
  example the README documents.
- **Naming convention: CT-only docs live in `docs/ct/` and keep a `ct-` filename prefix.** Anything
  that belongs to the parked Token-2022 CT track, and only to it, goes there -
  `docs/ct/ct-token2022-scope.md`, `docs/ct/ct-m0.md`. Everything directly under `docs/` is zk-sdk
  or shared. The prefix is kept even inside the folder so a path fragment alone still identifies the
  track. Apply this to any new parked-track file and when renaming an existing one. Non-doc assets
  (`docs/ct/milestone-flow.png`) live in the folder too and are CT-only by location; the prefix rule
  is for docs.
- Plain ASCII punctuation in all prose: `-` not an em dash, `->` not an arrow.

## Steps

1. ~~Rewrite `docs/m0.md` against the new scope.~~ **Done.** The CT delta is `docs/ct/ct-m0.md`;
   the `token-2022` pin is commented out in `repos.lock`. Left open inside `m0.md`: the gap
   inventory counts are marked *pending re-run* and must be filled from a zk-sdk-only
   `scripts/extract.py` run (total `[Error]` lines, external items, per-class counts).
2. **Write `Spec/Transcript.lean`.** Named by the scope as the second axiomatized interface (the
   merlin sponge plus the sha3 key derivation, modeled as a deterministic sponge). A1.5-A1.8 are
   stated relative to it, so it gates that half of A1.
3. **Write `Assumption.lean`** (M0 Step 4) against the new list: soundness of all sigma proofs
   and of Bulletproofs, HVZK for all proofs, ElGamal amount-hiding under DDH, Fiat-Shamir in the
   ROM. The old standalone "DL assumption" and "hashes as ideal sponges" entries are absorbed
   into `Spec/Curve.lean` and `Spec/Transcript.lean` - decide deliberately whether that
   absorption is right before freezing.
4. **Build the statement skeleton A1.1 -> A3.4.** 19 of 20 remain; A1.1 (Pedersen) is done in
   `libs/ZkSdk/Spec/Pedersen.lean`. This is the schedule long pole.
5. **Two differential-test harnesses.** M0 acceptance requires them passing *and* the guardrails
   demonstrated on seeded violations - a stronger bar than "CI is green". Curve vectors go
   against Fiat-Crypto and HACL*; transcript vectors against the running Rust. Include the
   negative cases (identity-point rejection).
6. **Harden CI (deferred by decision).** No-`sorry` and the reviewed axiom whitelist land once
   the skeleton and assumption surface stabilize. This deviates from the scope's M0 acceptance
   ("guardrails demonstrated on seeded violations"); reconcile at the Step-7 freeze.
7. **Finish reducing the pipeline.** The `token-2022` pin is commented out of `repos.lock`, so
   the default fetch is zk-sdk only and neither patch applies. Still open: `token22-ct-paths.toml`
   remains a live scope file that `--list-scopes` advertises and `extract.py` will run on
   request. Decide whether that is fine or whether it should move to a `parked/` directory.
8. **Unblock the 12 `no-lean` zk-sdk targets.** Every A2/A3 target dies in Aeneas. The two
   root-caused upstream bugs in `docs/issues/` are still unfiled, and the range proof needs its
   validated `.cloned()` workaround agreed with Solana as an upstream refactor.
9. ~~Decide repo identity.~~ **Done: `zk-sdk-verification`.** The Lean package
   (`lakefile.toml`), the opam switch and its pinned opam repository
   (`scripts/setup-toolchain.sh`, `scripts/extract.py`), and the default extraction work dir
   all carry it now. Left open, both by hand: renaming the GitHub repo and the local checkout
   directory, which still read `ct-verification`.
