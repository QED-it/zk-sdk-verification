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
scope; Track B (B1-B3) and the join C are intact. Kept on purpose: the commented-out `token-2022`
pin in `repos.lock` and `patches/` - do not extend or delete them. The `token22-ct-paths` scope was
dropped deliberately (`6e28294`) and survives on `master`. Keep Token-2022 out of README.md and
CLAUDE.md - it is named in neither, by choice.

### Vital info

- **Theorem ids moved.** `scopes/ZkSdk.toml` and `docs/m0.md` were renumbered to
  the new scope. Ct-commitment and ct-ct equality swapped (A2.1 / A2.2), grouped validity split
  into A2.4 (2 handles) and A2.5 (3 handles), percentage-with-cap is A2.7, pubkey validity A2.8,
  and the range proof moved from A2.8 to A3.1-A3.4. Any pre-refocus reference to an A-number is
  suspect.
- **Track A no longer discharges soundness.** It discharges verifier correctness only. Anything
  saying otherwise predates the refocus.
- **Two axiomatized interfaces, not one.** `Spec/Curve.lean` and `Spec/Transcript.lean`, both
  first cuts. The sha3 KDF sits behind the latter.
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

The verification work itself is tracked in `docs/m0.md` - its steps, risks and progress. What is
left here is the refocus itself:

1. **Rename the GitHub repo and the local checkout** to `zk-sdk-verification`, by hand. Every
   in-repo name already carries it; these two still read `ct-verification`.
