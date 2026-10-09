# Examples

## `replay`: `pubkey_proof_domain_separator`

Rust:

```rust
fn pubkey_proof_domain_separator(&mut self) {
    self.append_message(b"dom-sep", b"pubkey-proof")
}
```

Aeneas: type mismatch at opaque `merlin::Transcript::append_message`; named def with `sorry`.

Rust tries first: bind `b"dom-sep"` / `b"pubkey-proof"` to locals or `const`s (one or two). If the opaque signature still mismatches, stop. Do not reimplement merlin.

Then post-patch: call `merlin.transcript.Transcript.append_message` with those two slices. That is `replay` only if the slices are exactly those literals. `ok (ZkSdk.Transcript.pubkeySep self)` is `hand-model`; do not do that unless the user approved it.

Heading (the record; slogans are not enough). `Gap:` is the function as the Aeneas log
prints it - copy it, do not retype it: `gap_report` matches that exact string to move the
function from `dropped` to `patched by`, and a near-miss is silent.

```
Gap: solana_zk_sdk::transcript::{impl solana_zk_sdk::transcript::TranscriptProtocol for merlin::transcript::Transcript}::pubkey_proof_domain_separator
Error: "The input arguments don't have the proper type" at merlin::Transcript::append_message
  (arg 1: &'_ [u8] vs target &'static [u8]; InterpStatements.ml:1572)
Class: replay
Observable change: none
Ops: Append("dom-sep", "pubkey-proof")
Why not the other side: merlin's label parameter is &'static [u8], and 'static survives
  Aeneas region erasure, so no caller-side region can ever match it. Binding the literals
  to a fn-local `const: &[u8]` (mirroring TRANSCRIPT_DOMAIN, which does translate) and to a
  `static: &[u8]` both still produce &'_ at the call site. The only remaining Rust moves are
  patching merlin or reimplementing it in-crate, both forbidden.
Tests: scripts/check_post_patches.py (CI): the Lean literals encode the Ops line. Built:
  Transcript syncs as `partial`, so CI's `lake build` compiles the patched def. Rust test
  and refinement lemma: docs/m0.md Step 8.
Upstreamable: no
Axioms: unchanged (opaque merlin::Transcript::append_message)
```

Bound by the committed `libs/ZkSdk/Model/Transcript/FunsExternal.lean` (`append_message` -> `absorb`). That fill is not a post-patch.

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse. (Since filled, not post-patched: opaque by scope for its `&'static` label, in `libs/ZkSdk/Model/Transcript/FunsExternal.lean`. The same rules hold for the fill.)
