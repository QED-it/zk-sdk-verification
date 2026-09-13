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

Heading (the record; slogans are not enough):

```
Gap: solana_zk_sdk::transcript::{TranscriptProtocol for merlin::Transcript}::pubkey_proof_domain_separator
Error: "The input arguments don't have the proper type" at merlin::Transcript::append_message
  (arg 1: &'_ [u8] vs target &'static [u8]; InterpStatements.ml:1572)
Side: post
Class: replay
Observable change: none
Ops: Append("dom-sep", "pubkey-proof")
Why not the other side: merlin's label parameter is &'static [u8], and 'static survives
  Aeneas region erasure, so no caller-side region can ever match it. Binding the literals
  to a fn-local `const: &[u8]` (mirroring TRANSCRIPT_DOMAIN, which does translate) and to a
  `static: &[u8]` both still produce &'_ at the call site. The only remaining Rust moves are
  patching merlin or reimplementing it in-crate, both forbidden.
Tests: cargo test --locked in zk-sdk (N passed, 0 failed)
  new: transcript_pubkey_sep_ops - pins Append("dom-sep", "pubkey-proof") as the only
    op this wrapper performs. No branches and no failure mode, so no negative case.
  mutation: changed the Lean body's label to b"dom-sep2". Caught by eye against the
    test above, NOT automatically: the body bottoms out in opaque
    merlin::Transcript::append_message, so it is not computable and no Lean #guard
    can bind it. The reference vector is the record; the check is a reader's.
Upstreamable: no
Axioms: unchanged (opaque merlin::Transcript::append_message)
```

Needs committed `libs/ZkSdk/Transcript/FunsExternal.lean` binding `append_message` to `absorb` (same pattern as `libs/Example/PedersenSlice/FunsExternal.lean`). That fill is not a post-patch.

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse.
