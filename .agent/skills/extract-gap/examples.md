# Examples

## Pre / `equiv-rewrite`: `cloned`

`patches/pre/zk-elgamal-proof/range-proof-cloned.patch`

Reachable `.cloned()` broke Charon `Iterator` clauses. `.map(|x| *x)` is the same on `Copy` items. Four call sites, no API change, crate tests green, upstreamable. That is a pre-patch. Do not hand-model `RangeProof::verify` for this.

## Post / `replay`: `pubkey_proof_domain_separator`

Rust:

```rust
fn pubkey_proof_domain_separator(&mut self) {
    self.append_message(b"dom-sep", b"pubkey-proof")
}
```

Aeneas: type mismatch at opaque `merlin::Transcript::append_message`; named def with `sorry`.

Rust tries first: bind `b"dom-sep"` / `b"pubkey-proof"` to locals or `const`s (one or two). If the opaque signature still mismatches, stop. Do not reimplement merlin.

Then post-patch: call `merlin.transcript.Transcript.append_message` with those two slices. That is `replay` only if the slices are exactly those literals. `ok (ZkSdk.Transcript.pubkeySep self)` is `hand-model`; do not do that unless the user approved it.

Heading:

```
Gap: pubkey_proof_domain_separator
Error: Aeneas type mismatch at merlin::append_message
Side: post
Class: replay
Observable change: none
Ops: Append("dom-sep", "pubkey-proof")
Why not the other side: naming/binding still opaque-boundary typing
Tests: cargo test --locked in zk-sdk (N passed, 0 failed)
Upstreamable: no
Axioms: unchanged (FunsExternal append_message)
```

Needs committed `libs/ZkSdk/Transcript/FunsExternal.lean` binding `append_message` to `absorb` (same pattern as `libs/Example/PedersenSlice/FunsExternal.lean`). That fill is not a post-patch.

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse.
