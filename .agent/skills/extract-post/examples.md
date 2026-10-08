# Examples

## `replay`: `new_zk_elgamal_transcript`

Rust, after `transcript-dom-sep.patch` (upstream calls `append_message(b"dom-sep", label)`):

```rust
fn new_zk_elgamal_transcript(label: &'static [u8]) -> Transcript {
    let mut transcript = Transcript::new(TRANSCRIPT_DOMAIN);
    append_dom_sep(&mut transcript, label);
    transcript
}
```

Aeneas: "The pushed variables and their values do not have the same type" while binding the
`&'static [u8]` parameter; the whole function is `sorry`.

Why post: the `'static` is in the trait's public signature, and merlin needs it in the body.
Dropping it changes a public signature (extract-pre, "Too strong" 3). Contrast the nine domain
separators: there the `'static` was only a literal inside the body, and a pre-patch moved it
into opaque in-crate helpers (`patches/pre/zk-elgamal-proof/transcript-dom-sep.patch`).

Then post-patch: call `merlin.transcript.Transcript.new`, then the helper's binding
`_root_.transcript.append_dom_sep` with `label` (`_root_`: the local `transcript` shadows the
module). That is `replay` only if the calls are exactly those.
`ok (ZkSdk.Transcript.new ...)` written against the interface is `hand-model`; do not do that
unless the user approved it.

Heading (the record; slogans are not enough). `Gap:` is the function as the Aeneas log
prints it - copy it, do not retype it: `gap_report` matches that exact string to move the
function from `dropped` to `patched by`, and a near-miss is silent.

```
Gap: solana_zk_sdk::transcript::{impl solana_zk_sdk::transcript::TranscriptProtocol for merlin::transcript::Transcript}::new_zk_elgamal_transcript
Error: "The pushed variables and their values do not have the same type" while Aeneas
  binds the `label: &'static [u8]` parameter (llbc/Contexts.ml:322, Translate.ml:298).
Class: replay
Observable change: none
Ops: New(TRANSCRIPT_DOMAIN), AppendDomSep(label), Return(updated transcript)
Why not the other side: the `'static` label is in the trait's public signature, and merlin
  needs it in the body. A Rust rewrite would need to change that signature or reimplement
  merlin, both forbidden by extract-pre.
Tests: scripts/check_post_patches.py (CI): Ops has no byte literal to encode. Built:
  Transcript syncs as `partial`, so CI's `lake build` compiles the def and trait field; no
  sorryAx. Rust test and refinement lemma: docs/m0.md Step 8.
Upstreamable: no
Axioms: unchanged (opaque Transcript, Transcript.new, append_dom_sep)
```

Bound by the committed `libs/ZkSdk/Model/Transcript/FunsExternal.lean` (`Transcript.new`, and `append_dom_sep` as its one-line Rust body over `append_message` -> `absorb`). That fill is not a post-patch.

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse.
