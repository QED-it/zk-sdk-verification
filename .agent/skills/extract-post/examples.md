# Examples

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse. (Since filled, not post-patched: opaque by scope for its `&'static` label, in `libs/ZkSdk/Model/Transcript/FunsExternal.lean`. The same rules hold for the fill.)
