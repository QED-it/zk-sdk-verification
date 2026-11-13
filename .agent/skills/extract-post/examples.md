# Examples

## Totality: `validate_and_append_point`

Identity check, then absorb, else `TranscriptError::ValidationError` and no absorb. Aeneas encodes `&mut self` + `Result<(), E>` as `(Result Unit TranscriptError) × State`. A post-patch that uses `fail assertionFailure` or `Option` is `totality` and must say so. Dropping the identity check is `weaken`; refuse. (Now a fill in `libs/ZkSdk/Model/Transcript/FunsExternal.lean`, not a post-patch; the same rules hold.)
