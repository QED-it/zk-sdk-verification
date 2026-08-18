# Differential protocol v1

Each input line is a JSON object with `v = 1`, a stable `id`, an `op`, and an `input` object.
Each output repeats `v`, `id`, and `op`, then contains `ok` plus either `output` or `error`.
Byte strings are lowercase, fixed-width hexadecimal. Errors are stable semantic names rather
than display strings. Runners may add `engine`, which the controller ignores.

Current boundary operations:

- `boundary.ristretto_basepoint_mul`: `scalar` is a JSON u64; returns a compressed point.
- `boundary.ristretto_decode`: `point` is 32-byte hex; returns its canonical encoding or
  `invalid_point`.
- `boundary.scalar_reduce_wide`: `wide` is 64-byte hex; returns the canonical scalar.
- `boundary.pedersen_with_u64`: `amount` plus canonical 32-byte `opening`; returns commitment.
- `boundary.transcript_challenge`: `domain`, ordered `{label,data}` messages, and
  `challenge_label` are hex; returns 64 challenge bytes and their reduced scalar.

Timing, allocation, randomness, and malformed JSON are not behavioral observations.
