# Patch and ledger templates

Copy these shapes. Do not invent a second patch channel. The loader in
`verification/tooling/extraction.py` requires `semantic_claim`, `evidence`,
a unique `id`, and a patch file under `patches/extraction/`.

`verification/tooling/trust_boundary.py` additionally requires every patch
`gap_id` to exist in `verification/gaps.toml`, and that gap's `artifact`
must equal `patches/extraction/<path>`.

Gold-standard filled example: [examples.md](examples.md).

## Pre-extraction patch file

Path: `patches/extraction/pre/<scope>/<short-name>.patch`

Unified diff against the pinned tree (`git diff` from `vendor/<repo>` at
the `repos.lock` revision). Never apply it into `vendor/`.

If the rewrite is equivalent, a short header is enough:

```text
# PRE-<AREA>-<NNN>
# semantic_claim: <one-sentence extensional equality>
# gap_id: GAP-...
```

If it is not equivalent, the file must start with:

```text
# SEMANTIC DEVIATION
# This patch does NOT preserve the original Rust behavior.
# Observable difference: <what a caller can see change>
# Why it was necessary: <translator limitation, one sentence>
# Failing pristine/patched case ids: <id, id, ...>
# Human review required before treating this as a translation of the pinned source.
```

## Manifest row

Append to `patches/extraction/manifest.toml`. Keep `version = 1`.

```toml
[[patch]]
id = "PRE-<AREA>-<NNN>"
gap_id = "GAP-..."
stage = "pre-extraction"
scope = "<scope stem, e.g. zksdk or zksdk-pedersen>"
targets = ["<TargetName>"]
repo = "zk-elgamal-proof"
path = "pre/<scope>/<short-name>.patch"
classification = "hand-modeled"
symbols = ["crate::...::the_function"]
reason = "<why the translator failed, not what the patch does>"
semantic_claim = "<one-sentence equality, or SEMANTIC DEVIATION: ...>"
evidence = ["DIFF-...", "docs/issues/..."]
```

Post-extraction: same fields, `stage = "post-extraction"`, omit `repo`,
`path = "post/<scope>/<short-name>.patch"`, `targets` names the generated
module directory (the Charon/Aeneas target name).

`id` must be unique. `path` must resolve inside `patches/extraction/`.
`classification` is `hand-modeled` or `axiomatized`.

The loader does not yet store `equivalence` as a field. Until it does:

- preserved: ordinary `semantic_claim`
- deviated: `semantic_claim` begins with exactly `SEMANTIC DEVIATION:`

## Gap ledger row

Append to `verification/gaps.toml` only when no existing entry matches.
Prefer updating an existing `GAP-*` (`mechanism`, `status`, `artifact`,
`evidence`, `contract`, `trust`).

```toml
[[gap]]
id = "GAP-..."
title = "<short name>"
targets = ["<TargetName>"]
stage = "charon"          # or aeneas | scope | external
classification = "hand-modeled"
mechanism = "pre-extraction-patch"   # or post-extraction-patch | scope-exclusion | ...
status = "classified"     # open | classified | closed
match_error = ["<stable substring from the tool log>"]
contract = "<behavioral promise, or the observable deviation>"
artifact = "patches/extraction/pre/<scope>/<short-name>.patch"
evidence = ["DIFF-...", "docs/issues/..."]
trust = "Until a refinement proof is closed, this semantic rewrite remains in the proof TCB."
```

For a deviation, `contract` and `trust` must state the observable
difference, not a preservation claim. The roadmap target row's current
problem cell must include `DEVIATION`.

After any ledger edit:

```sh
python3 verification/tooling/trust_boundary.py --write-doc
python3 verification/tooling/trust_boundary.py --check-doc
```

## Scope change (often not a patch)

If the treatment is "narrow `start_from`" or `include` / `exclude`, edit
the scope file and the matching gap. Do not add an empty patch.

`start_from` items must not contain `,`. Target `name` is
`[A-Z][A-Za-z0-9]*` and must equal `dest`'s basename when `dest` is set.

## Differential cases

`boundary.*` cases test the axiomatized curve/transcript interface and
transport. They do not measure extracted Lean.

`model.*` cases must:

- be documented in `differential/protocol.md`
- run against the pristine Rust oracle
- run against generated Lean without Rust delegation
- include positive, negative, boundary, and error inputs
- use lowercase fixed-width hex and stable semantic error names

If a pre-extraction patch is supposed to be equivalent, add or reuse cases
that exercise the rewritten symbols and pass `--patched`. If it is a
deviation, those cases will fail; list them and stop.
