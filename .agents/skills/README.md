# Repository skills

Codex automatically discovers the skill directories in this folder for everyone working in this
repository.

The Lean skills are vendored without modification from
[leanprover/skills](https://github.com/leanprover/skills) at commit
`7d3da0282e7b724b07620e45cf212f2e05e19334`:

- `lean-bisect`
- `lean-mwe`
- `lean-pr`
- `lean-proof`
- `lean-setup`
- `mathlib-build`
- `mathlib-pr`
- `mathlib-review`
- `nightly-testing`

They are distributed under Apache-2.0; see
`THIRD_PARTY_LICENSES/leanprover-skills-Apache-2.0.txt`.

To update them, copy the corresponding `skills/*` directories from a reviewed upstream commit,
update the commit above, and review the complete diff in a dedicated pull request. Do not edit the
vendored copies locally.

`extraction-next-blocker` is maintained by this repository.
