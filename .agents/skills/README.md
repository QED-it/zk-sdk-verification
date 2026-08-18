# Repository skills

Codex automatically discovers the skill directories in this folder for everyone working in this
repository.

- `extraction-next-blocker` is maintained by this repository.
- `lean-proof` is vendored without modification from
  [leanprover/skills](https://github.com/leanprover/skills) at commit
  `7d3da0282e7b724b07620e45cf212f2e05e19334`. Apache-2.0; see
  `THIRD_PARTY_LICENSES/leanprover-skills-Apache-2.0.txt`.

Upstream Lean/Mathlib-repo skills (`lean-setup`, `lean-pr`, `mathlib-*`,
`lean-bisect`, `lean-mwe`, `nightly-testing`) are not vendored here. They
target the compiler and Mathlib, not this project.

To update `lean-proof`, copy `skills/lean-proof` from a reviewed upstream
commit, update the pin above, and review the diff in a dedicated pull
request. Do not edit the vendored copy locally.
