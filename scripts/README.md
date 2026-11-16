# scripts

Run in this order:

| Script | Purpose |
| --- | --- |
| `setup-toolchain.sh` | Once: clone the `repos.lock` pins into `vendor/` (+ `patches/pre/`), build the Charon (Rust) and Aeneas (OCaml) binaries. |
| `setup-lean.sh` | Once: sets up the Lean side (Mathlib cache, Aeneas Lean library - what the generated code imports), extracts every target, then `lake build` compiles `libs/` (specs, extracted model, bridges) so every proof there is kernel-checked. |
| `extract.py` | After changing `targets.toml`, a patch or a `repos.lock` pin: for each target, translate its Rust to Lean (Charon, then Aeneas), apply `patches/post/`, copy a usable model into `libs/ZkSdk/Model/<Target>/`; then write the gap report to `docs/gaps/ZkSdk.md`, marked not for commit after a partial or `--local` run. |
| `ci-checks.sh` | Before pushing, after any modification or extraction: run every repo-wide check CI runs; exit 1 if any fails. |

Called by the above (and CI), rarely run by hand:

| Script | Called by |
| --- | --- |
| `fetch-repos.sh` | `setup-toolchain.sh`, `extract.py` (`--locked`; skipped by `extract.py --local`) |
| `fetch-mathlib-cache.sh` | `setup-lean.sh` |
| `difftest.py` | `ci-checks.sh difftest`: the transcript model and the HKDF interface against the sdk, the curve bindings against dalek |
| `gap_report.py` | imported by `extract.py`; `gap_report.py OUT_DIR` re-renders the gap report |
