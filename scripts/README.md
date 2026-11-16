# scripts

Run in this order:

| Script | Purpose |
| --- | --- |
| `setup.sh` | Once; both stages unless one is named. `toolchain`: clone the `repos.lock` pins into `vendor/` (+ `patches/pre/`), build Charon (Rust) and Aeneas (OCaml). `lean`: Mathlib cache, extract every target, `lake build` (the Aeneas Lean library, then `libs/`: every proof kernel-checked). |
| `extract.py` | After changing `targets.toml`, a patch or a `repos.lock` pin: for each target, translate its Rust to Lean (Charon, then Aeneas), apply `patches/post/`, copy a usable model into `libs/ZkSdk/Model/<Target>/`; then write the gap report to `docs/gaps/ZkSdk.md`, marked not for commit after a partial or `--local` run. |
| `ci_checks.py` | Before pushing, after any modification or extraction: run every repo-wide check CI runs, the difftests included; exit 1 if any fails. |

Called by the above (and CI), rarely run by hand:

| Script | Called by |
| --- | --- |
| `fetch-repos.sh` | `setup.sh toolchain`, `extract.py` (`--locked`; skipped by `extract.py --local`) |
| `fetch-mathlib-cache.sh` | `setup.sh lean` |
| `gap_report.py` | imported by `extract.py`; `gap_report.py OUT_DIR` re-renders the gap report |
