# scripts

Run in this order:

| Script | Purpose |
| --- | --- |
| `setup-toolchain.sh` | Once: clone the `repos.lock` pins into `vendor/` (+ `patches/pre/`), build the Charon (Rust) and Aeneas (OCaml) binaries. |
| `setup-verification.sh` | Once: sets up the Lean side (Mathlib cache, Aeneas Lean library - what the generated code imports), extracts every scope, then `lake build` compiles `libs/` (specs, extracted model, bridges) so every proof there is kernel-checked. |
| `extract.py --scope NAME` | After changing a scope file, a patch or a `repos.lock` pin: for each target of `scopes/NAME.toml`, translate its Rust to Lean (Charon, then Aeneas), apply `patches/post/`, copy a usable model into `libs/NAME/<Target>/`; then write the gap report, published to `docs/gaps/NAME.md` if every target ran. |
| `check_post_patches.py` | After editing `patches/post/`: check that literals match each `Ops:` line. |

Called by the above (and CI), rarely run by hand:

| Script | Called by |
| --- | --- |
| `fetch-repos.sh` | `setup-toolchain.sh`, `extract.py` (`--locked`) |
| `fetch-mathlib-cache.sh` | `setup-verification.sh` |
| `gap_report.py` | imported by `extract.py`; `gap_report.py OUT_DIR` re-renders a report and republishes `docs/gaps/` |

After editing a Python script, run the linter yourself; CI runs the same command and fails on any finding:

```sh
uvx ruff@0.16.7 check scripts/
```
