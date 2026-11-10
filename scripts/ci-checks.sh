#!/usr/bin/env bash
# Run the repo-wide checks CI runs (.github/workflows/lean.yml), so a local run fails where CI
# would:
#   - scopes ........... every scopes/*.toml parses and validates (extract.py --dry-run)
#   - post-patches ..... Lean literals match each patch's Ops: line (check_post_patches.py)
#   - extraction ....... docs/gaps/ matches the last extraction (and libs/ has no stray edit)
#   - native-decide .... forbidden in the Lean sources under libs/
#   - lint ............. ruff on scripts/, at ruff.toml's required-version (needs uv)
#   - difftest ......... the transcript model and the HKDF interface against the sdk
#                        (transcript_diff.py, hkdf_diff.py)
#
# Usage: ci-checks.sh [check ...] - with names, only those checks (CI runs each where it belongs,
# so the cheap ones fail fast); with none, all of them. Run after an extraction (setup-lean.sh
# or extract.py); `extraction` also fails on an uncommitted edit under libs/.
# Stops at the first failing check, with a non-zero exit.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

check_scopes() {
  for f in scopes/*.toml; do
    python3 scripts/extract.py --scope "$(basename "$f" .toml)" --dry-run >/dev/null
  done
}

check_native_decide() {
  if grep -R -n --include='*.lean' --exclude-dir='.lake' 'native_decide' libs; then
    echo "error: native_decide is forbidden in Lean sources" >&2
    return 1
  fi
}

# ruff at the version ruff.toml requires, so the pin lives in one file.
check_lint() {
  ruff_version="$(python3 -c 'import tomllib
print(tomllib.load(open("ruff.toml", "rb"))["required-version"])')"
  uvx --from "ruff$ruff_version" ruff check scripts/
}

ALL="scopes post-patches extraction native-decide lint difftest"
for name in "$@"; do
  case " $ALL " in *" $name "*) ;; *) echo "unknown check: $name (one of: $ALL)" >&2; exit 2 ;; esac
done

for name in ${*:-$ALL}; do
  echo "==> $name"
  case "$name" in
    scopes) check_scopes ;;
    post-patches) python3 scripts/check_post_patches.py ;;
    extraction) git diff --exit-code libs docs/gaps ;;
    native-decide) check_native_decide ;;
    lint) check_lint ;;
    difftest) python3 scripts/transcript_diff.py; python3 scripts/hkdf_diff.py ;;
  esac
done
echo "all checks passed"
