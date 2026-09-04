#!/usr/bin/env python3
"""Author and apply reproducible pre- and post-extraction patches.

Pre-extraction patches modify a pinned vendor checkout. Post-extraction patches
modify the Lean files Aeneas emitted for one scope target. Both are applied in
lexicographic filename order.
"""

import argparse
import difflib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path


PRE_DIR = Path("patches/pre")
POST_DIR = Path("patches/post")
STATE_DIR = ".patch-state"
GENERATED = (
    "Types.lean",
    "Funs.lean",
    "TypesExternal_Template.lean",
    "FunsExternal_Template.lean",
)
PATCH_NAME = re.compile(r"[a-z0-9][a-z0-9._-]*")
DIFF_PATH = re.compile(r"^diff --git a/(\S+) b/(\S+)$", re.MULTILINE)
FILE_PATH = re.compile(r"^(---|\+\+\+) ([ab])/(\S+)$")


class PatchError(RuntimeError):
    pass


def patch_paths(directory: Path) -> list[Path]:
    return sorted(directory.glob("*.patch")) if directory.is_dir() else []


def pre_patch_paths(root: Path, repo: str) -> list[Path]:
    return patch_paths(root / PRE_DIR / repo)


def post_patch_paths(root: Path, scope: str, target: str) -> list[Path]:
    return patch_paths(root / POST_DIR / scope / target)


def patch_names(paths: list[Path]) -> str:
    return ",".join(path.name for path in paths)


def run_git(repo: Path, args: list[str], *, env=None, check=True):
    result = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    if check and result.returncode:
        detail = (result.stderr or result.stdout).strip()
        raise PatchError(f"git {' '.join(args)} failed in {repo}: {detail}")
    return result


def copy_generated(src: Path, dest: Path):
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True, exist_ok=True)
    for name in GENERATED:
        path = src / name
        if path.is_file():
            shutil.copy2(path, dest / name)


def validate_post_patch(path: Path):
    text = path.read_text(errors="replace")
    pairs = DIFF_PATH.findall(text)
    if not pairs:
        raise PatchError(f"{path}: post patch contains no git diff")
    allowed = set(GENERATED)
    touched = {name for pair in pairs for name in pair}
    bad = sorted(name for name in touched if name not in allowed)
    if bad:
        raise PatchError(
            f"{path}: post patches may touch only generated target files; invalid: "
            + ", ".join(bad)
        )
    for line in text.splitlines():
        if line.startswith(("rename from ", "rename to ", "copy from ", "copy to ")):
            raise PatchError(f"{path}: post patches may not rename or copy files")
        if not line.startswith(("--- ", "+++ ")):
            continue
        match = FILE_PATH.fullmatch(line)
        expected_side = "a" if line.startswith("--- ") else "b"
        if not match or match.group(2) != expected_side or match.group(3) not in allowed:
            raise PatchError(f"{path}: invalid post-patch file header: {line}")


def apply_post_patches(root: Path, scope: str, target: str, staging: Path):
    paths = post_patch_paths(root, scope, target)
    # `git apply` keeps only patch paths under the repository prefix of its cwd, so a
    # staging directory inside a work tree (OUT_ROOT=extractions) silently skips every
    # file - `--check` included. Stop repository discovery just above staging so the
    # patch paths stay repository-relative and apply for any OUT_ROOT.
    env = dict(os.environ)
    env["GIT_CEILING_DIRECTORIES"] = str(staging.resolve().parent)
    for path in paths:
        validate_post_patch(path)
        run_git(staging, ["apply", "--no-index", "--check", str(path)], env=env)
        run_git(staging, ["apply", "--no-index", str(path)], env=env)
    return paths


def prepare_post_output(root: Path, out: Path, scope: str, target: str):
    """Snapshot raw output, apply post patches, and snapshot the authoring base."""
    staging = out / target
    state = out / STATE_DIR / target
    raw = state / "raw"
    baseline = state / "baseline"
    shutil.rmtree(state, ignore_errors=True)
    copy_generated(staging, raw)
    paths = apply_post_patches(root, scope, target, staging)
    copy_generated(staging, baseline)
    return raw, baseline, paths


def locked_repos(root: Path) -> dict[str, str]:
    repos = {}
    for line in (root / "repos.lock").read_text().splitlines():
        fields = line.split()
        if fields and not fields[0].startswith("#"):
            if len(fields) != 3:
                raise PatchError(f"repos.lock: malformed line: {line}")
            repos[fields[0]] = fields[2]
    return repos


def validate_name(name: str) -> str:
    stem = name.removesuffix(".patch")
    if not PATCH_NAME.fullmatch(stem):
        raise PatchError(
            "patch name must start with a lowercase letter or digit and contain only "
            "lowercase letters, digits, '.', '_' and '-'"
        )
    return stem + ".patch"


def write_patch(path: Path, heading: str, diff: str):
    if not diff.strip():
        raise PatchError("no changes to capture")
    if path.exists():
        raise PatchError(f"refusing to overwrite existing patch: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"{heading}\n\n{diff}")
    print(f"wrote {path}")


def require_append_order(path: Path, existing: list[Path]):
    """A new incremental patch must run after the baseline it was diffed from."""
    if path.exists():
        return  # write_patch gives the more useful overwrite error
    if existing and path.name <= existing[-1].name:
        raise PatchError(
            f"{path.name} would run before {existing[-1].name}; choose a name that "
            "sorts after every existing patch"
        )


def create_pre(root: Path, repo_name: str, name: str):
    repos = locked_repos(root)
    if repo_name not in repos:
        raise PatchError(f"unknown repo {repo_name!r}; expected one of: {', '.join(repos)}")
    repo = root / "vendor" / repo_name
    if not repo.is_dir():
        raise PatchError(f"missing {repo}; run scripts/fetch-repos.sh {repo_name} first")
    head = run_git(repo, ["rev-parse", "HEAD"]).stdout.strip()
    if head != repos[repo_name]:
        raise PatchError(f"{repo} is at {head}, expected pinned commit {repos[repo_name]}")

    paths = pre_patch_paths(root, repo_name)
    with tempfile.TemporaryDirectory(prefix="extraction-patch-") as tmp:
        index = Path(tmp) / "index"
        env = dict(os.environ)
        env["GIT_INDEX_FILE"] = str(index)
        run_git(repo, ["read-tree", "HEAD"], env=env)
        for path in paths:
            run_git(repo, ["apply", "--cached", str(path)], env=env)
        baseline = run_git(repo, ["write-tree"], env=env).stdout.strip()
        run_git(repo, ["add", "-A"], env=env)
        diff = run_git(
            repo,
            ["diff", "--cached", "--binary", "--no-ext-diff", baseline],
            env=env,
        ).stdout

    destination = root / PRE_DIR / repo_name / validate_name(name)
    require_append_order(destination, paths)
    write_patch(
        destination,
        f"Pre-extraction patch for {repo_name}. Describe the extraction gap here.",
        diff,
    )


def scope_targets(root: Path, scope_name: str) -> set[str]:
    scope = root / "scopes" / f"{scope_name}.toml"
    if not scope.is_file():
        raise PatchError(f"unknown scope {scope_name!r}: no {scope}")
    data = tomllib.loads(scope.read_text())
    return {target.get("name", "") for target in data.get("target", [])}


def post_diff(baseline: Path, current: Path) -> str:
    base_files = {p.name for p in baseline.glob("*.lean")}
    current_files = {p.name for p in current.glob("*.lean")}
    if base_files != current_files:
        raise PatchError(
            "the generated file set changed; post patches may modify but not add or "
            f"remove files (baseline={sorted(base_files)}, current={sorted(current_files)})"
        )
    if not base_files:
        raise PatchError(f"no generated Lean files in {baseline}")

    chunks = []
    for name in GENERATED:
        if name not in base_files:
            continue
        before = (baseline / name).read_text().splitlines(keepends=True)
        after = (current / name).read_text().splitlines(keepends=True)
        body = "".join(
            difflib.unified_diff(before, after, f"a/{name}", f"b/{name}")
        )
        if body:
            chunks.append(f"diff --git a/{name} b/{name}\n{body}")
    return "".join(chunks)


def create_post(
    root: Path, scope: str, target: str, name: str, out_root: Path | None = None
):
    targets = scope_targets(root, scope)
    if target not in targets:
        raise PatchError(
            f"unknown target {target!r} in {scope}; expected one of: "
            + ", ".join(sorted(targets))
        )
    if out_root is None:
        out_root = Path(os.environ.get("TMPDIR", "/tmp")) / "zk-sdk-extract"
    out = out_root.resolve() / scope
    baseline = out / STATE_DIR / target / "baseline"
    current = out / target
    if not baseline.is_dir():
        raise PatchError(
            f"missing authoring baseline {baseline}; extract {scope}/{target} first"
        )
    if not current.is_dir():
        raise PatchError(f"missing extracted target {current}")

    destination = root / POST_DIR / scope / target / validate_name(name)
    require_append_order(destination, post_patch_paths(root, scope, target))
    write_patch(
        destination,
        f"Post-extraction patch for {scope}/{target}. Describe the extraction gap here.",
        post_diff(baseline, current),
    )


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    pre = sub.add_parser("create-pre", help="capture edits in a pinned vendor checkout")
    pre.add_argument("--repo", required=True)
    pre.add_argument("--name", required=True)

    post = sub.add_parser("create-post", help="capture edits to extracted Lean")
    post.add_argument("--scope", required=True)
    post.add_argument("--target", required=True)
    post.add_argument("--name", required=True)
    post.add_argument(
        "out_root",
        nargs="?",
        type=Path,
        help="output root passed to extract.py (default: its temporary output root)",
    )

    args = parser.parse_args()
    try:
        if args.command == "create-pre":
            create_pre(root, args.repo, args.name)
        else:
            create_post(root, args.scope, args.target, args.name, args.out_root)
    except PatchError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
