#!/usr/bin/env python3
"""Build the Rust oracle against a selected pristine or derived zk-sdk tree."""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from verification.tooling import extraction


def main() -> int:
    root = ROOT
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", required=True, help="zk-elgamal-proof checkout/worktree")
    parser.add_argument("--out", default=str(root / "differential/bin/rust-oracle"))
    parser.add_argument("--scope", help="apply reviewed pre-extraction patches for this scope")
    parser.add_argument("--target", help="target whose reviewed patches to apply")
    args = parser.parse_args()
    source = Path(args.source).resolve()
    if not (source / "zk-sdk/Cargo.toml").is_file():
        print(f"{source}: not a zk-elgamal-proof source tree", file=sys.stderr)
        return 2

    if bool(args.scope) != bool(args.target):
        print("--scope and --target must be supplied together", file=sys.stderr)
        return 2

    derived = None
    pristine = source
    try:
        revisions = extraction.pinned_revisions(root / "repos.lock")
        if source.name in revisions:
            extraction.verify_pristine(source, revisions[source.name])
        if args.scope:
            repo = source.name
            revision = revisions.get(repo)
            if not revision:
                print(f"{repo}: no active pin in repos.lock", file=sys.stderr)
                return 2
            patches = [
                patch
                for patch in extraction.load_patches(root)
                if patch.repo == repo
                and patch.applies_to(args.scope, args.target, "pre-extraction")
            ]
            derived, _ = extraction.prepare_derived_tree(
                root, root / "differential/.oracle-worktree", repo, revision, patches
            )
            source = derived

        with tempfile.TemporaryDirectory(prefix="ct-rust-oracle-") as temporary:
            crate = Path(temporary)
            (crate / "src").mkdir()
            shutil.copy2(root / "differential/rust-oracle/src/main.rs", crate / "src/main.rs")
            manifest = (root / "differential/rust-oracle/Cargo.toml").read_text()
            manifest = manifest.replace(
                'path = "../../vendor/zk-elgamal-proof/zk-sdk"',
                f'path = "{source / "zk-sdk"}"',
            )
            (crate / "Cargo.toml").write_text(manifest)
            shutil.copy2(root / "differential/rust-oracle/Cargo.lock", crate / "Cargo.lock")
            env = dict(os.environ)
            env.setdefault("CARGO_TARGET_DIR", str(root / "differential/.cargo-target"))
            result = subprocess.run(
                [
                    "cargo",
                    "build",
                    "--locked",
                    "--release",
                    "--manifest-path",
                    str(crate / "Cargo.toml"),
                ],
                env=env,
                check=False,
            )
            if result.returncode:
                return result.returncode
            output = Path(args.out).resolve()
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(
                Path(env["CARGO_TARGET_DIR"]) / "release/ct-differential-rust-oracle",
                output,
            )
            output.chmod(0o755)
            print(output)
    finally:
        if derived is not None:
            subprocess.run(
                ["git", "worktree", "remove", "--force", str(derived)],
                cwd=pristine,
                check=False,
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
