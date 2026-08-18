"""Trusted-boundary support for the extraction pipeline.

This module keeps the pinned checkout immutable, applies reviewed transformations in a
derived worktree, and writes a deterministic provenance record for each run.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import tomllib
from dataclasses import dataclass
from pathlib import Path


ALLOWED_STAGES = {"pre-extraction", "post-extraction"}
ALLOWED_CLASSES = {"axiomatized", "hand-modeled"}


@dataclass(frozen=True)
class ExtractionPatch:
    id: str
    stage: str
    scope: str
    targets: tuple[str, ...]
    path: Path
    repo: str | None
    classification: str
    semantic_claim: str
    evidence: tuple[str, ...]

    def applies_to(self, scope: str, target: str, stage: str) -> bool:
        return self.scope == scope and target in self.targets and self.stage == stage


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def pinned_revisions(lock: Path) -> dict[str, str]:
    revisions = {}
    for line in lock.read_text().splitlines():
        fields = line.split()
        if len(fields) >= 3 and not fields[0].startswith("#"):
            revisions[fields[0]] = fields[2]
    return revisions


def load_patches(root: Path) -> list[ExtractionPatch]:
    manifest = root / "patches/extraction/manifest.toml"
    data = tomllib.loads(manifest.read_text())
    if data.get("version") != 1:
        raise ValueError(f"{manifest}: unsupported or missing version")

    seen: set[str] = set()
    patches = []
    for raw in data.get("patch", []):
        patch_id = raw.get("id", "")
        if not patch_id or patch_id in seen:
            raise ValueError(f"{manifest}: missing or duplicate patch id {patch_id!r}")
        seen.add(patch_id)
        stage = raw.get("stage", "")
        classification = raw.get("classification", "")
        if stage not in ALLOWED_STAGES:
            raise ValueError(f"{patch_id}: stage must be one of {sorted(ALLOWED_STAGES)}")
        if classification not in ALLOWED_CLASSES:
            raise ValueError(
                f"{patch_id}: classification must be one of {sorted(ALLOWED_CLASSES)}"
            )
        path = (manifest.parent / raw.get("path", "")).resolve()
        if manifest.parent not in path.parents or not path.is_file():
            raise ValueError(f"{patch_id}: patch path is missing or outside patches/extraction")
        evidence = tuple(raw.get("evidence", []))
        if not raw.get("semantic_claim") or not evidence:
            raise ValueError(f"{patch_id}: semantic_claim and evidence are required")
        repo = raw.get("repo")
        if stage == "pre-extraction" and not repo:
            raise ValueError(f"{patch_id}: pre-extraction patches require repo")
        patches.append(
            ExtractionPatch(
                id=patch_id,
                stage=stage,
                scope=raw.get("scope", ""),
                targets=tuple(raw.get("targets", [])),
                path=path,
                repo=repo,
                classification=classification,
                semantic_claim=raw["semantic_claim"],
                evidence=evidence,
            )
        )
    return patches


def run_checked(cmd: list[str], cwd: Path | None = None) -> None:
    result = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=False)
    if result.returncode:
        detail = (result.stderr or result.stdout).strip()
        raise RuntimeError(f"{' '.join(cmd)} failed: {detail}")


def verify_pristine(repo_dir: Path, expected: str) -> None:
    got = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=repo_dir, text=True, capture_output=True, check=True
    ).stdout.strip()
    if got != expected:
        raise RuntimeError(f"{repo_dir}: HEAD is {got}, expected pinned {expected}")
    result = subprocess.run(
        ["git", "status", "--porcelain", "--untracked-files=no"],
        cwd=repo_dir,
        text=True,
        capture_output=True,
        check=True,
    )
    if result.stdout.strip():
        raise RuntimeError(f"{repo_dir}: pinned checkout has tracked modifications")


def prepare_derived_tree(
    root: Path,
    out: Path,
    repo: str,
    revision: str,
    patches: list[ExtractionPatch],
) -> tuple[Path, list[dict[str, str]]]:
    """Create a detached worktree and apply ordered pre-extraction patches."""
    pristine = root / "vendor" / repo
    verify_pristine(pristine, revision)
    derived = out / "derived" / repo
    if derived.exists():
        run_checked(["git", "worktree", "remove", "--force", str(derived)], pristine)
    derived.parent.mkdir(parents=True, exist_ok=True)
    run_checked(["git", "worktree", "add", "--detach", str(derived), revision], pristine)

    applied = []
    try:
        for patch in patches:
            run_checked(["git", "apply", "--check", str(patch.path)], derived)
            run_checked(["git", "apply", str(patch.path)], derived)
            applied.append({"id": patch.id, "sha256": sha256(patch.path)})
    except Exception:
        run_checked(["git", "worktree", "remove", "--force", str(derived)], pristine)
        raise
    return derived, applied


def apply_post_patches(staging: Path, patches: list[ExtractionPatch]) -> list[dict[str, str]]:
    applied = []
    for patch in patches:
        run_checked(["git", "apply", "--check", "--unsafe-paths", str(patch.path)], staging)
        run_checked(["git", "apply", "--unsafe-paths", str(patch.path)], staging)
        applied.append({"id": patch.id, "sha256": sha256(patch.path)})
    return applied


def generated_hashes(directory: Path) -> dict[str, str]:
    return {
        path.name: sha256(path)
        for path in sorted(directory.glob("*.lean"))
        if path.is_file()
    }


def write_provenance(path: Path, payload: dict) -> None:
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")


def compare_generated(staging: Path, committed: Path, names: tuple[str, ...]) -> list[str]:
    differences = []
    for name in names:
        actual, expected = staging / name, committed / name
        if actual.exists() != expected.exists():
            differences.append(name)
        elif actual.exists() and actual.read_bytes() != expected.read_bytes():
            differences.append(name)
    return differences
