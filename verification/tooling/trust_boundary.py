#!/usr/bin/env python3
"""Validate and render the M0 translation-gap and trust-boundary ledger."""

from __future__ import annotations

import argparse
import fnmatch
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from verification.tooling import extraction

import gap_report


REQUIRED = {
    "id",
    "title",
    "targets",
    "stage",
    "classification",
    "mechanism",
    "status",
    "contract",
    "evidence",
    "trust",
}


def load_ledger(root: Path) -> list[dict]:
    path = root / "verification/gaps.toml"
    data = tomllib.loads(path.read_text())
    if data.get("version") != 1:
        raise ValueError(f"{path}: unsupported or missing version")
    gaps, seen = data.get("gap", []), set()
    for gap in gaps:
        missing = REQUIRED - gap.keys()
        if missing:
            raise ValueError(f"{gap.get('id', '?')}: missing {', '.join(sorted(missing))}")
        if gap["id"] in seen:
            raise ValueError(f"duplicate gap id {gap['id']}")
        seen.add(gap["id"])
        if gap["classification"] not in extraction.ALLOWED_CLASSES:
            raise ValueError(f"{gap['id']}: invalid classification")
        if gap["status"] not in {"open", "classified", "closed"}:
            raise ValueError(f"{gap['id']}: invalid status")
    return gaps


def target_matches(patterns: list[str], target: str) -> bool:
    return any(fnmatch.fnmatchcase(target, pattern) for pattern in patterns)


def matching_gaps(gaps: list[dict], target: str, value: str, field: str) -> list[str]:
    exclude_field = field.replace("match_", "exclude_", 1)
    return [
        gap["id"]
        for gap in gaps
        if target_matches(gap["targets"], target)
        and any(pattern in value for pattern in gap.get(field, []))
        and not any(pattern in value for pattern in gap.get(exclude_field, []))
    ]


def validate_observed(out: Path, gaps: list[dict]) -> list[str]:
    errors = []
    targets = gap_report.read_tsv(out, "targets.tsv")
    runs = {r["name"]: r for r in gap_report.read_tsv(out, "run.tsv")}
    for target in targets:
        name = target["name"]
        rec = gap_report.scan_target(out, target, runs.get(name, {}))
        for external in rec["axioms"]:
            matches = matching_gaps(gaps, name, external, "match_external")
            if len(matches) != 1:
                errors.append(
                    f"{name}: external must match exactly one gap ({matches}): {external}"
                )
        observed_errors = (
            rec["charon_errors"]
            + rec["aeneas_msgs"]
            + rec["skipped_bodies"]
            + rec["crash"]
            + rec["aborts"]
        )
        for observed in observed_errors:
            matches = matching_gaps(gaps, name, observed, "match_error")
            if len(matches) != 1:
                errors.append(
                    f"{name}: observed gap must match exactly one entry ({matches}): {observed}"
                )
    return errors


def validate(root: Path, out: Path | None = None) -> tuple[list[dict], list[str]]:
    gaps = load_ledger(root)
    errors = []
    ids = {gap["id"] for gap in gaps}
    manifest = tomllib.loads((root / "patches/extraction/manifest.toml").read_text())
    extraction.load_patches(root)
    for patch in manifest.get("patch", []):
        gap_id = patch.get("gap_id", "")
        if gap_id not in ids:
            errors.append(f"{patch.get('id', '?')}: missing or unknown gap_id {gap_id!r}")
        elif next(g for g in gaps if g["id"] == gap_id).get("artifact") != str(
            Path("patches/extraction") / patch["path"]
        ):
            errors.append(f"{patch['id']}: gap artifact does not name its patch")
    if out:
        errors.extend(validate_observed(out, gaps))
    return gaps, errors


def render(gaps: list[dict]) -> str:
    lines = [
        "# M0 trust boundary",
        "",
        "Generated from `verification/gaps.toml`. Edit the ledger, not this table.",
        "",
        "## Translation gaps",
        "",
        "| ID | Stage | Classification | Mechanism | Status | Contract |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for gap in gaps:
        lines.append(
            f"| `{gap['id']}` | {gap['stage']} | {gap['classification']} | "
            f"{gap['mechanism']} | {gap['status']} | {gap['contract']} |"
        )
    lines += [
        "",
        "## Boundary rules",
        "",
        "- The checkout named by `repos.lock` is pristine input. Pre-extraction patches are applied only in a detached derived worktree.",
        "- Every source or generated-code patch maps to one ledger entry and records a behavioral contract and evidence.",
        "- Every emitted external declaration must match exactly one classified ledger entry.",
        "- Open entries block M0 acceptance. Differential evidence does not discharge a stated refinement theorem obligation.",
        "",
        "## Trusted computing base",
        "",
        "The proof TCB consists of the pinned Rust source plus open semantic patch claims, Charon/Aeneas translation, the classified curve and transcript interfaces, classified hand models, the Lean kernel and compiler assumptions. The differential runners and fixture controller are validation infrastructure: they increase confidence but are not proof premises.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("out", nargs="?", help="optional completed extraction directory")
    parser.add_argument("--check-doc", action="store_true")
    parser.add_argument("--write-doc", action="store_true")
    args = parser.parse_args()
    root = ROOT
    try:
        gaps, errors = validate(root, Path(args.out).resolve() if args.out else None)
    except (OSError, ValueError) as exc:
        print(f"trust-boundary validation failed: {exc}", file=sys.stderr)
        return 1
    doc = root / "docs/trust-boundary.md"
    rendered = render(gaps)
    if args.write_doc:
        doc.write_text(rendered)
    if args.check_doc and (not doc.exists() or doc.read_text() != rendered):
        errors.append(f"{doc}: generated documentation is stale")
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        return 1
    print(f"ok: {len(gaps)} classified gap entries")
    return 0


if __name__ == "__main__":
    sys.exit(main())
