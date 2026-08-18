#!/usr/bin/env python3
"""Run exact differential comparisons over the versioned JSONL protocol."""

from __future__ import annotations

import argparse
import json
import os
import random
import subprocess
import sys
from pathlib import Path


def load_cases(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def generated_cases(count: int, seed: int) -> list[dict]:
    rng = random.Random(seed)
    cases = []
    for i in range(count):
        wide = bytes(rng.getrandbits(8) for _ in range(64)).hex()
        cases.append(
            {
                "v": 1,
                "id": f"generated-reduce-{seed}-{i}",
                "op": "boundary.scalar_reduce_wide",
                "input": {"wide": wide},
            }
        )
        cases.append(
            {
                "v": 1,
                "id": f"generated-basepoint-{seed}-{i}",
                "op": "boundary.ristretto_basepoint_mul",
                "input": {"scalar": rng.getrandbits(64)},
            }
        )
    return cases


def wire_case(case: dict) -> dict:
    return {key: value for key, value in case.items() if key != "expected"}


def run(command: str, cases: list[dict], env: dict | None = None) -> list[dict]:
    payload = "".join(json.dumps(wire_case(case), separators=(",", ":")) + "\n" for case in cases)
    result = subprocess.run(
        [command], input=payload, text=True, capture_output=True, env=env, check=False
    )
    if result.returncode:
        raise RuntimeError(f"{command} failed ({result.returncode}): {result.stderr.strip()}")
    rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if len(rows) != len(cases):
        raise RuntimeError(f"{command}: returned {len(rows)} rows for {len(cases)} cases")
    return rows


def normalize(row: dict) -> dict:
    row = dict(row)
    row.pop("engine", None)
    return row


def observation(row: dict) -> dict:
    return {key: row[key] for key in ("ok", "output", "error") if key in row}


def compare(label: str, expected: list[dict], actual: list[dict], cases: list[dict]) -> list[str]:
    failures = []
    for case, left, right in zip(cases, expected, actual):
        if normalize(left) != normalize(right):
            failures.append(
                f"{case['id']} {label}: {json.dumps(normalize(left), sort_keys=True)} != "
                f"{json.dumps(normalize(right), sort_keys=True)}"
            )
    return failures


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser()
    parser.add_argument("--rust", required=True, help="pristine Rust oracle")
    parser.add_argument("--patched", help="derived-tree Rust oracle")
    parser.add_argument("--lean", help="Lean differential runner")
    parser.add_argument("--cases", default=str(root / "differential/cases/boundary.jsonl"))
    parser.add_argument("--generated", type=int, default=0, help="generated cases per supported operation")
    parser.add_argument("--seed", type=int, default=20260817)
    args = parser.parse_args()

    cases = load_cases(Path(args.cases)) + generated_cases(args.generated, args.seed)
    try:
        pristine = run(args.rust, cases)
        failures = []
        for case, row in zip(cases, pristine):
            if "expected" in case and observation(row) != case["expected"]:
                failures.append(
                    f"{case['id']} independent vector: {json.dumps(observation(row), sort_keys=True)} "
                    f"!= {json.dumps(case['expected'], sort_keys=True)}"
                )
        if args.patched:
            failures += compare("pristine/patch", pristine, run(args.patched, cases), cases)
        if args.lean:
            env = dict(os.environ)
            env["CT_BOUNDARY_ORACLE"] = str(Path(args.rust).resolve())
            failures += compare("rust/lean", pristine, run(args.lean, cases, env), cases)
    except (OSError, RuntimeError, json.JSONDecodeError) as exc:
        print(f"differential harness failed: {exc}", file=sys.stderr)
        return 1

    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"ok: {len(cases)} cases; seed={args.seed}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
