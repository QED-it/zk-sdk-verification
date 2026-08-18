import unittest
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verification.tooling import trust_boundary


class TrustBoundaryTests(unittest.TestCase):
    def test_ledger_and_patch_cross_references(self):
        root = Path(__file__).resolve().parents[3]
        gaps, errors = trust_boundary.validate(root)
        self.assertGreaterEqual(len(gaps), 8)
        self.assertEqual(errors, [])

    def test_external_requires_unique_classification(self):
        gaps = [
            {"id": "a", "targets": ["T"], "match_external": ["foo"]},
            {"id": "b", "targets": ["Other"], "match_external": ["foo"]},
        ]
        self.assertEqual(trust_boundary.matching_gaps(gaps, "T", "axiom foo", "match_external"), ["a"])


if __name__ == "__main__":
    unittest.main()
