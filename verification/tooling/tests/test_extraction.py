import tempfile
import unittest
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verification.tooling import extraction


class ExtractionSupportTests(unittest.TestCase):
    def test_manifest_is_valid_and_patch_is_targeted(self):
        root = Path(__file__).resolve().parents[3]
        patches = extraction.load_patches(root)
        self.assertEqual([p.id for p in patches], ["PRE-RANGE-CLONED-001"])
        self.assertTrue(
            patches[0].applies_to("zksdk", "ZksdkRangeProof", "pre-extraction")
        )
        self.assertFalse(
            patches[0].applies_to("zksdk", "ZksdkTranscript", "pre-extraction")
        )

    def test_compare_generated_detects_missing_and_changed_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            staging, committed = root / "staging", root / "committed"
            staging.mkdir()
            committed.mkdir()
            (staging / "Types.lean").write_text("new")
            (committed / "Types.lean").write_text("old")
            (staging / "Funs.lean").write_text("same")
            (committed / "Funs.lean").write_text("same")
            self.assertEqual(
                extraction.compare_generated(
                    staging, committed, ("Types.lean", "Funs.lean")
                ),
                ["Types.lean"],
            )


if __name__ == "__main__":
    unittest.main()
