import tempfile
import unittest
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verification.tooling import lean_guardrails


class LeanGuardrailTests(unittest.TestCase):
    def test_comments_do_not_trigger(self):
        code = "-- no sorry here\n/- native_decide /- sorry -/ -/\ntheorem ok : True := by trivial\n"
        self.assertNotIn("sorry", lean_guardrails.code_without_comments(code))
        self.assertNotIn("native_decide", lean_guardrails.code_without_comments(code))

    def test_seeded_violations_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Seed.lean"
            source.write_text("theorem bad : True := by sorry\n#eval native_decide True\n")
            self.assertEqual(lean_guardrails.violations(source), ["sorry", "native_decide"])


if __name__ == "__main__":
    unittest.main()
