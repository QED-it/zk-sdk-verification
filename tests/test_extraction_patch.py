import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import extraction_patch  # noqa: E402
import gap_report  # noqa: E402


def git(repo: Path, *args: str):
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=True,
    )


class ExtractionPatchTests(unittest.TestCase):
    def test_create_pre_captures_only_increment_after_existing_patches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "vendor" / "source"
            repo.mkdir(parents=True)
            git(repo, "init", "-q")
            (repo / "source.rs").write_text("base\n")
            git(repo, "add", "source.rs")
            git(
                repo,
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.com",
                "commit",
                "-qm",
                "base",
            )
            head = git(repo, "rev-parse", "HEAD").stdout.strip()
            (root / "repos.lock").write_text(f"source https://example.invalid {head}\n")

            (repo / "source.rs").write_text("base\nexisting\n")
            existing = git(repo, "diff", "--binary").stdout
            existing_path = root / "patches" / "pre" / "source" / "01-existing.patch"
            existing_path.parent.mkdir(parents=True)
            existing_path.write_text(existing)
            git(repo, "checkout", "--", "source.rs")
            git(repo, "apply", str(existing_path))

            (repo / "source.rs").write_text("base\nexisting\nexperiment\n")
            extraction_patch.create_pre(root, "source", "02-experiment")
            created = root / "patches" / "pre" / "source" / "02-experiment.patch"
            text = created.read_text()
            self.assertIn("+experiment", text)
            self.assertNotIn("+existing", text)

            git(repo, "checkout", "--", "source.rs")
            git(repo, "apply", str(existing_path))
            git(repo, "apply", str(created))
            self.assertEqual("base\nexisting\nexperiment\n", (repo / "source.rs").read_text())

    def test_post_patch_round_trip_and_raw_effective_scan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scopes").mkdir()
            (root / "scopes" / "Demo.toml").write_text(
                '[[target]]\nname = "Transcript"\nrepo = "source"\ncrate = "crate"\n'
            )
            out_root = root / "out"
            out = out_root / "Demo"
            staging = out / "Transcript"
            staging.mkdir(parents=True)
            (staging / "Funs.lean").write_text("def example := by\n  sorry\n")
            (out / "Transcript.llbc").write_text("llbc")
            (out / "aeneas-Transcript.log").write_text("[Error] missing body\n")
            (out / "charon-Transcript.log").write_text("")

            extraction_patch.prepare_post_output(root, out, "Demo", "Transcript")
            (staging / "Funs.lean").write_text("def example := by\n  trivial\n")
            extraction_patch.create_post(
                root, "Demo", "Transcript", "repair-example", out_root
            )
            patch = root / "patches" / "post" / "Demo" / "Transcript" / "repair-example.patch"
            self.assertIn("+  trivial", patch.read_text())

            (staging / "Funs.lean").write_text("def example := by\n  sorry\n")
            raw, baseline, paths = extraction_patch.prepare_post_output(
                root, out, "Demo", "Transcript"
            )
            self.assertEqual([patch], paths)
            self.assertIn("sorry", (raw / "Funs.lean").read_text())
            self.assertIn("trivial", (baseline / "Funs.lean").read_text())
            self.assertIn("trivial", (staging / "Funs.lean").read_text())

            (staging / "Funs.lean").write_text(
                "def example := by\n  trivial\n-- second repair\n"
            )
            extraction_patch.create_post(
                root, "Demo", "Transcript", "zz-second-repair", out_root
            )
            second = (
                root
                / "patches"
                / "post"
                / "Demo"
                / "Transcript"
                / "zz-second-repair.patch"
            )
            (staging / "Funs.lean").write_text("def example := by\n  sorry\n")
            raw, baseline, paths = extraction_patch.prepare_post_output(
                root, out, "Demo", "Transcript"
            )
            self.assertEqual([patch, second], paths)
            self.assertIn("second repair", (baseline / "Funs.lean").read_text())

            target = {"name": "Transcript", "status": "extracting"}
            run = {"charon_rc": 0, "aeneas_rc": 0}
            record = gap_report.scan_patched_target(
                out,
                target,
                run,
                {
                    "pre_patches": "",
                    "post_patches": f"{patch.name},{second.name}",
                },
                raw,
            )
            self.assertEqual(gap_report.Verdict.STUB, record["verdict"])
            self.assertEqual(gap_report.Verdict.PARTIAL, record["effective"]["verdict"])

    def test_post_patch_rejects_paths_outside_generated_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "unsafe.patch"
            path.write_text(
                "diff --git a/../Bridge.lean b/../Bridge.lean\n"
                "--- a/../Bridge.lean\n"
                "+++ b/../Bridge.lean\n"
                "@@ -1 +1 @@\n-old\n+new\n"
            )
            with self.assertRaises(extraction_patch.PatchError):
                extraction_patch.validate_post_patch(path)

            path.write_text(
                "diff --git a/Funs.lean b/Funs.lean\n"
                "--- a/../../Bridge.lean\n"
                "+++ b/Funs.lean\n"
                "@@ -1 +1 @@\n-old\n+new\n"
            )
            with self.assertRaises(extraction_patch.PatchError):
                extraction_patch.validate_post_patch(path)

    def test_create_post_refuses_empty_and_overwrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scopes").mkdir()
            (root / "scopes" / "Demo.toml").write_text(
                '[[target]]\nname = "Target"\nrepo = "source"\ncrate = "crate"\n'
            )
            out_root = root / "out"
            out = out_root / "Demo"
            staging = out / "Target"
            staging.mkdir(parents=True)
            (staging / "Types.lean").write_text("def x := 1\n")
            extraction_patch.prepare_post_output(root, out, "Demo", "Target")
            with self.assertRaisesRegex(extraction_patch.PatchError, "no changes"):
                extraction_patch.create_post(root, "Demo", "Target", "empty", out_root)

            (staging / "Types.lean").write_text("def x := 2\n")
            extraction_patch.create_post(root, "Demo", "Target", "change", out_root)
            with self.assertRaisesRegex(extraction_patch.PatchError, "overwrite"):
                extraction_patch.create_post(root, "Demo", "Target", "change", out_root)

            with self.assertRaisesRegex(extraction_patch.PatchError, "would run before"):
                extraction_patch.create_post(root, "Demo", "Target", "before", out_root)


if __name__ == "__main__":
    unittest.main()
