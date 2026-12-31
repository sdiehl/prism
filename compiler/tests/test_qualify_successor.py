from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import qualify_successor as qualification


class ImageTransfer(unittest.TestCase):
    def test_retry_and_substitution(self):
        script = Path(__file__).resolve().parents[1] / "scripts/ci_image.sh"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            output, summary = root / "output", root / "summary"
            env = dict(os.environ, GITHUB_OUTPUT=str(output), GITHUB_STEP_SUMMARY=str(summary),
                       GITHUB_SHA="test", RUNNER_OS="test", RUNNER_ARCH="test")
            tool = root / "bin/prism"
            tool.parent.mkdir()
            tool.write_bytes(b"original")
            tool.chmod(0o755)
            subprocess.run(["bash", script, "pack", "candidate", "bin"], cwd=root, env=env, check=True)
            archive = root / "candidate.tar"
            digest = sha256(archive.read_bytes()).hexdigest()
            self.assertEqual(output.read_text().strip(), f"sha256={digest}")
            tool.unlink()
            restore = ["bash", script, "restore", "candidate"]
            for expected in ("", "0" * 64):
                result = subprocess.run(restore, cwd=root, env=dict(env, EXPECTED_SHA256=expected),
                                        capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(tool.exists())
            for _ in range(2):
                subprocess.run(restore, cwd=root, env=dict(env, EXPECTED_SHA256=digest), check=True)
                self.assertEqual(tool.read_bytes(), b"original")
                self.assertTrue(os.access(tool, os.X_OK))
                tool.unlink()
            self.assertEqual(summary.read_text().count(digest), 3)


class FixedPoint(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name).resolve()
        self.root = self.project / "target/prism-bootstrap.test"
        for name in ("stage2", "stage3"):
            stage = self.root / name
            stage.mkdir(parents=True)
            for unit in ("choice", "frontend", "compiler"):
                for suffix, _ in qualification.PHASES:
                    (stage / (unit + suffix)).write_bytes(b"same")
        self.log = self.project / "log"
        self.log.write_text(f"bootstrap artifacts {self.root}\nnative fixed point passed\n")

    def test_artifacts(self):
        self.assertEqual(len(qualification.verify(self.project, self.log, 0)), 12)
        for status in (1, -11):
            with self.assertRaises(ValueError):
                qualification.verify(self.project, self.log, status)
        path = self.root / "stage3/compiler.lowered"
        path.write_bytes(b"different")
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)
        path.unlink()
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)
        path.symlink_to(self.root / "stage2/compiler.lowered")
        with self.assertRaises(ValueError):
            qualification.verify(self.project, self.log, 0)

    def test_log(self):
        for text in ("", "native fixed point passed\n", self.log.read_text() * 2):
            self.log.write_text(text)
            with self.assertRaises(ValueError):
                qualification.verify(self.project, self.log, 0)


if __name__ == "__main__":
    unittest.main()
