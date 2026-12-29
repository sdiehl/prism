"""A partial run, a moved input or a bad pin must never yield a passing receipt."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import qualify_reuse as runner


class ReuseQualification(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.out = root / "out"
        self.seed = root / "prism"
        self.seed.write_bytes(b"\x7fELFseed")
        self.pin = sha256(self.seed.read_bytes()).hexdigest()
        self.image = root / "candidate"
        (self.image / "bin").mkdir(parents=True)
        (self.image / "bin/prism").write_bytes(b"\x7fELFcandidate")

    def receipt(self):
        return json.loads((self.out / "receipt.json").read_text())

    def test_bad_pin(self):
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            runner.qualify(self.seed, "0" * 64, self.out, self.image)
        self.assertFalse(self.out.exists())

    @patch.object(runner.subprocess, "run")
    def test_comparison(self, run):
        run.return_value.returncode = 0
        runner.qualify(self.seed, self.pin, self.out, self.image)
        report = self.receipt()
        self.assertEqual(report["mode"], "comparison")
        self.assertEqual(report["status"], "passed")
        self.assertIn("--compare", report["checks"][-1]["command"])
        with self.assertRaises(FileExistsError):
            runner.qualify(self.seed, self.pin, self.out, self.image)

    @patch.object(runner.subprocess, "run")
    def test_failure(self, run):
        run.return_value.returncode = 1
        with self.assertRaises(SystemExit):
            runner.qualify(self.seed, self.pin, self.out)
        self.assertEqual(self.receipt()["status"], "incomplete")
        self.assertEqual(self.receipt()["checks"][-1]["status"], 1)

    def test_recovery_uses_the_recovered_image_and_frozen_project(self):
        image = self.out / "image"
        archive = self.out / "compiler.tar.gz"

        def execute(args, **kwargs):
            if args[0] == "scripts/release-source.sh":
                with tarfile.open(archive, "w:gz") as tar:
                    tar.add(self.seed, arcname="prism-in-prism/example")
            elif args[0] == "scripts/offline-build.sh":
                self.assertEqual(args[1:], (archive, self.out / "previous", image))
                (image / "bin").mkdir(parents=True)
                (image / "bin/prism").write_bytes(b"\x7fELFimage")
                (image / "build.json").write_text(json.dumps(dict(
                    previous=runner.tree_digest(args[2]), tools=runner.tree_digest(image / "bin"))))
            else:
                self.assertIn(image, args)
                if args[1] == "scripts/qualify_successor.py":
                    self.assertEqual(kwargs["cwd"], self.out / "frozen/prism-in-prism")
            return runner.subprocess.CompletedProcess(args, 0)

        with patch.object(runner.subprocess, "run", side_effect=execute):
            runner.qualify(self.seed, self.pin, self.out)
        report = self.receipt()
        self.assertEqual(report["mode"], "recovery")
        self.assertEqual(report["status"], "passed")
        self.assertEqual([row["name"] for row in report["checks"]],
                         ["archive", "recover", "safety", "imports", "objects", "groups",
                          "histories", "fixed", "offline"])

    def test_changed_input(self):
        def move(*args, **kwargs):
            (self.image / "bin/prism").write_bytes(b"\x7fELFchanged")
            return runner.subprocess.CompletedProcess(args, 0)

        with patch.object(runner.subprocess, "run", side_effect=move):
            with self.assertRaisesRegex(ValueError, "candidate changed"):
                runner.qualify(self.seed, self.pin, self.out, self.image)
        self.assertEqual(self.receipt()["status"], "incomplete")
