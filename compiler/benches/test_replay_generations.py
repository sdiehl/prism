"""Offline evidence controls. No compiler or toolchain required."""
import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import zipfile

from replay_generations import ORDER, counters, pack, report, verify


class ReplayTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.records = self.work / "input"
        self.records.mkdir()
        for i, name in enumerate(ORDER):
            (self.records / f"{name}.{i}.time").write_text(
                f"{i + 1}.0 real  1.0 user\n100  instructions retired\n"
            )
            (self.records / f"{name}.log").write_text(
                "prism: 1 cells allocated\nprism: 32 cell bytes allocated\n"
                "prism: 0 cells leaked\n1 closures allocated\n"
            )

    def test_reproducible_pack_and_refusal(self):
        with contextlib.redirect_stdout(io.StringIO()):
            for name in ("a.zip", "b.zip"):
                pack(self.records, self.work / name)
        self.assertEqual((self.work / "a.zip").read_bytes(), (self.work / "b.zip").read_bytes())
        with zipfile.ZipFile(self.work / "a.zip") as archive:
            archive.extractall(self.work)
        root = self.work / "aurora"
        verify(root)
        self.assertEqual(report(root)["means"]["second"], [3.5, 100, 1, 32, 1])
        (root / "second.log").write_text("changed")
        with self.assertRaisesRegex(ValueError, "second.log"):
            verify(root)

    def test_missing_timing_and_duplicate_counter(self):
        (self.records / "baseline.0.time").unlink()
        with self.assertRaisesRegex(ValueError, "trial order"):
            report(self.records)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            counters("prism: 1 cells leaked\nprism: 0 cells leaked")

    def test_reject_leaks_and_links(self):
        with self.assertRaisesRegex(ValueError, "leak"):
            counters("prism: 1 cells leaked")
        (self.records / "other").symlink_to(self.work)
        with self.assertRaisesRegex(ValueError, "link"):
            pack(self.records, self.work / "bad.zip")


class TransferTests(unittest.TestCase):
    def test_every_output_including_counted_builds_must_agree(self):
        from transfer_generations import CASES, results, summary

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for case in CASES:
                folder = root / case
                folder.mkdir()
                for i, name in enumerate(ORDER, 1):
                    log = folder / f"{name}.{i}.time"
                    log.write_text(f"{i}.0 real  1.0 user\n100  instructions retired\n")
                    log.with_suffix(".sha256").write_text("a" * 64)
                for name in set(ORDER):
                    log = folder / f"{name}.log"
                    log.write_text(
                        "1 cells allocated\n32 cell bytes allocated\n"
                        "0 cells leaked\n1 closures allocated\n"
                    )
                    log.with_suffix(".sha256").write_text("a" * 64)
            output = io.StringIO()
            summary(results(root), output)
            self.assertIn("frontend,baseline,3.500,100,1,32,1,", output.getvalue())
            for name in ("second.4", "improved"):
                path = root / "formatter" / f"{name}.sha256"
                path.write_text("b" * 64)
                with self.assertRaisesRegex(ValueError, "inconsistent output for formatter"):
                    results(root)
                path.write_text("a" * 64)
