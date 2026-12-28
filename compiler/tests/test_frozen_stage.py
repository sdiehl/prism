"""Regression checks for package isolation and frontend process counters."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from frozen_stage import copy_inputs, seat
from rebuild import COUNTERS, competitors, quiet_trial, worker_counts


class FrozenStage(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve()
        self.stage = self.root / "stage2"
        self.live = self.root / "live"
        self.live.mkdir()
        (self.live / "prism.pr").write_text("live")

    def tool(self, where):
        for entry in ("src", "lib", "runtime"):
            (where / entry).mkdir(parents=True)
        (where / "compiler").write_text("compiler")
        (where / "src/Main.pr").write_text("main")
        return where

    def test_external_builds(self):
        processes = """10 1 0.0 python3
11 10 0.0 bin/compiler
12 11 96.0 bin/frontend
13 10 88.0 /opt/tools/clang-22
14 1 0.0 /usr/bin/cargo
15 14 90.0 /tool chain/rustc
16 1 12.0 /opt/bin/prism
17 14 98.0 /build/out/tooling-8c85968a9c2cf2fd
"""
        self.assertEqual(competitors(processes, 10), ["cargo", "prism", "rustc", "tooling-8c85968a9c2cf2fd"])

    def test_quiet_trial_waits_and_flags_overlap(self):
        with patch("rebuild.busy", side_effect=[["rustc"], [], ["clang"]]), \
                patch("rebuild.sleep") as pause, patch("rebuild.trial", return_value="matched"):
            result, jobs = quiet_trial(self.stage, self.live, None, None, None, {})
        pause.assert_called_once()
        self.assertEqual((result, jobs), ("matched", ["clang"]))

    def test_package(self):
        package = self.tool(self.stage / "prism-in-prism")
        (package / "prism.pr").write_text("frozen")
        llvm = self.stage / "prism/packages/llvm"
        (llvm / "src").mkdir(parents=True)
        (llvm / "prism.toml").write_text("dep")
        (llvm / "src/LLVM.pr").write_text("frozen llvm")
        self.assertEqual(seat(self.stage), seat(package))
        trial = copy_inputs(seat(self.stage), self.live / "trial")
        self.assertEqual((trial / "prism.pr").read_text(), "frozen")
        self.assertEqual((trial / "../prism/packages/llvm/src/LLVM.pr").read_text(), "frozen llvm")
        self.assertFalse((trial / "compiler").exists())
        (llvm / "prism.toml").unlink()
        with self.assertRaises(ValueError):
            copy_inputs(package, self.live / "missing")

    def test_vendored(self):
        self.tool(self.stage)
        (self.stage / "prism.pr").write_text("pinned")
        (self.stage / "prism.lock").write_text("frozen lock")
        (self.stage / "vendor").mkdir()
        (self.stage / "vendor/llvm.bundle").write_text("frozen llvm")
        (self.stage / "target/vendor").mkdir(parents=True)
        trial = copy_inputs(self.stage, self.live / "trial")
        self.assertEqual((trial / "prism.lock").read_text(), "frozen lock")
        self.assertEqual((trial / "vendor/llvm.bundle").read_text(), "frozen llvm")
        self.assertFalse((trial / "target").exists())

    def test_flat(self):
        self.tool(self.stage)
        with self.assertRaises(ValueError):
            copy_inputs(self.stage, self.live / "trial")
        trial = copy_inputs(self.stage, self.root / "trial")
        self.assertTrue((trial / "src/Main.pr").is_file())
        (self.stage / "src/escape").symlink_to(self.live)
        with self.assertRaises(ValueError):
            copy_inputs(self.stage, self.root / "linked")

    def test_processes(self):
        def record(mode, pid, n):
            path = self.live / f"compiler.worker.{mode}.{pid}"
            path.write_text("".join(f"prism: {n} {label}\n" for label in COUNTERS.values())
                            + "prism: 0 cells leaked\n")
            return path

        record("native", 3, 10)
        with self.assertRaises(ValueError):
            worker_counts(self.live, "compiler")
        first = record("config", 1, 1)
        record("config", 2, 2)
        calls, totals = worker_counts(self.live, "compiler")
        self.assertEqual(len(calls), 3)
        self.assertEqual(totals["cells"], 13)
        legacy = self.live / "compiler.worker.native.3"
        record("machine-save", 4, 20)
        with self.assertRaises(ValueError):
            worker_counts(self.live, "compiler")
        legacy.unlink()
        _, totals = worker_counts(self.live, "compiler")
        self.assertEqual(totals["cells"], 23)
        first.write_text("prism: 1 cells leaked\n")
        with self.assertRaises(ValueError):
            worker_counts(self.live, "compiler")


if __name__ == "__main__":
    unittest.main()
