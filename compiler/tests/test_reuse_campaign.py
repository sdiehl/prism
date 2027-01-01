"""Fault injection around the ownership campaign's durable boundaries."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

BENCHES = str(Path(__file__).resolve().parents[1] / "benches")
sys.path.insert(0, BENCHES)
import reuse_campaign as runner
sys.path.remove(BENCHES)


class Interrupted(Exception):
    pass


class Recovery(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name) / "run"
        self.calls = Counter()
        self.manifest = dict(claims=["one", "two"], worker="worker", policy=dict(
            min_saved_bytes=1, max_llvm_growth=64))
        self.failure = None
        self.interrupt = None

    def stage(self, name, result):
        self.calls[name] += 1
        if self.interrupt == name:
            self.interrupt = None
            raise Interrupted
        return result

    def execute(self, resume=False):
        with redirect_stdout(StringIO()), runner.exclusive(self.out, resume) as fd:
            journal = runner.Journal(self.out, fd, self.manifest)
            return runner.campaign(
                journal, self.manifest["claims"], lambda k: k, lambda: None,
                lambda k: self.stage("typed-" + k, (dict(trusted=self.manifest), 32)),
                lambda: self.stage("laws", self.failure),
                lambda k: self.stage(k, (32 if k == "one" else 0, 1)),
                lambda: self.stage("frontend", dict(record_ns=1, specialize_ns=2, residual_ns=3)))

    def test_resume_at_each_stage(self):
        for stage in ("typed-one", "frontend", "laws", "one", "typed-two", "two"):
            with self.subTest(stage=stage):
                self.out = self.out.parent / stage
                self.calls.clear()
                self.interrupt = stage
                with self.assertRaises(Interrupted):
                    self.execute()
                result = self.execute(True)
                self.assertEqual(result["receipts"]["one"]["winner"], "candidate")
                self.assertEqual(result["receipts"]["two"]["winner"], "unchanged")
                self.assertEqual(result["completed_ns"], sum(result["stage_ns"].values()))
                self.assertEqual(result["charged_ns"], result["completed_ns"]
                                 + result["interruptions"][0]["until_resume_ns"])
                self.assertIn("frontend", result["stage_ns"])
                self.assertEqual(self.execute(True), result)
                self.assertEqual(sum(self.calls.values()), 7)
                self.assertEqual(self.calls[stage], 2)

    def test_publication_cuts(self):
        link = os.link
        for after in (False, True):
            self.out = self.out.parent / str(after)
            self.calls.clear()

            def stop(src, dst):
                if after:
                    link(src, dst)
                raise Interrupted

            with patch.object(os, "link", stop), self.assertRaises(Interrupted):
                self.execute()
            receipt = self.out / "one.json"
            before = receipt.stat().st_ino if after else None
            got = self.execute(True)
            self.assertEqual(got["reconciled"], ["one.json"] if after else [])
            self.assertEqual(self.calls["one"], 1)
            if after:
                self.assertEqual(receipt.stat().st_ino, before)
            self.assertTrue(receipt.exists())

    def test_refuse_conflict_and_symlink(self):
        with patch.object(os, "link", side_effect=Interrupted), self.assertRaises(Interrupted):
            self.execute()
        receipt = self.out / "one.json"
        receipt.write_bytes(b"external")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            self.execute(True)
        self.assertEqual(receipt.read_bytes(), b"external")
        receipt.unlink()
        receipt.symlink_to(self.out / "campaign.json")
        with self.assertRaisesRegex(ValueError, "output type"):
            self.execute(True)
        self.assertNotIn("two", self.calls)

    def test_stale_inputs_and_tampering(self):
        self.execute()
        self.manifest["worker"] = "other"
        with self.assertRaisesRegex(ValueError, "inputs changed"):
            self.execute(True)
        self.manifest["worker"] = "worker"
        (self.out / "two.json").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "published evidence"):
            self.execute(True)
        path = self.out / "campaign.json"
        data = json.loads(path.read_bytes())
        data["state"]["done"].clear()
        path.write_bytes(runner.canonical(data))
        with self.assertRaisesRegex(ValueError, "corrupt"):
            self.execute(True)

    def test_retain_counterexample(self):
        self.failure = dict(witness="bad", failure=dict(routes=["candidate"]))
        for resume in (False, True):
            with self.assertRaisesRegex(ValueError, "generated law"):
                self.execute(resume)
        self.assertEqual((self.out / "witness.pr").read_text(), "bad")
        self.assertEqual(self.calls["laws"], 1)
        self.assertNotIn("one", self.calls)

    def test_changed_inputs_cannot_poison_checkpoint(self):
        with runner.exclusive(self.out, False) as fd:
            journal = runner.Journal(self.out, fd, self.manifest)

            def changed():
                raise Interrupted

            with self.assertRaises(Interrupted):
                journal.step("laws", lambda: "stale", changed)
        with runner.exclusive(self.out, True) as fd:
            journal = runner.Journal(self.out, fd, self.manifest)
            self.assertEqual(journal.step("laws", lambda: "fresh", lambda: None), "fresh")

    def test_clean_and_interrupted_receipts_match(self):
        expected = self.execute()
        self.out = self.out.parent / "restart"
        self.interrupt = "two"
        with self.assertRaises(Interrupted):
            self.execute()
        got = self.execute(True)
        self.assertEqual(got["receipts"], expected["receipts"])
        self.assertFalse(got["promoted"])

    def test_summary_recovery(self):
        link = os.link

        def stop(src, dst):
            link(src, dst)
            if dst.name == "summary.json":
                raise Interrupted

        with patch.object(os, "link", stop), self.assertRaises(Interrupted):
            self.execute()
        summary = (self.out / "summary.json").read_bytes()
        self.assertEqual(runner.canonical(self.execute(True)), summary)
        self.assertEqual(sum(self.calls.values()), 6)

    def test_refuse_unrelated_directory(self):
        self.out.mkdir(mode=0o700)
        pending = self.out / ".pending"
        pending.write_bytes(b"unrelated")
        with self.assertRaisesRegex(ValueError, "missing campaign"):
            self.execute(True)
        self.assertEqual(pending.read_bytes(), b"unrelated")

    def test_single_writer(self):
        with runner.exclusive(self.out, False):
            with self.assertRaises(BlockingIOError):
                self.execute(True)
