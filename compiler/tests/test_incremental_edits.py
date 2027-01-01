"""Check the edit generator, receipt assertions and failure reduction without a build."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import invalidation as edits
from reuse_receipt import clear_history, hit, miss, verify


class Receipts(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name)
        self.history = self.cache / "reuse-worker.json"
        self.row = dict(module="Lib.Inner", decisions={"Lib.Inner.answer": "coverage hit"},
                        publication="unchanged")

    def write(self, *modules):
        self.history.write_text(json.dumps(dict(schema="prism.checked-reuse/1", entry="Main.pr",
                                                modules=modules)))

    def test_decisions_are_exact_and_order_independent(self):
        row = dict(module="Leaf", decisions={"Leaf.call": "miss: evidence did not match"},
                   publication="published")
        wanted = hit("Lib.Inner.answer", kind="coverage hit") | miss("Leaf.call")
        for rows in ((row, self.row), (self.row, row)):
            self.write(*rows)
            verify(self.cache, wanted)
        for wrong in (hit("Lib.Inner.ans"), hit("Lib.Inner.answer", kind="body hit"), hit("Leaf.call")):
            with self.assertRaises(AssertionError):
                verify(self.cache, wrong)
        with self.assertRaises(AssertionError):
            verify(self.cache, wanted, unused="Leaf.call")
        self.write(self.row, dict(row, publication="unavailable"))
        with self.assertRaises(AssertionError):
            verify(self.cache, wanted)

    def test_duplicate_and_stale_decisions_are_rejected(self):
        self.write(self.row, self.row)
        with self.assertRaises(AssertionError):
            verify(self.cache, hit("Lib.Inner.answer"))
        snapshot = self.cache / "saved.core"
        snapshot.write_bytes(b"keep")
        clear_history(self.cache)
        self.assertFalse(self.history.exists())
        self.assertEqual(snapshot.read_bytes(), b"keep")


class OneSidedFailure:
    """Simulate a warm-only rejection after a prior successful build."""
    exe = None
    failure = edits.Laboratory.failure

    def replay(self, worker, steps):
        for i, step in enumerate(steps):
            answer = step.expect.output if step.expect else ""
            ok = dict(build=[0, []], check=[0, "", ""], output=[0, answer, ""],
                      trace=[0, answer, "trace"])
            ok.update({"build" + suffix: "digest" for suffix in (".ll", ".core", ".lowered")})
            warm = dict(ok, build=[1, []]) if i and step.name == "caller" else ok
            yield step, ok, warm, edits.disagreement(ok, warm)


class Histories(unittest.TestCase):
    def test_seeds_and_undo(self):
        first = list(edits.generate(44))
        self.assertEqual(first, list(edits.generate(44)))
        self.assertNotEqual(first, list(edits.generate(45)))
        self.assertEqual(first[0].files, first[-1].files)
        self.assertEqual(first[0].expect, first[-1].expect)
        for a, b in zip(first, first[1:]):
            self.assertNotEqual(a.files, b.files)

    def test_one_sided_rejection_reduces_and_replays(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            lab = OneSidedFailure()
            with self.assertRaisesRegex(AssertionError, "replay"):
                edits.campaign(lab, 44, Path(tmp))
            path, = Path(tmp).glob("*.json")
            fault, reason, steps = edits.load(path)
            self.assertEqual((fault, reason), ("generated", ["build", 0, 1]))
            self.assertEqual([s.name for s in steps], ["initial", "caller"])
            edits.replay(lab, path)
