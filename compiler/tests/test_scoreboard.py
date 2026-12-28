"""Do not turn a missing build or matching stdout into a parity pass."""
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benches"))
from scoreboard import MINIMUM, summary, limits, failed
from optimizer_scores import COUNTERS, sample, summarize, verify_ir


def record(seconds, size):
    row = {key: {"seconds": seconds} for key in MINIMUM}
    row["run"].update(exit=0, stdout="42", stderr="")
    return dict(row, size=size, rss=size, llvm="same")


class Scoreboard(unittest.TestCase):
    def test_ratios(self):
        pairs = [{"rust": record(1, 10), "prism": record(s, 20)} for s in (2, 3, 10)]
        pairs.append({"rust": record(1, 10), "prism": {"error": "missing"}})
        result = summary(pairs, None)
        self.assertEqual(result["blocked"], 1)
        rows = result["metrics"]
        self.assertAlmostEqual(rows["clean"]["ratio"], 1/3)
        self.assertTrue(rows["clean"]["within"])
        self.assertFalse(rows["private"]["within"])
        self.assertTrue(rows["rss"]["within"])
        self.assertFalse(rows["size"]["within"])

    def test_differences(self):
        pair = {"rust": record(1, 1), "prism": record(1, 1)}
        pair["prism"]["llvm"] = "other"
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for i, tool in enumerate(pair):
                path = folder / ("0-" + tool)
                path.mkdir()
                (path / "llvm.out").write_text("define i64 @main() {\nret i64 %d\n}\n" % i)
            row = summary([pair], folder)
            self.assertTrue(row["execution"])
            self.assertFalse(row["llvm"])
            self.assertFalse(failed(row))
            self.assertEqual(row["first_function"]["name"], "main")
            pair["prism"]["run"]["stderr"] = "error"
            self.assertFalse(summary([pair], folder)["execution"])

    def test_handover_and_competition_are_independent(self):
        pair = {"rust": record(1, 10), "prism": record(1, 10)}
        pair["prism"]["clean"]["seconds"] = 2
        pair["prism"].pop("llvm")
        row = summary([pair], None)
        self.assertFalse(failed(row, enforce=True))
        self.assertFalse(row["metrics"]["clean"]["competitive"])
        self.assertTrue(row["metrics"]["clean"]["within"])
        pair["prism"]["clean"]["seconds"] = 4
        row = summary([pair], None)
        self.assertFalse(failed(row))
        self.assertTrue(failed(row, enforce=True))
        self.assertEqual(row["misses"], ["clean"])
        self.assertTrue(failed(summary([{"rust": pair["rust"], "prism": {"error": "missing"}}], None)))

    def test_threshold_overrides(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "thresholds.json"
            for invalid in ('{"run":0}', '{"typo":1}', '{"size":true}', '{"clean":NaN}'):
                path.write_text(invalid)
                with self.assertRaises(ValueError):
                    limits(path)
            path.write_text('{"run":0.85}')
            self.assertEqual(limits(path)["run"], .85)

    def test_timed_sample_checks_observation(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            source = folder / "Main.pr"
            source.write_text("fn main() = println(42)")
            tool = folder / "compiler"
            tool.write_text("#!/bin/sh\nprintf '#!/bin/sh\\necho 42\\n' >program\nchmod +x program\n")
            tool.chmod(0o755)
            args = SimpleNamespace(reference=tool, cc="clang", backend_opt="2")
            expected = dict(events=None, files={}, status=0, stdout=b"42\n".hex(), stderr="")
            self.assertGreater(sample(args, source, 2, "rust", folder, expected)["size"], 0)
            with self.assertRaisesRegex(ValueError, "disagreed"):
                sample(args, source, 2, "rust", folder, dict(expected, stdout=""))

    def test_invalid_ir_is_rejected(self):
        opt = shutil.which("opt") or shutil.which("opt-22")
        if not opt:
            self.skipTest("LLVM opt unavailable")
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "case.ll"
            path.write_text("define i64 @main() { ret i64 1 }")
            self.assertTrue(verify_ir(opt, path)["passed"])
            path.write_text("define i64 @main() { ret void }")
            self.assertFalse(verify_ir(opt, path)["passed"])

    def test_workload_regressions_survive_aggregate_improvements(self):
        def entry(n):
            costs = {k: n for k in COUNTERS}
            return {"O2": {"source": "same", "costs": {"rust": dict.fromkeys(COUNTERS, 0),
                                                        "prism": costs}}}
        rows = {"faster": entry(0), "slower": entry(1)}
        old = {"faster": entry(10), "slower": entry(0)}
        report = summarize(rows, "O2", old)
        self.assertEqual(list(report["regressions"]), ["slower"])
        self.assertIsNone(report["totals"]["calls"]["ratio"])
        self.assertFalse(report["totals"]["calls"]["competitive"])
        old["slower"]["O2"]["source"] = "different"
        with self.assertRaises(ValueError):
            summarize(rows, "O2", old)
