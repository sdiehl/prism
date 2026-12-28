"""The push gate must fail if the successor silently omits a test."""
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import successor_tests as suite


class SuccessorTests(unittest.TestCase):
    def test_partition_covers_source_and_integration_tests_once(self):
        paths = [path for path, _ in suite.inventory()]
        self.assertEqual({path.parts[0] for path in paths}, {"src", "tests"})
        seen = []

        def driver(argv, **kwargs):
            path = argv[2]
            seen.append(path)
            if path in suite.STRESS_MODULES:
                self.assertEqual(argv[-2:], ["--max-steps", str(suite.STRESS_STEPS)])
            else:
                self.assertNotIn("--max-steps", argv)
            names = suite.DECLARATION.findall(path.read_text())
            return subprocess.CompletedProcess(argv, 0, "".join(f"ok {path} {n}\n" for n in names))

        with patch.object(suite.subprocess, "run", driver), redirect_stdout(StringIO()):
            for shard in range(1, 7):
                suite.run("prism", shard, 6)
        self.assertCountEqual(paths, seen)
        self.assertTrue(suite.STRESS_MODULES.issubset(seen))

    def test_batches_cover_inventory_exactly_and_isolate_stress_budgets(self):
        cases = list(suite.inventory())
        for total in (1, 6):
            seen = []
            for index in range(total):
                for batch in suite.partitions(cases[index::total], 12):
                    self.assertLessEqual(len(batch), 12)
                    self.assertEqual(len({p in suite.STRESS_MODULES for p, _ in batch}), 1)
                    seen.extend(path for path, _ in batch)
            self.assertCountEqual(seen, [p for p, _ in cases])

    def test_batched_manifest_and_missing_case(self):
        cases = [(Path("src/A.pr"), Counter(["same"])),
                 (Path("tests/B.pr"), Counter(["same"]))]
        def driver(argv, **kwargs):
            self.assertEqual(argv[2], "--files-from")
            self.assertEqual(argv[3].read_text().splitlines(), ["src/A.pr", "tests/B.pr"])
            return subprocess.CompletedProcess(argv, 0, "ok src/A.pr same\n" * 2)

        with patch.object(suite, "inventory", return_value=cases), redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            with patch.object(suite.subprocess, "run", driver):
                with self.assertRaises(SystemExit):
                    suite.run("prism", 1, 1, 2)

    def test_incomplete_duplicate_and_failed_runs_are_refused(self):
        cases = [(Path("a.pr"), Counter(["first", "second"]))]
        with patch.object(suite, "inventory", return_value=cases), redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            for status, names in [(0, ["first"]), (0, ["first", "first"]), (1, ["first", "second"])]:
                output = "".join(f"ok a.pr {name}\n" for name in names)
                with patch.object(suite.subprocess, "run", return_value=subprocess.CompletedProcess([], status, output)):
                    with self.assertRaises(SystemExit):
                        suite.run("prism", 1, 1)
            with self.assertRaises(ValueError):
                suite.run("prism", 2, 2)
