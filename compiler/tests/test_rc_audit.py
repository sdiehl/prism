import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benches"))
from rc_audit import counters


REPORT = (b"prism: 5 rc increments\nprism: 2 rc increments on cells\n"
          b"prism: 8 rc decrements\nprism: 4 rc decrements on cells\n")


class CounterTests(unittest.TestCase):
    def test_separates_inert_calls_and_preserves_diagnostics(self):
        self.assertEqual(counters(b"diagnostic\n" + REPORT),
                         (b"diagnostic\n", dict(calls=13, cells=6, inert=7)))

    def test_incomplete_or_duplicate_report(self):
        for bad in (b"", REPORT.split(b"prism: 8")[0], REPORT + REPORT):
            with self.assertRaises(ValueError):
                counters(bad)
