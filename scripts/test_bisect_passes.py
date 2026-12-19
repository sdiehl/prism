"""The first wrong rewrite matters even if the next pass repairs it."""

from pathlib import Path
import runpy
import unittest

scan = runpy.run_path(str(Path(__file__).with_name("bisect-passes.py")))["scan"]


class PassTest(unittest.TestCase):
    def test_first_bad_rewrite(self):
        def probe(budget):
            term = b"correct"
            applied = []
            for name, rewrite in passes[:budget]:
                applied.append(name)
                term = rewrite(term)
            return term, applied

        passes = [("identity", bytes), ("seeded-wrong", lambda _: b"wrong"),
                  ("restore", lambda _: b"correct")]
        with self.assertRaisesRegex(ValueError, r"fuel 2 .*seeded-wrong"):
            scan(probe, b"correct")
