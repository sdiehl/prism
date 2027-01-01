"""A saved experiment can guide search but cannot authorize another edit."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benches"))
import reuse_judge as judge
sys.path.remove(str(Path(__file__).resolve().parents[1] / "benches"))


class Screen(unittest.TestCase):
    def setUp(self):
        self.inputs = dict(
            claim="claim", candidate="candidate", edit={"origin": "site"},
            request=dict(base="base", dependencies="closure", premises="liveness",
                        trace="recording", build="flags", workload="input", lowering="ir"),
            trusted=dict(policy=dict(min_saved_bytes=1, max_llvm_growth=64),
                         oracle="expected", tools="checker", judge="runner",
                         manifest="image", runtime="libraries", clang="cc"),
        )

    def test_reuse_requires_exact_request_and_receipt(self):
        row = judge.screen(self.inputs, 32, lambda: None, lambda: (32, 16))
        pin = judge.stamp(row)
        self.assertTrue(judge.eligible(row, pin, self.inputs))
        self.assertFalse(judge.eligible(dict(row, saved_bytes=128), pin, self.inputs))
        for group in (None, "request", "trusted"):
            for key in self.inputs[group] if group else self.inputs:
                changed = deepcopy(self.inputs)
                target = changed[group] if group else changed
                target[key] = "different"
                self.assertFalse(judge.eligible(row, pin, changed), (group, key))

    def test_reject_before_execution(self):
        row = judge.screen(self.inputs, 0, self.fail, self.fail)
        self.assertEqual(row["winner"], "unchanged")
        self.assertEqual(row["stages"], ["typed"])
        self.assertFalse(judge.eligible(row, judge.stamp(row), self.inputs))

    def test_failures_stop_expensive_checks(self):
        def reject():
            raise ValueError("counterexample")

        with self.assertRaisesRegex(ValueError, "counterexample"):
            judge.screen(self.inputs, 32, reject, self.fail)
        for saved, growth in [(0, 0), (32, 65)]:
            row = judge.screen(self.inputs, 32, lambda: None, lambda: (saved, growth))
            self.assertEqual(row["queue"], [])
        row = judge.screen(self.inputs, 32, lambda: None, lambda: (32, 64))
        self.assertEqual(row["queue"], ["proof", "bootstrap"])

    def test_reduce_preserves_route(self):
        def probe(cases):
            return ("candidate",) if ("pair", True) in cases else ("oracle",)

        reduced = judge.shrink(judge.CASES, ("candidate",), probe)
        self.assertEqual(reduced, [("pair", True)])

    def test_history_explains_changed_assumptions(self):
        old = dict(self.inputs["request"], toolchain="seed")
        fresh = dict(old, dependencies="new", premises="alias", toolchain="next")
        self.assertEqual(judge.changes(old, fresh), ["dependencies", "premises", "toolchain"])
