"""Admission requires both the reviewed evidence and the current premises."""

from copy import deepcopy
import unittest

import routes
import search


class Review(unittest.TestCase):
    def setUp(self):
        common = dict(
            lean="toolchain", checker="policy", workload="trace", build="manifest"
        )
        self.inputs = search.evidence_inputs(common, "before", b"body", "after")
        self.receipt = dict(
            inputs=self.inputs,
            verdict="proved",
            tests=search.passing(),
            proof=dict(
                verdict="proved", lean="toolchain", source=self.inputs["source"]
            ),
        )
        self.pin = search.digest(search.canonical(self.receipt))

    def test_stale(self):
        self.assertTrue(search.eligible(self.receipt, self.pin, self.inputs))
        for field in ("source", "reference_root", "subject_root"):
            self.assertFalse(
                search.eligible(
                    self.receipt, self.pin, dict(self.inputs, **{field: "changed"})
                )
            )
        for field in self.inputs["common"]:
            current = deepcopy(self.inputs)
            current["common"][field] = "changed"
            self.assertFalse(search.eligible(self.receipt, self.pin, current))

    def test_incomplete(self):
        for verdict in ["tested", "unsupported", "refuted", "out of budget"]:
            receipt = dict(self.receipt, verdict=verdict)
            self.assertFalse(
                search.eligible(
                    receipt, search.digest(search.canonical(receipt)), self.inputs
                )
            )
        self.receipt["tests"].pop()
        self.assertFalse(search.eligible(self.receipt, self.pin, self.inputs))
        self.assertFalse(
            search.eligible(
                self.receipt, search.digest(search.canonical(self.receipt)), self.inputs
            )
        )

    def test_control_is_specific(self):
        want = routes.expected((0, 1))
        got = dict(want, stdout=want["stdout"].replace("[7]", "[]"))
        self.assertEqual(routes.difference(want, got), ["lost suffix", 1, "7"])
        for other in [
            dict(got, leaks=1),
            dict(got, status=1),
            dict(got, stderr="error"),
        ]:
            self.assertNotEqual(
                routes.difference(want, got), routes.difference(want, other)
            )

    def test_no_effects_in_proposal(self):
        raw = (search.judge.HEADER + "\n  println(xs)\n  ys").encode()
        with self.assertRaises(ValueError):
            search.program(routes.BASE, raw)


if __name__ == "__main__":
    unittest.main()
