"""Small checks for workload construction and profile accounting."""

import copy
import os
import unittest
from unittest.mock import patch
from types import SimpleNamespace
from subprocess import CompletedProcess

import bootstrap_loops as loops
import bootstrap_perf as perf
import bootstrap_sample as sampling
import bootstrap_shadow as shadow


class WorkerFrames(unittest.TestCase):
    def test_commands_cannot_end_a_session_or_inject_a_request(self):
        client = shadow.Worker(None)
        for mode in ("", "tokens\nlayout", "tokens\r", "x" * shadow.MAX_RESPONSE):
            with self.assertRaisesRegex(ValueError, "invalid worker command"):
                client.send(mode)

    def test_coalesced_replies_and_exact_size_limit(self):
        read, write = os.pipe()
        with os.fdopen(read, "rb") as pipe, os.fdopen(write, "wb", buffering=0) as sender:
            client = shadow.Worker(SimpleNamespace(stdout=pipe))
            sender.write(b"ok\nok\n" + b"x" * shadow.MAX_RESPONSE)
            self.assertEqual(client.receive(), "ok")
            self.assertEqual(client.receive(), "ok")
            # The writer is still open. Refuse as soon as the limit is reached.
            with self.assertRaisesRegex(ValueError, "oversized worker response"):
                client.receive()

    def test_eof_mid_frame(self):
        read, write = os.pipe()
        with os.fdopen(write, "wb") as sender:
            sender.write(b"ok")
        with os.fdopen(read, "rb") as pipe:
            with self.assertRaisesRegex(ValueError, "truncated"):
                shadow.Worker(SimpleNamespace(stdout=pipe)).receive()


class BootstrapPerf(unittest.TestCase):
    def test_for_keeps_setup_and_the_pivot_check(self):
        rows = {name: source for name, source, _ in loops.lu()}
        direct, counted = rows["lu-direct"], rows["lu-for"]
        self.assertEqual(direct.split("fn lu(")[0], counted.split("fn lu(")[0])
        self.assertEqual(counted.count(" in srange("), 6)
        self.assertIn("throw Singular(j)", counted)
        self.assertNotIn("throw Singular(j)", direct)
        with self.assertRaises(ValueError):
            loops.counted(direct.replace("while k < n", "while k <= n"))

    def test_gallery_lu_keeps_flat_input_and_result_coordinate(self):
        rows = {name: source for name, source, _ in loops.lu()}
        flat, gallery = rows["lu-throw"], rows["lu-matrix"]
        setup = flat[flat.index("fn matrix("):flat.index("fn identity_perm(")]
        self.assertIn(setup, gallery)
        self.assertIn("lu(from_buffer(n, n, a))", gallery)
        self.assertIn("entry(r.u, n - 1, n - 1)", gallery)
        self.assertEqual(gallery.count("fn main()"), 1)

    def test_sampler_excludes_launcher_and_does_not_double_count(self):
        report = """Call graph:
    10 Thread_1
      10 start  (in dyld)
        10 __ulock_wait  (in kernel)
    10 Thread_2
      10 thread_start  (in pthread)
        9 outer  (in worker)
        ! 6 inner  (in worker)
        ! : 2 alloc  (in worker)
        1 inner  (in worker)
Total number in stack
        8 unrelated  (in worker)
"""
        self.assertEqual(sampling.leaves(report), {"outer": 3, "inner": 5, "alloc": 2})
        with self.assertRaises(ValueError):
            sampling.leaves(report.replace("6 inner", "12 inner"))

    def test_baseline_comparison_rejects_input_or_output_drift(self):
        row = {key: {"sha256": "ok"} for key in ("source", "frame", "result")}
        receipt = {"numeric": {"rows": {}}, "workers": {"core": row}}
        for key in row:
            changed = copy.deepcopy(receipt)
            changed["workers"]["core"][key]["sha256"] = "different"
            with self.assertRaisesRegex(ValueError, key):
                perf.compare(receipt, changed)

    @patch.object(perf.lex, "process_cost", return_value=(100, None))
    def test_counters_are_distinct_and_leaks_fail(self, _cost):
        stats = b"""prism: 4 rc increments on cells
prism: 9 rc increments
prism: 6 cells allocated
prism: 0 cells leaked
"""
        reply = CompletedProcess([], 0, stdout=b"ok", stderr=stats)
        with patch.object(perf, "run", return_value=reply):
            row = perf.measure(["worker"], 1)
            self.assertEqual((row["increments"], row["cell_increments"]), (9, 4))
            self.assertIsNone(row["instructions"])
            reply.stderr = stats.replace(b"0 cells leaked", b"1 cells leaked")
            with self.assertRaisesRegex(ValueError, "leaked"):
                perf.measure(["worker"], 1)


if __name__ == "__main__":
    unittest.main()
