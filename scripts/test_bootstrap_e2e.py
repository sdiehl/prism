"""Contract checks for end-to-end bootstrap measurements."""

import json
import unittest

import bootstrap_e2e as bench


class Measurements(unittest.TestCase):
    def test_batches_keep_library_context_and_cover_every_input_once(self):
        jobs = bench.batches()
        opts, names = jobs["library"][0]
        self.assertEqual(opts, ["--library-root", bench.STDLIB])
        self.assertEqual(set(names), bench.LIBRARIES)
        for group, root in [("library", bench.STDLIB), ("checker", bench.CHECKER)]:
            paths = [p for _, batch in jobs[group] for p in batch]
            self.assertEqual(sorted(paths), bench.sources(root))

    def test_partial_reordered_or_changed_reports_cannot_pass(self):
        report = dict(source="a", status="parity", unsupported=[],
                      coverage=dict(supported_nodes=1, total_nodes=1))
        raw = json.dumps(report).encode()
        self.assertNotEqual(bench.reports(raw, ["a"]), bench.reports(raw + b"\n", ["a"]))
        with self.assertRaises(ValueError):
            bench.reports(raw, ["b"])
        with self.assertRaises(ValueError):
            bench.reports(json.dumps(dict(report, unsupported=["x"])), ["a"])

    def test_probe_rejects_missing_and_out_of_order_marks(self):
        header = ["bootstrap-time\tworker_process\t7.0ms", "bootstrap-bytes\t12"]
        header.extend(f"bootstrap-time\t{k}\t0.0ms" for k in
                      bench.REQUIRED - {"worker_process"})
        rows = [f"bootstrap-mark\t{key}\t{i * 1000000}" for i, key in enumerate(bench.MARKS)]
        profile = bench.phase_report("\n".join(header + rows), 1)
        self.assertEqual(profile["worker_ms"]["inference"], 1)
        self.assertEqual(profile["worker_ms"]["launch_and_exit"], 2)
        with self.assertRaises(ValueError):
            bench.phase_report("\n".join(header[:-1] + rows), 1)
        for invalid in [rows[:-1], rows[::-1]]:
            with self.assertRaises(ValueError):
                bench.phase_report("\n".join(header + invalid), 1)

    def test_only_the_disposable_copy_has_timers(self):
        original = (bench.ROOT / bench.CHECKER / "Bootstrap.pr").read_text()
        probe = bench.probe_source(original)
        self.assertNotIn("bootstrap-mark", original)
        self.assertEqual(probe.count("bootstrap-mark"), len(bench.MARKS))
