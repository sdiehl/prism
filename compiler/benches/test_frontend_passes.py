"""Check pass boundaries, missing evidence and parent/worker accounting."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from frontend_passes import DRIVER, FIELDS, instrument, instrument_phases, labels, parse, summarize


class FrontendPasses(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)

    def test_repeated_request(self):
        src, dest = self.root / "in.ll", self.root / "out.ll"
        names = dict.fromkeys(fn.replace(".", "Zd") for _, fn in DRIVER)
        src.write_text("".join(f"define i64 @prismfn_{name}() {{\nentry:\n  ret i64 0\n}}\n"
                               for name in names))
        instrument(src, dest, driver=True)
        result = dest.read_text()
        self.assertIn("@frontend_mark(i64 1, i64 1)", result)
        self.assertIn("@frontend_mark(i64 2, i64 2)", result)
        src.write_text("")
        with self.assertRaises(ValueError):
            instrument(src, dest, driver=True)

    def test_group_probe_requires_both_boundaries(self):
        src, dest = self.root / "in.ll", self.root / "out.ll"
        start = "define i64 @prismfn_InferZdProjectZdcheck_group(i64 %arg0, i64 %arg1, i64 %arg2)"
        end = "define i64 @prismfn_InferZdProjectZdemit_project(i64 %arg0)"
        body = " {\nentry:\n  ret i64 0\n}\n"
        src.write_text(start + body + end + body)
        instrument_phases(src, dest, [], [], [], groups=True)
        self.assertIn("call void @frontend_group(i64 %arg1)", dest.read_text())
        self.assertIn("call void @frontend_group(i64 0)", dest.read_text())
        finish = "define i64 @prismfn_InferZdProjectZdfinish_project(i64 %arg0)"
        src.write_text(start + body + finish + body + end + body)
        instrument_phases(src, dest, ["audit"], [], [("audit", "Infer.Project.finish_project", ["audit"])],
                          groups=True)
        result = dest.read_text()
        self.assertLess(result.index("call void @frontend_group(i64 0)"), result.index(end))
        for broken in (start + body, start.replace("%arg1", "%other") + body + end + body):
            src.write_text(broken)
            with self.assertRaises(ValueError):
                instrument_phases(src, dest, [], [], [], groups=True)

    def test_counter_drift(self):
        path = self.root / "worker"
        marks = [f"begin {i}" for i in range(1, len(labels(True)))]
        rows = [f"pass {i} 1 1 8 2 3" for i in range(len(labels(True)))]
        count = len(rows)
        totals = (count, 8 * count, 2 * count, 3 * count)
        stats = ["prism: 0 cells leaked"] + [
            f"prism: {value} {key}" for value, key in zip(
                totals,
                ("cells allocated", "cell bytes allocated", "rc increments", "rc decrements"))]
        expected = dict(zip(FIELDS, totals, strict=True))
        path.write_text("\n".join(marks + rows + stats))
        self.assertEqual(len(parse(path, "driver", expected, False)), count)
        with self.assertRaises(ValueError):
            parse(path, "driver", dict(expected, cells=count + 1), False)
        for broken in [marks[::-1] + rows, marks + rows[1:], marks + rows + rows]:
            path.write_text("\n".join(broken + stats))
            with self.assertRaises(ValueError):
                parse(path, "driver", expected, False)

    def test_requests_include_child_duration_only(self):
        def row(seconds):
            return dict(seconds=seconds, **dict.fromkeys(FIELDS, 1))

        unit = {"config": {"read": row(2)}, "native": {"parse": row(5)},
                "driver": dict(startup=row(1), config_request=row(3), native_request=row(6),
                               transfer=row(1), emission=row(99), linker=row(99))}
        result = summarize({"frontend": unit, "compiler": unit}, True)
        self.assertEqual(result["driver_requests"]["seconds"], 6)
        self.assertEqual(sum(r["seconds"] for r in result.values()), 22)
        self.assertEqual(sum(r["cells"] for r in result.values()), 12)
        self.assertNotIn("seconds", summarize({"compiler": unit}, False)["manifest"])


if __name__ == "__main__":
    unittest.main()
