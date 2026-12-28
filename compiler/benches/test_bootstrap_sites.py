"""Fast checks for the installed-driver allocation census."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from bootstrap_sites import instrument, owners, summarize, separate_guards

IR = """define i64 @first() {
  %a = call ptr @prism_alloc(i64 3)
  %b = call ptr @prism_reuse_alloc(i64 %token, i64 2)
}
define i64 @second() {
  %c = call ptr @prism_alloc_closure(i64 1)
}
"""
COUNTERS = """prism: 12 cells allocated
prism: 5 cells reused
"""


class Census(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name) / "plain.ll"
        self.output = Path(tmp.name) / "observed.ll"
        self.source.write_text(IR)
        self.sites = instrument(self.source, self.output)

    def test_stable_identity_and_tokens(self):
        first = self.output.read_bytes()
        self.assertEqual(self.sites, instrument(self.source, self.output))
        self.assertEqual(first, self.output.read_bytes())
        self.assertEqual(self.source.read_text(), IR)
        self.assertEqual([(s["function"], s["ordinal"]) for s in self.sites],
                         [("first", 0), ("first", 1), ("second", 0)])
        self.assertIn(b"@prism_observe_cell(i64 1, i64 %token)", first)

    def test_trace_lifted_sites_through_dense_tags(self):
        self.source.write_text("""define i64 @root() {
  %a = call ptr @prism_alloc_closure(i64 0)
  store i64 2, ptr %tag
}
define i64 @prismlam_7() {
  %b = call ptr @prism_alloc_closure(i64 1)
  store i64 1, ptr %tag
}
define i64 @prismap_1() {
    i64 1, label %closure.3
    i64 2, label %closure.7
}
""")
        self.assertEqual(owners(self.source), {"prismlam_3": "root", "prismlam_7": "root"})
        self.source.write_text(self.source.read_text().replace("@root()", "@prismlam_3()"))
        with self.assertRaisesRegex(ValueError, "cyclic"):
            owners(self.source)

    def test_guard_visits_are_not_allocations(self):
        self.source.write_text(IR.replace("  %c", """  call void @prism_rc_inc.word(i64 %x)
  call void @prism_rc_dec.word(i64 %x)
  call void @prism_rc_dec(i64 %x)
  %c"""))
        sites = instrument(self.source, self.output, trace_rc=True)
        rows = ["4 0", "7 5", "2 0", "3 0", "1 0"]
        allocs, samples, guards = separate_guards(sites, rows, {"second": "root"})
        self.assertEqual(guards, {"root": 5})
        self.assertEqual(allocs, self.sites)
        self.assertEqual(summarize(allocs, samples, COUNTERS)["fresh"], 7)
        with self.assertRaises(ValueError):
            separate_guards(sites, rows[:-1], {})

    def test_fresh_and_reuse(self):
        totals = summarize(self.sites, ["4 0", "7 5", "0 0"], COUNTERS)
        self.assertEqual(totals, dict(fresh=6, reused=5, misses=2,
                                      unattributed_fresh=6, unattributed_reused=0))
        self.assertEqual(self.sites[-1]["calls"], 0)

    def test_reject_invalid_counts(self):
        for rows in [[], ["1 0", "1 0"], ["1 0"] * 4, ["1 1", "1 0", "1 0"],
                     ["0 0", "1 2", "0 0"], ["13 0", "1 0", "1 0"]]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                summarize([s.copy() for s in self.sites], rows, COUNTERS)

    def test_reject_drift(self):
        for ir in ["", IR.replace("i64 3", "i64 %n"), IR.replace("i64 %token, ", "")]:
            self.source.write_text(ir)
            with self.assertRaises(ValueError):
                instrument(self.source, self.output)


if __name__ == "__main__":
    unittest.main()
