"""Affected modules remain a prediction, even for failing tests."""
from collections import Counter
from contextlib import chdir
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import shadow_tests as shadow


class ShadowTests(unittest.TestCase):
    def test_transitive_cycle_and_unknown(self):
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("src").mkdir()
            Path("tests").mkdir()
            a, b = Path("src/A.pr"), Path("src/B.pr")
            a.write_text("import B (..)")
            b.write_text("import A (..)")
            t, other = Path("tests/Uses.pr"), Path("tests/Other.pr")
            t.write_text("import B (..)")
            other.write_text("")
            paths = {t, other}
            self.assertEqual(shadow.prediction(paths, {a})[0], {t})
            self.assertEqual(shadow.prediction(paths, {other})[0], {other})
            for unknown in (set(), {Path("prism.pr")}, {Path("src/Deleted.pr")}):
                self.assertEqual(shadow.prediction(paths, unknown)[0], paths)
            a.write_text("import Missing (..)")
            self.assertEqual(shadow.prediction(paths, {a})[0], paths)

    def test_missing_outcome_is_not_success(self):
        with patch.object(shadow, "events", return_value=[
                (dict(event="suite_finished", infrastructure_failed=0), 1),
                (dict(event="exit", status=0), 2)]):
            with self.assertRaises(RuntimeError):
                shadow.observe([], [(Path("A.pr"), Counter(["x"]))], set())
