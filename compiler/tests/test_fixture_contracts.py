"""Negative controls for the fixture gates."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import behavior
import fixture_contracts


class FixtureContracts(unittest.TestCase):
    def test_empty_duplicate_and_missing(self):
        rows = behavior.records("toolchain/templates")
        for broken in ([], rows[:-1], rows + rows[:1]):
            with self.assertRaises(ValueError):
                fixture_contracts.inventory(broken)

    def test_output_drift(self):
        read = behavior.records

        def altered(group):
            rows = read(group)
            if group == "programs/cases":
                case = next(row for row in rows if row["file"].endswith("/accum.pr"))
                case["stdout"] += "unexpected"
            return rows

        with patch.object(behavior, "records", altered):
            with self.assertRaisesRegex(ValueError, "interpreter oracle differs"):
                behavior.inventory()

    def test_example_output_drift(self):
        read = behavior.records

        def altered(group):
            rows = read(group)
            if group == "programs/examples":
                rows[0]["stdout"] = "lost example"
            return rows

        with patch.object(behavior, "records", altered):
            with self.assertRaisesRegex(ValueError, "interpreter oracle differs"):
                behavior.inventory()

    def test_unclassified_directory(self):
        source = Path("tests/cases/new-suite/program.pr")
        with patch.object(Path, "rglob", return_value=iter([source])):
            with self.assertRaisesRegex(ValueError, "unexpected fixture coverage"):
                behavior.inventory()
