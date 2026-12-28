"""The pruning oracle owns offsets. A reducer must preserve the original failure."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent / "differential"))
import modules
import parity
sys.path.pop(0)


class Campaign(unittest.TestCase):
    def test_blank_preserves_utf8_offsets(self):
        text = "fn f() = 1\nfn g() = \"π\"\nfn main() = ()".encode()
        start = text.index(b"g()")
        result = modules.blank(text, start)
        self.assertEqual(len(result), len(text))
        self.assertEqual(result.index(b"fn main"), text.index(b"fn main"))
        self.assertEqual(result.splitlines()[1].strip(), b"")
        self.assertIsNone(modules.blank(result, start))
        self.assertIsNone(modules.blank(text, len(text)))

    def test_stop_before_erasing_main(self):
        counts = modules.Counter()
        with patch.object(modules, "disagreement", return_value=("rejected", ("E2000", 12, 13))):
            modules.trial(None, 0, ["", "fn main() = x"], None, counts)
        self.assertEqual(counts["discarded"], 1)
        self.assertFalse(counts["matched"])

    def test_missing_reference_cannot_pass_native(self):
        with patch.object(parity, "invoke", side_effect=FileNotFoundError):
            row = parity.measure("missing.pr", None, Path("/bin/prism"), None, None)
        self.assertFalse(row["checked"])
        self.assertFalse(row["elaborated"])
        self.assertIsNone(row["bridge"])
        self.assertIsNone(row["native"])

    def test_diagnostic_reduction_keeps_both_codes(self):
        first = ("diagnostic", (("E6000", 4, 7), ("E2000", 4, 7)))
        moved = ("diagnostic", (("E6000", 0, 3), ("E2000", 0, 3)))
        self.assertEqual(modules.signature(first), modules.signature(moved))
        self.assertNotEqual(modules.signature(first), modules.signature(
            ("diagnostic", (("E6000", 4, 7), None))))
