"""Installation checks are independent of structural LLVM comparisons."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benches"))
from assembly import exercise, phase_times


class Assembly(unittest.TestCase):
    def test_phase_rows_ignore_other_diagnostics(self):
        with TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.err"
            log.write_text("warning\nphase\tparse\t2.5ms\tcold\nphase\nlost\n"
                           "phase\tlower.effects\t100.0ms\tcold\n")
            self.assertEqual(phase_times(log), {"parse": 2.5, "lower.effects": 100.0})

    def test_assembled_compiler_must_execute_correctly(self):
        for version, answer, error in [(b"old", b"", "version"),
                                       (b"prism 1\n", b"wrong", "wrong answer")]:
            with self.subTest(error), TemporaryDirectory() as tmp:
                root = Path(tmp)
                with patch("assembly.subprocess.check_output", side_effect=[version, b"", answer]):
                    with self.assertRaisesRegex(ValueError, error):
                        exercise(root / "image", {}, root, "1")
