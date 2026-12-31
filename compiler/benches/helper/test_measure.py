"""Exercise the measurement boundary without rebuilding the compiler."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import ORDER, replacement, sample, search


class Measurement(unittest.TestCase):
    def test_replacement_scope(self):
        signature = search.judge.HEADER.replace("candidate(", "append(")
        before = "-- docs\n"
        after = "\n\nfn unrelated() = 1\n"
        library = before + signature + "\n  previous" + after
        for name in ORDER[1:]:
            raw = (search.PROPOSALS / (name + ".pr")).read_bytes()
            actual = replacement(library, raw)
            self.assertTrue(actual.startswith(before + signature))
            self.assertTrue(actual.endswith(after))
            self.assertIn("append(rest, ys)", actual)
            self.assertNotIn("candidate(", actual)
            with self.assertRaisesRegex(ValueError, "signature drift"):
                replacement(library.replace("xs :", "zs :"), raw)

    def test_require_complete_clean_run(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            exe = root / "frontend"
            for output, stderr, status in [
                ("output", "", 0),
                ("output", "prism: 1 cells leaked", 0),
                ("", "prism: 0 cells leaked", 0),
                ("output", "prism: 0 cells leaked", 1),
            ]:
                exe.write_text(
                    f"#!/bin/sh\nprintf '{output}'\necho '{stderr}' >&2\nexit {status}\n"
                )
                exe.chmod(0o700)
                with self.assertRaises(ValueError):
                    sample(exe, root, root, "Main.pr")


if __name__ == "__main__":
    unittest.main()
