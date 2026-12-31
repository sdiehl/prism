"""Exercise the trusted judge against a supplied split installation."""

from pathlib import Path
import sys
import unittest
from tempfile import TemporaryDirectory

import judge

IMAGE = Path(sys.argv[1]).resolve() if __name__ == "__main__" else None


def proposal(body):
    return (judge.HEADER + "\n" + body + "\n").encode()


class Boundary(unittest.TestCase):
    def test_changed_reference(self):
        with TemporaryDirectory() as tmp:
            image = Path(tmp)
            library = image / "lib/std/Data/List.pr"
            library.parent.mkdir(parents=True)
            library.write_text("pub fn append(xs, ys) = xs")
            with self.assertRaisesRegex(ValueError, "reference library changed"):
                judge.judge(image, proposal("  xs"))

    def test_reject_other_inputs(self):
        for raw in [b"x" * (judge.LIMIT + 1), proposal("  xs\nfn main() = 0"), b""]:
            with self.assertRaises(ValueError):
                judge.source(raw)


@unittest.skipUnless(IMAGE, "pass the recovered image to test_helper.py")
class Kernel(unittest.TestCase):
    def test_empty_right(self):
        raw = (judge.HERE.parent / "proposals/empty-right.pr").read_bytes()
        self.assertEqual(judge.judge(IMAGE, raw)["verdict"], "proved")

    def test_lost_suffix(self):
        result = judge.judge(IMAGE, proposal("  xs"))
        self.assertEqual(result["verdict"], "refuted")
        self.assertEqual(result["witness"], dict(left=[], right=[0], expected=[0]))

    def test_passing_examples_is_insufficient(self):
        # No held-out suffix has length three. The induction must still fail.
        raw = proposal("""  match ys of
    _ :: _ :: _ :: _ => xs
    _ =>
      match xs of
        [] => ys
        x :: rest => Cons(x, candidate(rest, ys))""")
        with self.assertRaisesRegex(ValueError, "Proof.lean:"):
            judge.judge(IMAGE, raw)


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]])
