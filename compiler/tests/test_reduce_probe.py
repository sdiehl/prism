"""Only repeatable observational disagreements are eligible for reduction."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent / "differential"))
import reduce_probe as probe


class Reduction(unittest.TestCase):
    def test_signature(self):
        a = dict(status=1, codes=["E1022"], stdout="", stderr="a")
        b = dict(a, stderr="b")
        reason = probe.signature([a, b])
        self.assertTrue(reason)
        self.assertEqual(reason, probe.signature([a, dict(b, stderr="shorter")]))
        self.assertNotEqual(reason, probe.signature([a, dict(b, codes=["E7100"])]))
        self.assertNotEqual(reason, probe.signature([a, dict(b, status=2)]))
        self.assertFalse(probe.signature([a, a]))
        self.assertIsNone(probe.signature([a, None]))

    def test_fresh_directories(self):
        cmd = [sys.executable, "-c",
               "from pathlib import Path; print(Path.cwd()); Path('new').touch(exist_ok=False)"]
        left, right = [probe.observe(cmd, "Main.pr", b"", {}, 5) for _ in range(2)]
        self.assertEqual(left["status"], 0)
        self.assertEqual(left, right)

    def test_failed_tools_are_inconclusive(self):
        for cmd in (["/no/such/compiler"], [sys.executable, "-c", "exit(137)"]):
            self.assertIsNone(probe.observe(cmd, "Main.pr", b"", {}, 2))


if __name__ == "__main__":
    unittest.main()
