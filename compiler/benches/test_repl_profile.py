"""Phase accounting must catch missing or repeated evaluation."""
import unittest

from repl_profile import CASES, STAGES, answers, parse


class ReplProfile(unittest.TestCase):
    def test_effects_run_once(self):
        lines = ["prism test"]
        for n in (1000, 1000, 100, 100):
            lines.append(f"{list(range(1, n + 1))} : List(Int)")
        lines.extend(["42 : Int", "43 : Int", "43 : Int"])
        for word in ("foo", "Hello world", "Hello world"):
            lines.extend([word, "() : Unit ! {IO}"])
        answers("\n".join(lines).encode())
        for extra in ([], ["Hello world", "Hello world"]):
            with self.assertRaises(ValueError):
                answers("\n".join(lines[:-2] + extra + lines[-1:]).encode())

    def test_hits_and_totals(self):
        ids = [0, 63]
        for i, (name, _, _) in enumerate(CASES):
            for j, stage in enumerate(STAGES):
                if not (name.startswith("repeat") and stage == "elaborate"):
                    ids.append(1 + i * len(STAGES) + j)
        rows = [f"phase {i} 100 10 64 1 0 0 1" for i in ids]
        rows += [f"prism: {len(ids)} cells allocated", f"prism: {64 * len(ids)} cell bytes allocated"]
        result = parse("\n".join(rows))
        self.assertNotIn("elaborate", result["repeat range"])
        self.assertEqual(result["first range"]["render"]["cells"], 1)
        for bad in (rows[1:], rows + rows[:1], rows[:-1]):
            with self.assertRaises(ValueError):
                parse("\n".join(bad))
