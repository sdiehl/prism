"""Contract checks for the generated numeric workloads."""

import unittest

import bootstrap_loops as loops


class Workloads(unittest.TestCase):
    def test_for_keeps_setup_and_the_pivot_check(self):
        rows = {name: source for name, source, _ in loops.lu()}
        direct, counted = rows["lu-direct"], rows["lu-for"]
        self.assertEqual(direct.split("fn lu(")[0], counted.split("fn lu(")[0])
        self.assertEqual(counted.count(" in srange("), 6)
        self.assertIn("throw Singular(j)", counted)
        self.assertNotIn("throw Singular(j)", direct)
        with self.assertRaises(ValueError):
            loops.counted(direct.replace("while k < n", "while k <= n"))

    def test_gallery_lu_keeps_flat_input_and_result_coordinate(self):
        rows = {name: source for name, source, _ in loops.lu()}
        flat, gallery = rows["lu-throw"], rows["lu-matrix"]
        setup = flat[flat.index("fn matrix("):flat.index("fn identity_perm(")]
        self.assertIn(setup.replace("grid(100, 100, 0.0)", "zeros(n, n)"), gallery)
        self.assertIn("lu(a)", gallery)
        self.assertIn("u[n - 1, n - 1]", gallery)
        self.assertEqual(gallery.count("fn main()"), 1)


if __name__ == "__main__":
    unittest.main()
