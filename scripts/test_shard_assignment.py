import unittest

from test_shards import NATIVE_BINARY, assign


class ShardAssignment(unittest.TestCase):
    def test_concurrent_work_does_not_skew_the_serial_native_group(self):
        native = [(NATIVE_BINARY, str(i)) for i in range(4)]
        heavy = ("prism::differential", "relation")
        weights = {case: 1000 for case in native}
        weights[heavy] = 3000
        tests = [heavy, *native, ("prism::compiler", "new_test")]
        shards = assign(tests, weights, 2)
        self.assertEqual([sum(t in native for t in s) for s in shards], [2, 2])
        self.assertCountEqual([t for s in shards for t in s], tests)
        self.assertEqual(shards, assign(tests[::-1], weights, 2))


if __name__ == "__main__":
    unittest.main()
