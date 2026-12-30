import unittest

import group_search as search


class GroupSearch(unittest.TestCase):
    def test_partitions(self):
        choices = search.enumeration()
        self.assertEqual(choices, [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]])
        for p in choices:
            self.assertCountEqual([name for group in search.groups(p) for name in group],
                                  [f"src/{m}.pr" for m in search.MODULES])
        for p in ([], [0], [1, 0, 0], [0, 2, 1], [0, True, 0], ["cmd", 0, 0], [0, 1, -1]):
            self.assertFalse(search.legal(p))

    def test_stale_success_and_missing_hit_rejected(self):
        log = "test executable hit key\nok src/Direct.pr direct\n42\n1 tests passed\n"
        case = ["src/Direct.pr"]
        self.assertTrue(search.check_output(log, case, [42], True))
        self.assertFalse(search.check_output(log, case, [43], True))
        self.assertFalse(search.check_output(log, case, [42], False))
