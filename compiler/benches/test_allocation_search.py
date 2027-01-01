"""A hot allocation is an upper bound, never proof of an improvement."""
from copy import deepcopy
import unittest

from allocation_search import owner_costs, rank
from check_rewrite import targets


class Search(unittest.TestCase):
    def setUp(self):
        self.snapshot = dict(declarations={"f": dict(module="M")},
                             sources={"M": dict(file="src/M.pr", source="revision")})
        self.events = []
        sites, points, plans = [], [], []
        for i, (count, words, status) in enumerate([(3, 1, "missing_evidence"),
                                                  (2, 5, "missing_evidence"),
                                                  (9, 1, "reuse_attempt"),
                                                  (8, 1, "live_alias")]):
            site = dict(site=f"root/{i}", outcome=status)
            sites.append(dict(site, words=words, release="drop", later_use="alias", reason=status))
            points.append(dict(site, origin=["f", 5, 10], origin_id=str(i)))
            plans.append(dict(edited_body=str(i)) if i < 2 else None)
            self.events.append(dict(function="prismfn_f", ordinal=i, words=words, fresh=count,
                                    reused=0, kind="reuse_alloc" if i == 2 else "alloc"))
        self.entry = dict(symbol="prismfn_f", plans=plans,
                          coordinates=dict(sites=points, truncated=False),
                          report=dict(function="f", subject="revision", sites=sites, truncated=False))

    def evaluate(self):
        return rank(reversed(self.events), [self.entry], self.snapshot)

    def test_per_site_ceiling(self):
        result = self.evaluate()
        large, small = result["proposals"]
        self.assertEqual([large["ceiling_bytes"], small["ceiling_bytes"]], [128, 96])
        self.assertEqual(large["site"], "root/1")
        self.assertEqual(large["source"]["file"], "src/M.pr")
        missed, live = result["blocked"]
        self.assertEqual(missed["blocker"], "runtime uniqueness miss")
        self.assertEqual(live["later_use"], "alias")
        self.assertEqual(live["ceiling_bytes"], 0)

    def test_unmeasured_and_unlocated_sites_are_not_proposals(self):
        self.events[0]["fresh"] = 0
        self.snapshot["declarations"].clear()
        result = self.evaluate()
        self.assertEqual(result["proposals"], [])
        self.assertEqual(len(result["blocked"]), 3)

    def test_drift(self):
        for change in (dict(kind="reuse_alloc"), dict(words=6), dict(function="prismfn_g")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                original = self.events[0]
                self.events[0] = dict(original, **change)
                try:
                    self.evaluate()
                finally:
                    self.events[0] = original
        self.entry["coordinates"]["sites"].pop()
        with self.assertRaises(ValueError):
            self.evaluate()

    def test_lifted_costs_are_not_additional_proposals(self):
        samples = self.events + [dict(function="lambda", kind="alloc_closure", words=1, fresh=2)]
        owner, = owner_costs(samples, {"lambda": "prismfn_f"}, {"prismfn_f": "f"}, self.snapshot)
        self.assertEqual(owner["function"], "f")
        self.assertEqual(owner["closure_bytes"], 64)
        self.assertEqual(owner["missed_bytes"], 288)
        self.assertEqual(owner["fresh_bytes"], 96 + 128 + 288 + 256 + 64)
        self.assertEqual(len(rank(samples, [self.entry], self.snapshot)["proposals"]), 2)

    def test_keep_cold_plans_out_of_the_queue(self):
        self.events[0]["fresh"] = 0
        result = self.evaluate()
        self.assertEqual([row["site"] for row in result["proposals"]], ["root/1"])
        self.assertEqual(result["cold"][0]["ceiling_bytes"], 0)

    def test_truncated(self):
        self.entry["report"]["truncated"] = True
        self.assertEqual(self.evaluate()["truncated_fresh"], {"prismfn_f": 22})

    def test_replay_order(self):
        sites = deepcopy(self.entry["coordinates"]["sites"])
        for i, site in enumerate(sites):
            site["fresh_bytes"] = i + 1
        self.assertEqual(targets(dict(decision=dict(sites=sites))), [sites[1], sites[0]])


if __name__ == "__main__":
    unittest.main()
