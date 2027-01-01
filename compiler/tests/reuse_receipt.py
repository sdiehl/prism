"""Assertions over the checked-import worker's versioned receipt."""
import json


HITS = {"core hit", "body hit", "inference hit", "coverage hit"}
MISSES = {"miss: empty slot", "miss: evidence did not match"}


def hit(*names, kind=None):
    return dict.fromkeys(names, kind or "hit")


def miss(*names):
    return dict.fromkeys(names, "miss")


def clear_history(cache):
    # These tests own a private cache. Remove only diagnostic history so an
    # absent worker cannot accidentally pass on the previous build's report.
    for path in cache.glob("reuse-*.json"):
        path.unlink()


def receipt(cache):
    path, = cache.glob("reuse-*.json")
    report = json.loads(path.read_text())
    assert report["schema"] == "prism.checked-reuse/1", report["schema"]
    assert report["entry"] == "Main.pr", report["entry"]
    return report


def verify(cache, expected, unused=None):
    decisions = {}
    for row in receipt(cache)["modules"]:
        for name, action in row["decisions"].items():
            assert name not in decisions and name.startswith(row["module"] + "."), (name, row)
            decisions[name] = action
            if name in expected and action in MISSES:
                assert row["publication"] == "published", row
    for name, wanted in expected.items():
        actual = decisions.get(name)
        allowed = {"hit": HITS, "miss": MISSES}.get(wanted, {wanted})
        assert actual in allowed, (name, wanted, actual, decisions)
    if unused:
        assert unused not in decisions, (unused, decisions)
