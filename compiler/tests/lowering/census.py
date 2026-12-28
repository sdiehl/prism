"""Count static machine sites in saved captures. Never infer effects from binder names."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys


def constructor(t):
    return t.get("Return", {}).get("Ctor") if isinstance(t.get("Return", {}), dict) else None


def delivered(t):
    if "Binds" in t:
        return delivered(t["Binds"][-1])
    if "If" in t:
        return all(map(delivered, t["If"][1:]))
    if "Case" in t:
        arms = t["Case"][1]
        return bool(arms) and all(delivered(body) for _, body in arms)
    c = constructor(t)
    return bool(c and c[0] in ("$lower.returned", "$lower.suspended"))


def sites(tree, counts):
    if isinstance(tree, list):
        for item in tree:
            sites(item, counts)
    elif isinstance(tree, dict):
        c = constructor(tree)
        if c:
            name, _, fields = c
            if name in ("$lower.install", "$lower.bind"):
                action = fields[0]["Thunk"]["Lam"][1]
                counts[name] += 1
                if delivered(action):
                    counts[name + ".delivered"] += 1
                inner = constructor(action)
                if inner and inner[0] == "$lower.transfer":
                    counts[name + ".transfer"] += 1
            elif name == "$lower.transfer":
                counts[name] += 1
            elif name == "$lower.suspended":
                counts[name] += 1
                abort = fields[-1]
                if isinstance(abort, dict) and "Thunk" in abort:
                    result = constructor(abort["Thunk"]["Lam"][1])
                    if result and result[0] == "$lower.returned" and result[2] == ["Unit"]:
                        counts["empty_abort"] += 1
        if "App" in tree:
            counts["indirect"] += 1
        for item in tree.values():
            sites(item, counts)


def census(doc):
    counts = Counter()
    for fn in doc["core"]["fns"]:
        sites(fn["body"], counts)
    return counts


if __name__ == "__main__":
    frontend, lib, level, *paths = sys.argv[1:]
    for path in paths:
        cmd = [frontend, "machine-save", "--opt", level, "--lib", lib, path]
        data = subprocess.check_output(cmd, timeout=120)
        _, lowered, _ = data.split(b"\n", 2)
        print(json.dumps(dict(path=str(Path(path)), sites=census(json.loads(lowered)))), flush=True)
