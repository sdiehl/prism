"""Replay trusted historical disagreements. Record refusals separately from executions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from native_matrix import PACKAGE, PRISM, ROUTES, RUN, digest, observe
from qualification import tools

CASES = Path(__file__).resolve().parents[1] / "tests/faults"


def cases():
    yield from sorted(CASES.glob("*.pr"))
    yield from sorted((CASES / "replay").glob("*.pr.in"))
    for name in ("mask", "named_handlers", "noescape", "rollback", "rewrite_strategies"):
        yield RUN / (name + ".pr")
    for name in ("cleanup_resume_stored", "derive_traverse"):
        yield PRISM / "tests/fixtures/tier_cross" / (name + ".pr")


def verdict(rows):
    if any(r.get("kind") in ("signal", "timeout", "inconclusive") for r in rows.values()):
        return "inconclusive"
    if rows["prism"] != rows["general"] or rows["rust"] != rows["cells"]:
        return "route disagreement"
    if all(r.get("status") == 0 for r in rows.values()):
        return "agree" if all(r == rows["interp"] for r in rows.values()) else "output disagreement"
    return "blocked" if all("status" not in r for r in rows.values()) else "acceptance disagreement"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    args.reference, args.host = args.reference.resolve(), args.host.resolve()
    args.output.mkdir(parents=True)
    args.observer = args.output.resolve() / "observe"
    args.ir_levels = ()
    subprocess.run([args.reference, PACKAGE / "tools/Observe.pr", "-o", args.observer], check=True)
    report = {"tools": tools(args), "level": 2, "cases": {}}
    routes = ("interp", *ROUTES)
    with ThreadPoolExecutor(args.jobs) as pool:
        for path in cases():
            rows = dict(zip(routes, pool.map(lambda k: observe(args, path, k + "-2"), routes)))
            key = path.name.removesuffix(".in")
            report["cases"][key] = dict(source=digest(path.read_bytes()), verdict=verdict(rows), results=rows)
            print(key, verdict(rows), flush=True)
            (args.output / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
