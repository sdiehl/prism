"""Per-workload resource comparisons and isolated, alternating native measurements."""

import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from scoreboard import measure, scores
from native_matrix import environment, files, observation, prepare


COUNTERS = ("cells allocated", "cell bytes allocated", "calls", "cells", "inert")
PERFORMANCE = ("clean", "run", "rss", "size")


def costs(pair):
    """Compare absolute costs too. Zero reference allocations are common."""
    result = {}
    for key in COUNTERS:
        rust, prism = (pair[side][key] for side in ("rust", "prism"))
        result[key] = dict(rust=rust, prism=prism, delta=prism-rust,
                           ratio=prism/rust if rust else None, competitive=prism <= rust)
    return result


def verify_ir(tool, path):
    check = subprocess.run([tool, "-passes=verify", "-disable-output", path],
                           capture_output=True, timeout=90)
    return {"passed": check.returncode == 0, "diagnostic": check.stderr.decode(errors="replace")[-2000:]}


def sample(args, path, level, side, dest, expected):
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        prepare(path, cwd)
        env = dict(environment(tmp), PRISM_CC=args.cc)
        cli = [args.host, "build"] if side == "prism" else [args.reference]
        cmd = [*cli, "Input.pr", f"-O{level}", "--backend-opt", args.backend_opt, "-o", "program"]
        build = measure(cmd, cwd, env, dest, "build", timeout=120)
        before = files(cwd)
        run = measure(["./program"], cwd, env, dest, "run", timeout=5)
        actual = observation(path, cwd, before, run["exit"], (dest / "run.out").read_bytes().hex(),
                             (dest / "run.err").read_bytes().hex())
        if actual != expected:
            raise ValueError(f"{path.stem} {side} O{level}: timed execution disagreed")
        return dict(clean=build, run=run, rss=build["rss"], size=(cwd / "program").stat().st_size)


def performance(args, path, level, expected):
    root = args.output / "measurements" / path.stem / f"O{level}"
    pairs = []
    for i in range(args.runs):
        pair = {}
        for side in (("rust", "prism") if i % 2 == 0 else ("prism", "rust")):
            dest = root / f"{i}-{side}"
            dest.mkdir(parents=True)
            pair[side] = sample(args, path, level, side, dest, expected)
        pairs.append(pair)
        (root / "samples.json").write_text(json.dumps(pairs, indent=2) + "\n")
    return scores(pairs, {k: args.targets[k] for k in PERFORMANCE})


def summarize(rows, level, old=None):
    total = {side: {k: 0 for k in COUNTERS} for side in ("rust", "prism")}
    regressions, misses = {}, {}
    for name, levels in rows.items():
        row = levels[level]
        for side in total:
            for k in COUNTERS:
                total[side][k] += row["costs"][side][k]
        if old is not None:
            previous = old[name][level]
            if previous["source"] != row["source"]:
                raise ValueError(f"{name} {level}: baseline input changed")
            delta = {k: row["costs"]["prism"][k] - previous["costs"]["prism"][k] for k in COUNTERS}
            row["baseline_delta"] = delta
            worse = {k: v for k, v in delta.items() if v > 0}
            if worse:
                regressions[name] = worse
        missed = [k for k, metric in row.get("performance", {}).items() if not metric["within"]]
        if missed:
            misses[name] = missed
    return dict(totals=costs(total), regressions=regressions, misses=misses)
