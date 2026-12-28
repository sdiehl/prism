"""Replay trusted native matrix LLVM pairs against one runtime with RC counters."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from native_matrix import RUN, TRACE, checked_pair, digest, files, prepare

STATS = re.compile(rb"^prism: (\d+) (rc (?:in|de)crements(?: on cells)?)\n", re.M)


def counters(stderr):
    rows = STATS.findall(stderr)
    stats = {key.decode(): int(n) for n, key in rows}
    if len(rows) != 4 or len(stats) != 4:
        raise ValueError("missing or duplicate RC counters")
    total = stats["rc increments"] + stats["rc decrements"]
    cells = stats["rc increments on cells"] + stats["rc decrements on cells"]
    return STATS.sub(b"", stderr), dict(calls=total, cells=cells, inert=total - cells)


ALLOC = re.compile(rb"^prism: (\d+) (cells allocated|cell bytes allocated)\n", re.M)


def measure(ir, runtime, path, expected, *, allocations=False):
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        prepare(path, cwd)
        subprocess.run(["clang", "-O0", "-Wno-override-module", ir,
                        runtime / "libprism_rt.a", runtime / "libprism_libm.a",
                        "-lm", "-o", "program"], cwd=cwd, timeout=90, check=True)
        before = files(cwd)
        env = dict(PATH=os.environ["PATH"], HOME=tmp, TMPDIR=tmp, LC_ALL="C", TZ="UTC",
                   PRISM_RC_STATS="1")
        if allocations:
            env["PRISM_ALLOC_STATS"] = "1"
        run = subprocess.run(["./program"], cwd=cwd, capture_output=True, input=b"",
                             env=env, timeout=90)
        after = files(cwd)
        changes = {k: after.get(k) for k in before.keys() | after.keys()
                   if before.get(k) != after.get(k)}
        stderr, counts = counters(run.stderr)
        if allocations:
            stats = {key.decode(): int(n) for n, key in ALLOC.findall(stderr)}
            if len(stats) != 2 or len(ALLOC.findall(stderr)) != 2:
                raise ValueError("missing or duplicate allocation counters")
            counts.update(stats)
            stderr = ALLOC.sub(b"", stderr)
        if (run.returncode, run.stdout.hex(), stderr.hex(), changes) != (
                expected["status"], expected["stdout"], expected["stderr"], expected["files"]):
            raise ValueError(f"{ir}: execution changed under instrumentation")
        return counts


def audit(args, ir):
    name = ir.name.removesuffix(".rust.ll")
    path = TRACE if name == TRACE.stem else RUN / f"{name}.pr"
    case = checked_pair(args.matrix, name)
    if case["source"] != digest(path.read_bytes()):
        raise ValueError(f"{name}: source changed since matrix run")
    expected = case["observations"]["rust-1"]
    return name, {side: measure(args.matrix / f"{name}.{side}.ll", args.runtime, path, expected)
                  for side in ("rust", "prism")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("runtime", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    args.matrix = args.matrix.resolve()
    args.runtime = args.runtime.resolve()
    pairs = sorted(args.matrix.glob("*.rust.ll"))
    if not pairs or {p.name.replace(".rust.ll", ".prism.ll") for p in pairs} != {
            p.name for p in args.matrix.glob("*.prism.ll")}:
        parser.error("expected matching Rust and Prism LLVM dumps")
    with ThreadPoolExecutor(args.jobs) as pool:
        cases = dict(pool.map(lambda ir: audit(args, ir), pairs))
    totals = {side: sum((Counter(row[side]) for row in cases.values()), Counter())
              for side in ("rust", "prism")}
    print(json.dumps(dict(totals=totals, cases=cases), sort_keys=True))


if __name__ == "__main__":
    main()
