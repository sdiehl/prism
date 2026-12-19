"""Compare release compilers on the compile benchmark corpus using macOS time."""

import argparse
import os
from pathlib import Path
import re
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benches/compile.rs"
COUNTER = re.compile(rb"(\d+)\s+instructions retired")
PHASES = (("check",), ("dump", "llvm"))


def measure(binary, phase, source):
    proc = subprocess.run(
        ["/usr/bin/time", "-l", binary, *phase, source],
        cwd=ROOT,
        env=dict(os.environ, PRISM_COMPILER_CACHE="0"),
        check=True,
        capture_output=True,
    )
    count = COUNTER.search(proc.stderr)
    if count is None:
        raise SystemExit("macOS time -l did not report retired instructions")
    return int(count[1]), proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    corpus = BENCH.read_text().split("fn compile(")[0]
    sources = re.findall(r'include_str!\("\.\./(examples/[^"]+)"\)', corpus)
    if not sources:
        raise SystemExit("no compile benchmark inputs")
    binaries = [args.baseline.resolve(), args.candidate.resolve()]
    for phase in PHASES:
        totals = [0, 0]
        for source in sources:
            samples = [[], []]
            expected = None
            for run in range(args.runs):
                for i in (run % 2, 1 - run % 2):
                    count, output = measure(binaries[i], phase, source)
                    if expected is not None and output != expected:
                        raise SystemExit(f"{phase} output differs for {source}")
                    expected = output
                    samples[i].append(count)
            for i, counts in enumerate(samples):
                totals[i] += statistics.median(counts)
        delta = totals[1] / totals[0] - 1
        print(" ".join(phase), len(sources), *totals, f"{delta:+.2%}", flush=True)


if __name__ == "__main__":
    main()
