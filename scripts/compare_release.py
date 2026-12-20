"""Compare pre-optimization identity and native dumps on the cost manifest."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

from bootstrap_check import TARGET
from lexperf import ROOT

MANIFEST = ROOT / "tests/cost_manifest.txt"
PHASES = ("core-hash", "lowered", "llvm")


def dump(binary, phase, source):
    result = subprocess.run(
        [binary, "dump", phase, source],
        cwd=ROOT,
        env=dict(os.environ, PRISM_COMPILER_CACHE="0", PRISM_QUIET="1"),
        capture_output=True,
    )
    if result.returncode or not result.stdout:
        raise RuntimeError(
            f"{binary} {phase} {source}: {result.stderr.decode(errors='replace')}"
        )
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=TARGET / "release/prism")
    parser.add_argument("--candidate", type=Path, default=ROOT / "target/release/prism")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    sources = [
        row.split("\t")[0]
        for row in MANIFEST.read_text().splitlines()
        if row and not row.startswith("#")
    ]
    if not sources or len(sources) != len(set(sources)):
        raise SystemExit("Empty or duplicate cost manifest entries")
    if args.baseline.samefile(args.candidate):
        raise SystemExit("Supply two distinct binaries")

    def compare(source):
        return [
            phase
            for phase in PHASES
            if dump(args.baseline, phase, source) != dump(args.candidate, phase, source)
        ]

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        changed = [
            (source, diff)
            for source, diff in zip(sources, workers.map(compare, sources))
            if diff
        ]
    for source, diff in changed:
        print(source, *diff)
    print(f"{len(sources)} programs, {len(changed)} changed ({', '.join(PHASES)})")
    return bool(changed)


if __name__ == "__main__":
    raise SystemExit(main())
