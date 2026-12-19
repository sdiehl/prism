#!/usr/bin/env python3
"""Find the first divergent pass, including transient (nonmonotone) failures."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

MARK = b"prism-fuel\t"
TIMEOUT = 90


def run(command, env):
    return subprocess.run(command, capture_output=True, env=env, stdin=subprocess.DEVNULL,
                          timeout=TIMEOUT, check=False)


def scan(probe, reference):
    # A later pass may undo the fault, so binary search alone is unsound.
    budget = 0
    while True:
        observation, passes = probe(budget)
        if observation != reference:
            name = passes[-1] if passes else "mandatory lowering"
            raise ValueError(f"first divergence at fuel {budget} ({name})\n"
                             f"expected {reference!r}\nobserved {observation!r}")
        if len(passes) < budget:
            return len(passes)
        budget += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("expected", nargs="?", type=Path, help="optional stdout golden")
    parser.add_argument("--prism", default="target/release/prism")
    args = parser.parse_args()
    env = dict(os.environ, PRISM_COMPILER_CACHE="0")
    env.pop("PRISM_PASS_FUEL", None)
    with tempfile.TemporaryDirectory() as tmp:
        tape = Path(tmp) / "reference.replay"
        exe = Path(tmp) / "program"
        ref = run([args.prism, "run", "--record", tape, args.program], env)
        if not tape.exists():
            raise ValueError(ref.stderr.decode(errors="replace"))
        if args.expected and ref.stdout != args.expected.read_bytes():
            raise ValueError("interpreter disagrees with expected stdout")

        def probe(budget):
            build = run([args.prism, args.program, "-o", exe],
                        dict(env, PRISM_PASS_FUEL=str(budget)))
            if build.returncode:
                raise ValueError(f"build failed at fuel {budget}: "
                                 + build.stderr.decode(errors="replace"))
            passes = [line[len(MARK):].decode() for line in build.stderr.splitlines()
                      if line.startswith(MARK)]
            if budget and not passes:
                raise ValueError("no fuel markers, rebuild the compiler with pass fuel")
            try:
                native = run([exe], env)
            except subprocess.TimeoutExpired as error:
                raise ValueError(f"timeout at fuel {budget} ({passes[-1:]})") from error
            return (native.stdout, native.returncode), passes

        count = scan(probe, (ref.stdout, ref.returncode))
        print(f"{args.program}: agreement through all {count} passes")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc))
