"""Compare riscv64 cross builds with host builds, given a command to run them.

Each program is built once for the host and once per allocator for riscv64.
The runner receives the riscv64 executable as its last argument, for example
`qemu-riscv64 -L /usr/riscv64-linux-gnu`. Objects stay beside the executables,
so a runner may relink them.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
CASES = [ROOT / "tests/machine/cases", ROOT / "fixtures/core"]
TARGET = "riscv64-linux-gnu"
ALLOCATORS = ("native-stack", "native-scan")
BUILD_SECONDS = 300
RUN_SECONDS = 300
WORKERS = 4
TAIL = 400


def build(prism, source, binary, flags):
    done = subprocess.run([prism, "build", *flags, source, "-o", binary],
                          capture_output=True, text=True, errors="replace",
                          timeout=BUILD_SECONDS)
    if done.returncode:
        raise RuntimeError(f"build failed: {(done.stdout + done.stderr)[-TAIL:]}")


def observe(command, attempts):
    # Preserve files between a crash and its resume, never between routes.
    with TemporaryDirectory() as tmp:
        (Path(tmp) / "target").mkdir()
        results = []
        for _ in range(attempts):
            done = subprocess.run(command, cwd=tmp, stdin=subprocess.DEVNULL,
                                  capture_output=True, timeout=RUN_SECONDS)
            results.append((done.returncode, done.stdout, done.stderr))
        return results


def compare(prism, runner, source, work, extra):
    """Return the complaints about one program."""
    problems = []
    attempts = 2 if source.read_bytes().startswith(b"-- prism-example: attempts=2\n") else 1
    try:
        if runner:
            host = work / f"{source.stem}.host"
            build(prism, source, host, extra)
            wanted = observe([host], attempts)
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        return [f"{source.stem} host: {error}"]
    for backend in ALLOCATORS:
        binary = work / f"{source.stem}.{backend}"
        try:
            build(prism, source, binary,
                  ["--target", TARGET, "--backend", backend, "--save-temps", *extra])
            if not runner:
                continue
            found = observe([*runner, binary], attempts)
        except (RuntimeError, subprocess.TimeoutExpired) as error:
            problems.append(f"{source.stem} {backend}: {error}")
            continue
        if found != wanted:
            problems.append(f"{source.stem} {backend}: {found!r} against {wanted!r}"[:TAIL])
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path, help="installed prism with riscv64 archives")
    parser.add_argument("sources", nargs="*", type=Path, help="programs, all fixtures by default")
    parser.add_argument("--runner", default="", help="command that runs a riscv64 executable")
    parser.add_argument("--link-only", action="store_true", help="build without running")
    parser.add_argument("--general", action="store_true", help="use general effect lowering")
    parser.add_argument("--keep", type=Path, help="build here and keep the outputs")
    args = parser.parse_args()
    if bool(args.runner) == args.link_only:
        parser.error("give exactly one of --runner and --link-only")
    sources = args.sources or sorted(p for d in CASES for p in d.glob("*.pr"))
    runner = shlex.split(args.runner)
    if not sources or len({s.stem for s in sources}) != len(sources):
        parser.error("expected programs with distinct names")
    if not args.link_only:
        if not runner or not shutil.which(runner[0]):
            parser.error("missing runner executable")
        runner[0] = str(Path(shutil.which(runner[0])).absolute())
    extra = ["--general"] if args.general else []
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(WORKERS) as pool:
        work = (args.keep or Path(tmp)).resolve()
        if args.keep:
            work.mkdir(parents=True)
        results = list(pool.map(
            lambda s: compare(args.prism.resolve(), runner, s.resolve(), work, extra), sources))
    for problem in (p for found in results for p in found):
        print(problem, file=sys.stderr)
    verb = "agree with the host" if runner else "link"
    print(f"{sum(not found for found in results)} of {len(sources)} programs {verb}")
    return any(results)


if __name__ == "__main__":
    sys.exit(main())
