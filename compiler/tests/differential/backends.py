"""Hold every code generator to the same observations on core fixtures and ABI cases.

Each fixture is built once per route by an installed toolchain and run with no
input. The routes must agree on the exit code and on both output streams. A
route is a name and the flags that select it, so a new code generator joins
the comparison by adding one entry.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "fixtures/core"
HOST = ROOT / "target/standalone/bin/prism"
# The first route is the reference the others are compared with.
ROUTES = {"llvm": [], "native-stack": ["--backend", "native-stack"],
          "native": ["--backend", "native"]}
BUILD_SECONDS = 300
RUN_SECONDS = 60
WORKERS = 4
TAIL = 400


def observe(host, source, route, flags, work, *, leaks=False):
    """Build one fixture on one route and return what running it shows."""
    binary = work / f"{source.stem}.{route}"
    # An unsaved build must never claim a pre-existing sibling object.
    sibling = Path(f"{binary}.o")
    sibling.write_bytes(b"keep")
    built = subprocess.run([host, "build", *flags, source, "-o", binary], cwd=work,
                           capture_output=True, text=True, errors="replace",
                           timeout=BUILD_SECONDS)
    if built.returncode != 0:
        return "build failed", (built.stdout + built.stderr)[-TAIL:]
    if not sibling.is_file() or sibling.read_bytes() != b"keep":
        return "overwrote sibling object", str(sibling)
    if "--verify-opt" in flags and not re.search(r"^verify-opt \w+ bounded=\d+ skipped=\d+", built.stderr, re.M):
        return "missing optimizer verification", built.stderr[-TAIL:]
    env = dict(os.environ, PRISM_CHECK_LEAKS="1") if leaks else None
    ran = subprocess.run([binary], cwd=work, env=env, stdin=subprocess.DEVNULL,
                         capture_output=True, timeout=RUN_SECONDS)
    if leaks and (ran.returncode or ran.stderr != b"prism: 0 cells leaked\n"):
        return "runtime failure or leak", (ran.returncode, ran.stderr[-TAIL:])
    return "ran", (ran.returncode, ran.stdout, b"" if leaks else ran.stderr)


def optimization_routes():
    yield "baseline", ["-O0", "--backend-opt", "0"]
    for name, backend in ROUTES.items():
        for general in (False, True):
            flags = ["-O2", *backend]
            if general:
                flags.append("--general")
            elif name == "llvm":
                flags.append("--verify-opt")
            yield name + ("-general" if general else ""), flags


def compare(host, source, work, optimization=False):
    """Return the complaints about one fixture, none when the routes agree."""
    seen = {}
    expected = source.with_suffix(".stdout")
    routes = dict(optimization_routes()) if optimization else dict(ROUTES)
    if expected.is_file() and not optimization:
        # A callback may return a pending command under general lowering.
        routes.update({f"{r}-general": [*flags, "--general"] for r, flags in ROUTES.items()})
    for route, flags in routes.items():
        try:
            seen[route] = observe(host, source, route, flags, work, leaks=optimization)
        except subprocess.TimeoutExpired as late:
            seen[route] = ("timed out", str(late.cmd[0]))
    reference, *others = routes
    problems = [f"{source.name}: {route} {state}: {detail}"
                for route, (state, detail) in seen.items() if state != "ran"]
    if problems:
        return problems
    # Shared runtime bugs can give every backend the same wrong answer.
    if expected.is_file():
        wanted = (0, expected.read_bytes(), b"")
        return [f"{source.name}: {route} expected {wanted!r}, got {detail!r}"[:TAIL]
                for route, (_, detail) in seen.items() if detail != wanted]
    return [f"{source.name}: {route} differs from {reference}: "
            f"{seen[route][1]!r} against {seen[reference][1]!r}"[:TAIL]
            for route in others if seen[route] != seen[reference]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path, nargs="?", default=HOST,
                        help="installed prism, as made by just standalone")
    parser.add_argument("cases", nargs="*", help="fixture names, all when omitted")
    parser.add_argument("--optimization", action="store_true",
                        help="check optimizer passes, lowering modes and leak balances against O0")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) not in (
            ("Darwin", "arm64"), ("Linux", "aarch64"), ("Linux", "arm64"), ("Linux", "x86_64")):
        if args.optimization:
            raise SystemExit("unsupported host for optimization qualification")
        print("skipped: the native route requires macOS arm64 or Linux arm64/x86-64")
        return 0
    host = args.host.resolve()
    if not host.is_file():
        raise SystemExit(f"no toolchain at {host}: run just standalone")
    if args.optimization:
        sources = []
        for suite in ("optimizer", "lowering"):
            fixtures = sorted((ROOT / "tests" / suite / "cases").glob("*.pr"))
            if not fixtures:
                raise SystemExit(f"missing {suite} cases")
            sources.extend(fixtures)
    else:
        sources = sorted(FIXTURES.glob("*.pr"))
        sources.extend(sorted((ROOT / "tests/machine/cases").glob("*.pr")))
    if args.cases:
        wanted = set(args.cases)
        missing = wanted - {source.stem for source in sources}
        if missing:
            raise SystemExit(f"unknown fixtures: {', '.join(sorted(missing))}")
        sources = [source for source in sources if source.stem in wanted]
    if len({source.stem for source in sources}) != len(sources):
        raise SystemExit("ambiguous fixture name")
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(WORKERS) as pool:
        work = Path(tmp)
        results = list(pool.map(lambda source: compare(host, source, work, args.optimization), sources))
    problems = [problem for result in results for problem in result]
    for problem in problems:
        print(problem, file=sys.stderr)
    agreed = sum(not result for result in results)
    print(f"{agreed} of {len(sources)} fixtures agree across {', '.join(ROUTES)}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
