"""Shard native test modules and check the successor reports every declared case."""
import argparse
from collections import Counter
from pathlib import Path
import re
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

DECLARATION = re.compile(r"^[ \t]*(?:pub\s+)?test\s+fn\s+([^\s(]+)", re.MULTILINE)


# Deep evaluator stacks and generated solver/optimizer laws run many inputs
# inside a single test. Keep a finite ceiling for those modules only.
STRESS_MODULES = {
    Path("tests/positive/EvaluateLaws.pr"),
    Path("tests/positive/SolveLaws.pr"),
    Path("tests/verification/OptimizerMetamorphic.pr"),
}
STRESS_STEPS = 500_000_000


def inventory():
    for root in (Path("src"), Path("tests")):
        for path in sorted(root.rglob("*.pr")):
            cases = DECLARATION.findall(path.read_text())
            if cases:
                yield path, Counter(cases)


def partitions(modules, size):
    # Keep the expensive stress allowance local to the three reviewed files.
    # The first small suite gives quick feedback before the large closures.
    if size == 1:
        for item in modules:
            yield [item]
        return
    ordinary = [item for item in modules if item[0] not in STRESS_MODULES]
    stress = [item for item in modules if item[0] in STRESS_MODULES]
    if len(ordinary) > size:
        first = min(ordinary, key=lambda item: item[0].stat().st_size)
        ordinary.remove(first)
        yield [first]
    for group in (ordinary, stress):
        for start in range(0, len(group), size):
            yield group[start:start + size]


def discovery(driver, modules):
    expected = Counter()
    for path, cases in modules:
        for name, count in cases.items():
            expected[f"{path.stem}::{name}"] += count
    for label in ("first", "repeat"):
        start = monotonic()
        output = subprocess.check_output([driver, "test", "--list", "--fail-if-no-tests"],
                                         text=True)
        elapsed = monotonic() - start
        actual = Counter(output.splitlines())
        if actual != expected:
            raise SystemExit(f"discovery missing {expected - actual}, unexpected {actual - expected}")
        print(f"{label} discovery: {elapsed:.2f}s for {sum(actual.values())} tests", flush=True)


def run(driver, shard, total, batch_size=1, profile=False, reuse=None):
    if not 1 <= shard <= total or batch_size <= 0:
        raise ValueError("expected a one-based shard and positive batch size")
    modules = list(inventory())
    if profile:
        discovery(driver, modules)
    start = monotonic()
    modules = modules[shard - 1::total]
    if not modules:
        raise ValueError("empty test shard")
    failed = []
    with TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "files"
        for number, batch in enumerate(partitions(modules, batch_size)):
            paths = [path for path, _ in batch]
            print(f"::group::{', '.join(map(str, paths))}", flush=True)
            if len(paths) == 1:
                selection = paths
            else:
                manifest.write_text("".join(f"{path}\n" for path in paths))
                selection = ["--files-from", manifest, "--batch-size", str(batch_size)]
            command = [driver, "test", *selection, "--backend-opt", "0"]
            if reuse:
                command.extend(["--reuse-tests", reuse])
            if paths[0] in STRESS_MODULES:
                command.extend(["--max-steps", str(STRESS_STEPS)])
            result = subprocess.run(command, stdout=subprocess.PIPE, text=True)
            if profile and number == 0:
                print(f"First report: {monotonic() - start:.2f}s")
            print(result.stdout, end="", flush=True)
            expected = Counter({f"ok {path} {name}": count for path, names in batch
                                for name, count in names.items()})
            actual = Counter(line for line in result.stdout.splitlines() if line.startswith("ok "))
            if result.returncode or actual != expected:
                print(f"exit {result.returncode}, missing {expected - actual}, "
                      f"unexpected {actual - expected}", file=sys.stderr)
                failed.extend(paths)
            print("::endgroup::", flush=True)
    if profile:
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"Peak child RSS: {rss / (1048576 if sys.platform == 'darwin' else 1024):.1f} MiB")
    if failed:
        raise SystemExit("Failed modules: " + ", ".join(map(str, failed)))
    print(f"Passed {sum(sum(c.values()) for _, c in modules)} tests in {len(modules)} modules "
          f"in {monotonic() - start:.2f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("shard", type=int)
    parser.add_argument("total", type=int)
    parser.add_argument("--batch-size", type=int, default=1)
    parser.add_argument("--profile", action="store_true", help="verify and time discovery and report peak child RSS")
    parser.add_argument("--reuse-tests", type=Path, help="private executable cache for local runs")
    args = parser.parse_args()
    run(args.driver.resolve(strict=True), args.shard, args.total, args.batch_size, args.profile, args.reuse_tests)
