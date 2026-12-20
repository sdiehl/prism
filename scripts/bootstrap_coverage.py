"""Compare every stdlib and checker source, including partial results."""

from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "target/release/prism"
STDLIB = "lib/std"
# These declarations require a module namespace even under the Rust checker.
# Arena.Cell is nominal and Json.encode must coexist with Wire's class method.
LIBRARIES = {f"{STDLIB}/Arena.pr", f"{STDLIB}/Json.pr"}


def invoke(*args):
    return subprocess.run(
        [CLI, *args],
        cwd=ROOT,
        env=dict(os.environ, PRISM_TOOL_PACKAGES_ROOT=str(ROOT / "packages"), PRISM_QUIET="1"),
        capture_output=True,
        text=True,
    )


def compare(paths, *options):
    # A disagreement still emits a complete batch. A failed artifact decode
    # aborts the batch. Isolate it without discarding unrelated results.
    result = invoke("bootstrap", "check", "--native", "--json", *options, *paths)
    if not result.stdout.strip():
        if len(paths) == 1:
            yield dict(source=paths[0], status="failed", error=result.stderr.strip())
            return
        middle = len(paths) // 2
        yield from compare(paths[:middle], *options)
        yield from compare(paths[middle:], *options)
        return
    reports = json.loads(result.stdout)
    if isinstance(reports, dict):
        reports = [reports]
    if [report["source"] for report in reports] != paths:
        raise ValueError("missing or reordered checker results")
    if result.returncode and all(r["status"] == "parity" for r in reports):
        raise RuntimeError(result.stderr)
    yield from reports


def sweep():
    eligible = []
    libraries = []
    for root in (STDLIB, "packages/tc/src"):
        for path in sorted((ROOT / root).rglob("*.pr")):
            source = str(path.relative_to(ROOT))
            if source in LIBRARIES:
                libraries.append(source)
                continue
            checked = invoke("check", source)
            if checked.returncode:
                yield dict(source=source, status="rust-error", error=checked.stderr.strip())
            else:
                eligible.append(source)
    if set(libraries) != LIBRARIES:
        raise ValueError("missing library sources")
    yield from compare(libraries, "--library-root", STDLIB)
    if eligible:
        yield from compare(eligible)


def outcome(report):
    if report["status"] != "parity":
        return report["status"]
    coverage = report["coverage"]
    if report["unsupported"] or coverage["supported_nodes"] != coverage["total_nodes"]:
        return "partial"
    return "complete"


def main():
    counts = Counter()
    for report in sweep():
        status = outcome(report)
        counts[status] += 1
        print(status, report["source"], file=sys.stderr)
        print(json.dumps(report))
    print(dict(counts), file=sys.stderr)
    return int(not counts or set(counts) != {"complete"})


if __name__ == "__main__":
    sys.exit(main())
