"""Predict affected compiler tests, always executing the entire inventory."""
import argparse
import errno
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from successor_tests import inventory, partitions, STRESS_MODULES, STRESS_STEPS

# Scope is existing module edits in this compiler package. Follow imports
# regardless of interface equality, including reexports and recursive groups.
IMPORT = re.compile(r"^\s*(?:pub\s+)?import\b(.*)$", re.M)
MODULE = re.compile(r"\s+([A-Z]\w*(?:\.[A-Z]\w*)*)(?=\s|\(|$)")


def prediction(paths, changes):
    sources = set(Path("src").rglob("*.pr"))
    if not changes or not changes <= sources | paths or not all(p.is_file() for p in changes):
        return paths, "unknown input"
    roots = [Path("src"), Path("../lib/std"), *Path("target/vendor").glob("*")]
    edges = {}
    for path in sources | paths:
        deps = set()
        for line in IMPORT.findall(path.read_text()):
            name = MODULE.match(line)
            if not name:
                return paths, f"unknown import in {path}"
            rel = Path(*name[1].split(".")).with_suffix(".pr")
            candidates = {d / rel for d in roots if (d / rel).is_file()}
            if not candidates:
                return paths, f"unresolved {name[1]}"
            deps.update(candidates)
        edges[path] = deps
    affected = set(changes)
    while more := {p for p, deps in edges.items() if deps & affected} - affected:
        affected.update(more)
    return paths & affected, "transitive imports"


def events(command):
    # A terminal makes the CLI line-buffer its JSON. Pipe buffering would
    # charge compilation to whichever test happened to flush the buffer.
    reader, writer = os.openpty()
    with os.fdopen(reader, "rb") as stream, os.fdopen(writer, "wb") as output:
        with subprocess.Popen(command, stdout=output) as proc:
            output.close()
            try:
                for line in stream:
                    yield json.loads(line), monotonic()
            except OSError as exc:
                if exc.errno != errno.EIO:  # Last PTY writer closed on Linux.
                    raise
    yield {"event": "exit", "status": proc.returncode}, monotonic()


def observe(command, batch, selected):
    owners = {f"{path.stem}::{name}": path for path, names in batch for name in names}
    expected = sum(sum(names.values()) for _, names in batch)
    if len(owners) != expected:
        raise ValueError("ambiguous case IDs")
    start = monotonic()
    active = None
    finished = False
    rows = {}
    for item, now in events(command):
        kind = item["event"]
        if kind == "test_started":
            if active or item["id"] in rows:
                raise ValueError(item)
            active, when = item["id"], now
        elif kind in ("test_passed", "test_failed", "test_skipped"):
            if active != item["id"]:
                raise ValueError(item)
            rows[active] = dict(outcome=kind, seconds=now-when, selected=owners[active] in selected)
            if kind == "test_failed":
                print(active, item["message"], file=sys.stderr)
            active = None
        elif kind == "suite_finished":
            finished = not item["infrastructure_failed"]
        elif kind == "exit":
            failed = any(r["outcome"] == "test_failed" for r in rows.values())
            if not finished or item["status"] != int(failed) or rows.keys() != owners.keys():
                raise RuntimeError(f"incomplete suite: {item}, missing {owners.keys()-rows.keys()}")
    return rows, now - start


def run(driver, changes, size):
    modules = list(inventory())
    if not modules or size < 1:
        raise ValueError("expected tests and a positive batch size")
    start = monotonic()
    selected, reason = prediction({p for p, _ in modules}, changes)
    planning = monotonic() - start
    print(reason, len(selected), "of", len(modules), "modules predicted", flush=True)
    rows = {}
    elapsed = 0
    with TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "files"
        for batch in partitions(modules, size):
            manifest.write_text("".join(f"{p}\n" for p, _ in batch))
            command = [driver, "test", "--files-from", manifest, "--batch-size", str(size),
                       "--backend-opt", "0", "--format", "json"]
            if batch[0][0] in STRESS_MODULES:
                command.extend(["--max-steps", str(STRESS_STEPS)])
            results, wall = observe(command, batch, selected)
            if rows.keys() & results.keys():
                raise ValueError("duplicate test IDs across batches")
            rows.update(results)
            elapsed += wall
            print(len(rows), "observations", flush=True)
    failed = [k for k, r in rows.items() if r["outcome"] == "test_failed"]
    return dict(changes=sorted(map(str, changes)), reason=reason, cases=rows, failures=failed,
                missed=[k for k in failed if not rows[k]["selected"]],
                planning_seconds=planning, full_seconds=elapsed,
                compilation_and_setup_seconds=elapsed-sum(r["seconds"] for r in rows.values()),
                avoidable_execution_seconds=sum(r["seconds"] for r in rows.values()
                                                if not r["selected"]), compilation_savings=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("changed", type=Path, nargs="+")
    parser.add_argument("--batch-size", type=int, default=12)
    args = parser.parse_args()
    report = run(args.driver.resolve(strict=True), set(args.changed), args.batch_size)
    with args.report.open("x") as f:
        json.dump(report, f, indent=2, sort_keys=True)
    print({k: v for k, v in report.items() if k != "cases"})
    sys.exit(int(bool(report["failures"])))
