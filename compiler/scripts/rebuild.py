"""Measure clean stage-three rebuilds from a native or installed stage2 directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
from tempfile import mkdtemp
from threading import Event, Thread
from time import monotonic, sleep

from frozen_stage import copy_inputs, inputs, packaged, seat
from native_bootstrap import CC, OUT, PHASES, UNITS, compare, environment, link_tools, run_stage

COUNTERS = {"allocated_bytes": "cell bytes allocated", "cells": "cells allocated",
            "rc_inc": "rc increments", "rc_dec": "rc decrements"}


def counters(path):
    lines = path.read_text()
    if lines.count("prism: 0 cells leaked") != 1:
        raise ValueError(f"missing clean leak report in {path}")
    rows = {}
    for key, label in COUNTERS.items():
        matches = re.findall(r"^prism: (\d+) " + label + "$", lines, re.M)
        if len(matches) != 1:
            raise ValueError(f"{path}: expected one {label} counter, found {len(matches)}")
        rows[key] = int(matches[0])
    return rows


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def tree_digest(root):
    if root.is_file():
        return digest(root)
    files = [(str(p.relative_to(root)), str(p.readlink()) if p.is_symlink() else digest(p))
             for p in sorted(root.rglob("*")) if p.is_symlink() or p.is_file()]
    return hashlib.sha256(json.dumps(files).encode()).hexdigest()


def worker_counts(work, name):
    # Config evaluation can invoke the frontend once per package. Keep every
    # process separate so a second invocation cannot overwrite the first.
    logs = sorted(work.glob(f"{name}.worker.*"))
    calls = [{"mode": log.name.split(".")[2], "log": log.name, **counters(log)} for log in logs]
    if len([c for c in calls if c["mode"] in ("native", "machine-save")]) != 1:
        raise ValueError(f"expected one native frontend invocation for {name}")
    if (work / "prism.pr").is_file() and not any(c["mode"] == "config" for c in calls):
        raise ValueError("package configuration was not evaluated")
    return calls, {key: sum(c[key] for c in calls) for key in COUNTERS}


def observe(work, name, expected, stop, times):
    # Use the same monotonic clock as wait4 timing. Filesystem timestamps can
    # jump relative to it during sleep. Sample only the next outstanding file.
    for suffix, phase in PHASES[1:3]:
        path = work / (name + suffix)
        while not stop.is_set():
            if path.exists() and path.stat().st_size >= expected["outputs"][phase]["bytes"]:
                times.append(monotonic())
                break
            stop.wait(0.02)


def measure(work, env, cc, opt, name, source, expected, installed):
    env["WORKER_LOG"] = str(work / (name + ".worker"))
    stop = Event()
    times = []
    observer = Thread(target=observe, args=(work, name, expected, stop, times))
    observer.start()
    try:
        start = monotonic()
        record = run_stage(work, name, source, env, cc, opt, installed=installed)
    finally:
        stop.set()
        observer.join()
    compare(expected, record, name)
    # Sub-sample phases share a boundary. Never include output hashing in clang.
    end = start + record["seconds"]
    lowered, ir = [min(t, end) for t in (times + [end, end])[:2]]
    front, emit, link = lowered - start, ir - lowered, end - ir
    calls, worker = worker_counts(work, name)
    record.update(frontend_and_transfer_s=front, emit_and_write_s=emit, clang_s=link,
                  worker=worker, worker_calls=calls, driver=counters(work / (name + ".log")))
    return record


def trial(stage, work, tools, cc, opt, expected):
    work = copy_inputs(stage, work)
    (work / "bin").mkdir()
    for name in UNITS:
        shutil.copy2(stage / name, work / "bin" / name)
    wrapper = work / "bin/profile"
    wrapper.write_text('#!/bin/sh\nset -C\nexec bin/frontend "$@" 2>"$WORKER_LOG.$1.$$"\n')
    wrapper.chmod(0o755)
    env = environment(work, tools)
    env.update(PRISM_FRONTEND=str(wrapper), PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1", PRISM_CHECK_LEAKS="1")
    records = {}
    installed = (stage / "lib/packages").is_dir()
    for name, source in UNITS.items():
        if name == "compiler" and installed:
            source = "src/Compiler.pr"
        records[name] = measure(work, env, cc, opt, name, source, expected[name], installed)
    totals = {key: sum(r[role][key] for r in records.values() for role in ("worker", "driver"))
              for key in COUNTERS}
    for key in ("seconds", "cpu_seconds", "frontend_and_transfer_s", "emit_and_write_s", "clang_s"):
        totals[key] = round(sum(r[key] for r in records.values()), 3)
    totals["max_rss_bytes"] = max(r["max_rss_bytes"] for r in records.values())
    return {"units": records, "total": totals}


# Report competition from other builds, excluding this trial's subprocesses.
BUILD_TOOLS = re.compile(r"(?:cargo|rustc|clang(?:\+\+)?(?:-\d+)?|ld|lld|prism|frontend|compiler|cc1|observed|plain|[a-zA-Z0-9_-]+-[a-f0-9]{16})")
POLL_SECONDS = 2


def competitors(table, own):
    parents = {}
    tasks = {}
    for row in table.splitlines():
        pid, parent, cpu, cmd = row.strip().split(None, 3)
        parents[int(pid)] = int(parent)
        name = Path(cmd).name
        if name == "cargo" or (float(cpu) >= 1 and BUILD_TOOLS.fullmatch(name)):
            tasks[int(pid)] = name

    def related(pid):
        while pid in parents and pid > 1:
            if pid == own:
                return True
            pid = parents[pid]
        return False

    return sorted({cmd for pid, cmd in tasks.items() if not related(pid)})


def busy():
    table = subprocess.check_output(["ps", "-axo", "pid=,ppid=,pcpu=,comm="], text=True,
                                    env=dict(os.environ, LC_ALL="C"))
    return competitors(table, os.getpid())


def monitor(stop, seen):
    while not stop.wait(POLL_SECONDS):
        try:
            seen.update(busy())
        except Exception as error:
            seen.add(f"sampling failed: {error}")
            return


def quiet_trial(stage, work, tools, cc, opt, expected):
    if jobs := busy():
        print("waiting for", jobs, flush=True)
        while jobs:
            sleep(POLL_SECONDS)
            jobs = busy()
    stop, seen = Event(), set()
    thread = Thread(target=monitor, args=(stop, seen))
    thread.start()
    try:
        result = trial(stage, work, tools, cc, opt, expected)
    finally:
        stop.set()
        thread.join()
    seen.update(busy())
    return result, sorted(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage2", type=Path)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--opt", choices=["0", "2"], default="0")
    parser.add_argument("--idle", action="store_true",
                        help="wait for other builds and repeat overlapping samples")
    args = parser.parse_args()
    stage = seat(args.stage2)
    cc = shutil.which(CC)
    if args.runs < 1 or not cc:
        parser.error("need a positive run count and a C compiler")
    cc = os.path.abspath(cc)
    opt = "-O" + args.opt
    expected = {name: {"outputs": {phase: {"sha256": digest(stage / (name + suffix)),
                                          "bytes": (stage / (name + suffix)).stat().st_size}
                                   for suffix, phase in PHASES}} for name in UNITS}
    OUT.mkdir(parents=True, exist_ok=True)
    # Without a manifest, a trial under target/ could inherit the live project.
    run = Path(mkdtemp(prefix="rebuild-", dir=OUT if packaged(stage) else None)).resolve()
    root, paths = inputs(stage)
    print(run, flush=True)
    tools = link_tools(run)
    report = {"stage2": str(stage), "host": platform.platform(), "machine": platform.machine(),
              "cc": cc, "version": subprocess.check_output([cc, "--version"], text=True),
              "opt": opt, "expected": expected, "runs": [],
              "inputs": {str(p.relative_to(root)): tree_digest(p) for p in paths}}
    report.update(idle=args.idle, excluded=[])
    attempt = 0
    while len(report["runs"]) < args.runs:
        attempt += 1
        work = run / f"run-{attempt}"
        if args.idle:
            row, jobs = quiet_trial(stage, work, tools, cc, opt, expected)
            if jobs:
                print("excluded overlapping run", attempt, jobs, flush=True)
                report["excluded"].append(dict(attempt=attempt, tools=jobs, total=row["total"]))
                (run / "report.json").write_text(json.dumps(report, indent=2) + "\n")
                shutil.rmtree(work)
                continue
        else:
            row = trial(stage, work, tools, cc, opt, expected)
        row["attempt"] = attempt
        report["runs"].append(row)
        report["median"] = {key: median(r["total"][key] for r in report["runs"])
                            for key in row["total"]}
        (run / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print("median", report["median"], flush=True)
    times = [r["total"]["seconds"] for r in report["runs"]]
    print(f"{len(times)} runs: {min(times):.3f}..{max(times):.3f}s, median {median(times):.3f}s")


if __name__ == "__main__":
    main()
