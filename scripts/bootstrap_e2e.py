"""Measure the Rust-authoritative bootstrap comparison, including native worker builds."""

from collections import Counter
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

from bootstrap_coverage import CLI, LIBRARIES, ROOT, STDLIB, outcome

REPETITIONS = 5
CHECKER = "packages/tc/src"


def sources(directory):
    return sorted(str(p.relative_to(ROOT)) for p in (ROOT / directory).rglob("*.pr"))


def batches():
    library = sources(STDLIB)
    if not LIBRARIES.issubset(library):
        raise ValueError("missing library-root inputs")
    return {
        "library": [
            (["--library-root", STDLIB], sorted(LIBRARIES)),
            ([], [p for p in library if p not in LIBRARIES]),
        ],
        "checker": [([], sources(CHECKER))],
    }


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def reports(raw, paths):
    data = json.loads(raw)
    if isinstance(data, dict):
        data = [data]
    if not paths or [r["source"] for r in data] != paths:
        raise ValueError("empty, missing or reordered reports")
    for report in data:
        if outcome(report) != "complete":
            raise ValueError(f"incomplete comparison for {report['source']}")
    return digest(raw)


def run(cli, env, options, paths):
    # Redirect to files so wait4 can collect per-invocation RSS without a pipe deadlock.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        cmd = [cli, "bootstrap", "check", "--native", "--json", *options, *paths]
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=out, stderr=err) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - start
        err.seek(0)
        log = err.read().decode()
        if proc.returncode:
            raise RuntimeError(f"{cmd[:5]} exited {proc.returncode}: {log}")
        out.seek(0)
        checksum = reports(out.read(), paths)
    rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    return elapsed, rss, checksum, log


def measure(cli, env, jobs, expected):
    total = peak = 0
    logs = []
    for options, paths in jobs:
        elapsed, rss, checksum, log = run(cli, env, options, paths)
        total += elapsed
        peak = max(peak, rss)
        logs.append(log)
        if expected.setdefault(paths[0], checksum) != checksum:
            raise ValueError(f"report bytes changed for batch starting with {paths[0]}")
    return {"wall_ms": total / 1e6, "peak_rss_bytes": peak}, "".join(logs)


# Timers give the worker an IO row, so place them in a disposable package.
# The measured sources and the ordinary worker never see the instrumentation.
MARKS = ("enter", "decoded", "prepared", "inferred", "evidence", "rendered")
WORKER_PHASES = ("decode", "dependencies", "inference", "evidence", "protocol")


def probe_source(text):
    def replace(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError(f"bootstrap timing anchor changed: {old!r}")
        text = text.replace(old, new)

    def stamp(name):
        return f'  eprintln("bootstrap-mark\\t{name}\\t{{prim_mono_now()}}")'

    replace(") : Result(Workbench, String) =", ") : Result(Workbench, String) ! {IO} =")
    replace(") : Workbench ! {Fresh} =", ") : Workbench ! {Fresh, IO} =")
    replace("fn main() =", "fn main() =\n" + stamp("enter"))
    start = "  let (prelude, modules, interfaces) = support"
    replace(start, stamp("decoded") + "\n" + start)
    replace("  let solutions = check_components(\n      components(decls),",
            "  let groups = components(decls)\n" + stamp("prepared") +
            "\n  let solutions = check_components(\n      groups,")
    facts = "  let (facts, unsupported, supported_nodes, total_nodes) = check_decls("
    replace(facts, stamp("inferred") + "\n" + facts)
    replace("  Workbench {\n    facts = facts,", stamp("evidence") +
            "\n  Workbench {\n    facts = facts,")
    end = '      println("END")'
    replace(end, end + "\n    " + stamp("rendered"))
    return text


FRONTEND = ("source_load", "parse", "resolve", "desugar", "typecheck",
            "reference_evidence", "surface_packet", "support_encode")
DRIVER = ("checker_native_build", "packet_write", "comparison", "render")
REQUIRED = {*FRONTEND, *DRIVER, "bootstrap.encode", "support_packets",
            "target_artifacts", "worker_process"}


def phase_report(log, size):
    totals = Counter()
    marks = []
    packets = []
    for line in log.splitlines():
        fields = line.split("\t")
        if fields[0] == "bootstrap-time":
            totals[fields[1]] += float(fields[2].removesuffix("ms"))
        elif fields[0] == "bootstrap-bytes":
            packets.append(int(fields[1]))
        elif fields[0] == "bootstrap-mark":
            marks.append((fields[1], int(fields[2])))
    missing = REQUIRED - totals.keys()
    if missing:
        raise ValueError(f"missing bootstrap phase timers: {sorted(missing)}")
    if len(packets) != size or len(marks) != size * len(MARKS):
        raise ValueError("incomplete phase profile")
    worker = Counter()
    for offset in range(0, len(marks), len(MARKS)):
        keys, stamps = zip(*marks[offset:offset + len(MARKS)])
        if keys != MARKS or sorted(stamps) != list(stamps):
            raise ValueError("invalid phase order")
        for name, a, b in zip(WORKER_PHASES, stamps, stamps[1:]):
            worker[name] += (b - a) / 1e6
    worker["launch_and_exit"] = totals["worker_process"] - sum(worker.values())
    # The frontend sink sums every target in each CLI invocation.
    rust = {k: totals[k] for k in FRONTEND}
    rust["declaration_and_resolved_encode"] = totals["bootstrap.encode"]
    rust["dependency_selection"] = totals["support_packets"] - totals["support_encode"]
    rust["other_target_work"] = totals["target_artifacts"] - sum(rust.values())
    for key in DRIVER:
        rust[key] = totals[key]
    return dict(packet_bytes=sum(packets), rust_ms=rust, worker_ms=dict(worker))


def profile(cli, env, groups, expected, directory):
    root = Path(directory).resolve()
    package = root / "tc/src"
    package.mkdir(parents=True)
    (package / "Tc.pr").write_bytes((ROOT / CHECKER / "Tc.pr").read_bytes())
    text = (ROOT / CHECKER / "Bootstrap.pr").read_text()
    (package / "Bootstrap.pr").write_text(probe_source(text))
    env = dict(env, PRISM_STORE_PATH=str(root / "store"),
               PRISM_TOOL_PACKAGES_ROOT=str(root), PRISM_TIME_COMPILE="1")
    profiles = {}
    for name, jobs in groups.items():
        _, log = measure(cli, env, jobs, expected)
        profiles[name] = phase_report(log, sum(len(paths) for _, paths in jobs))
    return profiles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", action="store_true", help="separate instrumented pass")
    parser.add_argument("--cli", type=Path, default=CLI)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--reps", type=int, default=REPETITIONS)
    args = parser.parse_args()
    if args.reps < 1:
        parser.error("expected positive repetitions")
    cli = args.cli.resolve()
    ref = json.loads(args.reference.read_text()) if args.reference else {}
    groups = batches()
    inputs = {p: digest((ROOT / p).read_bytes()) for jobs in groups.values()
              for _, paths in jobs for p in paths}
    keys = {paths[0] for jobs in groups.values() for _, paths in jobs}
    if args.reference and (ref["inputs"] != inputs or set(ref["reports"]) != keys):
        raise ValueError("input manifest changed")
    expected = dict(ref.get("reports", {}))
    samples = {}
    result = dict(platform=platform.platform(), binary=digest(cli.read_bytes()),
                  version=subprocess.check_output([cli, "--version"], text=True).strip(),
                  inputs=inputs, reports=expected, samples=samples)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(PRISM_TOOL_PACKAGES_ROOT=str(ROOT / "packages"), PRISM_QUIET="1",
               PRISM_COMPILER_CACHE="1")
    if args.reference and args.reference.resolve() == args.out.resolve():
        parser.error("choose a different file for the candidate")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    for i in range(args.reps):
        for name, jobs in groups.items():
            with tempfile.TemporaryDirectory(dir=args.out.parent) as store:
                env["PRISM_STORE_PATH"] = str(Path(store).resolve())
                for state in ("cold", "warm"):
                    row, _ = measure(cli, env, jobs, expected)
                    label = f"{name}_{state}"
                    samples.setdefault(label, []).append(row)
                    print(i + 1, label, row, file=sys.stderr, flush=True)
    result["medians"] = {label: {k: statistics.median(row[k] for row in rows)
                                  for k in rows[0]} for label, rows in samples.items()}
    if args.profile:
        # Check the separate probe against the uninstrumented bytes before
        # publishing its attribution alongside the headline measurements.
        with tempfile.TemporaryDirectory(dir=args.out.parent) as directory:
            result["profile"] = profile(cli, env, groups, expected, directory)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["medians"], indent=2))


if __name__ == "__main__":
    main()
