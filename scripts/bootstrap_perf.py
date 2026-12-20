"""Collect independent measurements. A count match alone never qualifies a handover."""

import argparse
import json
import os
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import bootstrap_loops as loops
import bootstrap_sample
import lexperf as lex
from bootstrap_shadow import core_session

INPUTS = ("lib/std/Data/List.pr", "lib/std/Data/Map.pr")
COVERAGE = lex.ROOT / "tests/fixtures/bootstrap/coverage.tsv"
MODULES = tuple(
    line.split("\t")[0]
    for line in COVERAGE.read_text().splitlines()
    if line.startswith("lib/std/")
)
CHECKS = [f"tests/fixtures/bootstrap/t{i}.pr" for i in range(1, 4)] + list(MODULES)
PACKETS = Path("target/checker-packet")
DEPTHS = (8, 32, 64, 128, 256, 512)
DEEP_PHASES = ("tc-input", "resolved-syntax", "surface-syntax")
FRAMES = ("fixture", "list", "tc", "bootstrap")
DEFAULT_REPS = 3
SWEEPS = 500
HANDOVER_RATIO = 3
TOKEN_LAYERS = ("raw", "layout")


def run(args, **env):
    return subprocess.run(
        args, env={**os.environ, **env}, capture_output=True, check=True, timeout=600
    )


def counters(cmd, normalize, expected):
    counted = run(cmd, PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1", PRISM_RC_STATS="1")
    if normalize(counted.stdout) != expected:
        raise ValueError(f"instrumentation changed result for {cmd}")
    stats = counted.stderr.decode()

    def counter(label):
        found = re.search(r"^prism: (\d+) " + label + "$", stats, re.M)
        return int(found[1]) if found else None

    native = counter("cells allocated") is not None
    if native and counter("cells leaked") != 0:
        raise ValueError(f"worker leaked for {cmd}")
    return dict(
        increments=counter("rc increments"),
        decrements=counter("rc decrements"),
        cell_increments=counter("rc increments on cells"),
        cell_decrements=counter("rc decrements on cells"),
        cells=counter("cells allocated"),
        cell_bytes=counter("cell bytes allocated"),
    )


def measure(cmd, reps, normalize=lambda data: data):
    expected = normalize(run(cmd).stdout)
    samples = []
    for _ in range(reps):
        start = time.perf_counter()
        output = run(cmd).stdout
        samples.append(time.perf_counter() - start)
        if normalize(output) != expected:
            raise ValueError(f"unstable result for {cmd}")
    rss, insns = lex.process_cost(cmd)
    return dict(
        seconds=samples,
        median_seconds=statistics.median(samples),
        max_rss_bytes=rss,
        instructions=insns,
        **counters(cmd, normalize, expected),
        result=lex.bytes_identity(expected, "normalized stdout"),
    )


def syntax(rust, native, reps):
    rows = []
    for path in INPUTS:
        for layer in lex.LAYERS:
            row = dict(source=lex.file_identity(path), layer=layer)
            for name, exe in (("rust", rust), ("prism", native)):
                # The Rust driver prints its internal elapsed time after the count.
                row[name] = measure(
                    [str(exe), path, layer], reps, lambda s: s.split()[0]
                )
            if row["rust"]["result"] != row["prism"]["result"]:
                raise ValueError(f"count mismatch for {path} {layer}")
            a, b = (row[name]["instructions"] for name in ("rust", "prism"))
            row["instruction_ratio"] = b / a if a and b else None
            rows.append(row)
    return rows


def qualify(rust, native, directory):
    """A failing class rules out handover even if launch dominates small files."""
    corpus = lex.frozen_corpus()
    rows = []
    for layer in TOKEN_LAYERS:
        for name, _, make in lex.classes(layer, corpus):
            path = directory / f"{layer}-{name}.pr"
            path.write_text(make(lex.SIZES[-1]))
            drivers = ([str(exe), str(path), layer] for exe in (rust, native))
            left, right = drivers
            count = run(left).stdout.split()[0]
            if count != run(right).stdout.split()[0] or int(count) < 0:
                raise ValueError(f"count disagreement at {layer}/{name}")
            a, b = lex.process_cost(left), lex.process_cost(right)
            ratio = b[1] / a[1] if a[1] and b[1] else None
            rows.append(
                dict(
                    layer=layer,
                    workload=name,
                    count=int(count),
                    source=lex.file_identity(path),
                    rust_rss_bytes=a[0],
                    rust_instructions=a[1],
                    prism_rss_bytes=b[0],
                    prism_instructions=b[1],
                    prism_counters=counters(right, lambda s: s.split()[0], count),
                    ratio=ratio,
                    passes=ratio is not None and ratio <= HANDOVER_RATIO,
                )
            )
    return dict(
        tree=lex.PARSER_ORACLE_TREE,
        rows=rows,
        limit=HANDOVER_RATIO,
        passes=all(row["passes"] for row in rows),
    )


def checker_packet(path):
    folder = PACKETS / path
    return [folder / str(i) for i in range(int((folder / "count").read_text()))]


def checked_facts(output):
    lines = output.splitlines()
    if not lines or not lines[0].startswith(b"BOOTSTRAP\t") or lines[-1] != b"END":
        raise ValueError(f"incomplete checker output: {output[:100]}")
    facts = []
    coverage = False
    for line in lines[1:-1]:
        fields = line.split(b"\t")
        if fields[0] == b"FACT":
            if len(fields) != 6 or fields[2]:
                raise ValueError(f"checker error: {line[:100]}")
            facts.append(fields[1].decode())
        elif fields[0] == b"COVERAGE":
            if coverage or len(fields) != 3 or fields[1] != fields[2]:
                raise ValueError("incomplete checker coverage")
            coverage = True
        elif fields[0] != b"USE":
            raise ValueError(f"unexpected checker record: {line[:100]}")
    if not coverage or not facts:
        raise ValueError("no checker facts")
    return facts


def instruction_totals(rows):
    totals = {}
    for side in ("rust", "prism", "decode"):
        counts = [row[side] for row in rows]
        totals[side] = sum(counts) if counts and all(counts) else None
    totals["ratio"] = (
        totals["prism"] / totals["rust"] if totals["rust"] and totals["prism"] else None
    )
    return totals


def checker_cost(rust, native, decoder, reports):
    # Fresh Rust processes pay for the full prelude. Measure that fixed cost
    # separately, alongside the shadow worker's artifact transport.
    with tempfile.TemporaryDirectory() as tmp:
        blank = Path(tmp) / "empty.pr"
        blank.write_text("")
        control = [rust, blank]
        run(control)
        base = lex.process_cost(control)[1]
    rows = []
    for path in MODULES:
        packet = checker_packet(path)
        left = [rust, path]
        right = [native, "--artifact-files", *packet]
        transport = [decoder, *packet]
        if not run(transport).stdout.strip().isdigit():
            raise ValueError(f"decoder rejected {path}")
        run(left)
        facts = checked_facts(run(right).stdout)
        if facts != reports[path]:
            raise ValueError(f"checker packet disagrees with report: {path}")
        rows.append(
            dict(
                source=lex.file_identity(path),
                packet_bytes=sum(p.stat().st_size for p in packet),
                declarations=len(facts),
                rust=lex.process_cost(left)[1],
                prism=lex.process_cost(right)[1],
                decode=lex.process_cost(transport)[1],
            )
        )
    return dict(
        rows=rows,
        totals=instruction_totals(rows),
        rust_empty=base,
        decoder=lex.file_identity(decoder),
        rust_driver=lex.file_identity(rust),
    )


def deep_checker(cli, native, directory):
    # Keep Rust's recursive report decoder outside the worker depth probe.
    # The arithmetic expression uses no imports or prelude functions.
    source = directory / "deep.pr"
    packet = [directory / phase for phase in DEEP_PHASES]
    prelude = checker_packet(INPUTS[-1])[len(DEEP_PHASES)]
    builtins = directory / "empty-builtins.json"
    builtins.write_text("[{},{},null]")
    rows = []
    for depth in DEPTHS:
        source.write_text("fn deep(x : Int) : Int = x" + " + 1" * depth + "\n")
        for phase, dest in zip(DEEP_PHASES, packet):
            dest.write_bytes(run([cli, "dump", phase, source]).stdout)
        try:
            result = subprocess.run(
                [native, "--artifact-files", *packet, prelude, builtins],
                timeout=30,
                capture_output=True,
            )
        except subprocess.TimeoutExpired:
            outcome = "timeout"
        else:
            if result.returncode:
                outcome = f"exit {result.returncode}"
            elif result.stdout.startswith(b"ERROR\t"):
                outcome = result.stdout[:120].decode(errors="replace").strip()
            elif checked_facts(result.stdout) == ["deep"]:
                outcome = "accepted"
            else:
                raise ValueError("wrong declaration in depth probe")
        rows.append(dict(depth=depth, outcome=outcome))
    return rows


def checker(cli):
    cmd = [cli, "bootstrap", "check", "--json", "--time-compile", *CHECKS]
    reference = run(cmd).stdout
    reports = json.loads(reference)
    if len(reports) != len(CHECKS) or any(
        r["status"] != "parity" or any(not fact["agrees"] for fact in r["facts"])
        for r in reports
    ):
        raise ValueError("checker facts disagree with Rust")
    for path, report in zip(CHECKS, reports):
        coverage = report["coverage"]
        if path in MODULES and (
            not report["facts"]
            or report["unsupported"]
            or coverage["supported_nodes"] != coverage["total_nodes"]
        ):
            raise ValueError(f"incomplete library coverage for {path}")
    # Build once per batch. Report preparation apart from per-target work.
    native = run([*cmd, "--native"])
    if native.stdout != reference:
        raise ValueError("native and interpreted checker reports differ")
    phases = [
        line.split("\t")[1:]
        for line in native.stderr.decode().splitlines()
        if line.startswith("bootstrap-time\t")
    ]
    if not phases:
        raise ValueError("missing checker timings")
    return dict(
        declarations={r["source"]: [f["name"] for f in r["facts"]] for r in reports},
        inputs=list(map(lex.file_identity, CHECKS)),
        phases=phases,
        reports=lex.bytes_identity(reference, "checker reports"),
        coverage=[r["coverage"] for r in reports],
    )


def core(reps):
    # This checks the oracle and downstream typed equality before measuring.
    capture = run(["just", "coreprobe"]).stdout.decode()
    worker = Path("target/coreprobe")
    rows = []
    for name in FRAMES:
        frame = Path(f"target/coreprobe-{name}.bin")
        samples = {
            mode: measure([str(worker), str(frame), mode, str(SWEEPS)], reps)
            for mode in ("load", "walk", "rewrite")
        }
        rows.append(dict(frame=lex.file_identity(frame), modes=samples))
    frames = [("rewrite", Path(f"target/coreprobe-{name}.bin")) for name in FRAMES]
    frames.append(("select", Path("target/coreprobe-branches.bin")))
    with tempfile.TemporaryDirectory() as directory:
        session = core_session(worker, frames, Path(directory))
    return dict(
        worker=lex.file_identity(worker),
        sweeps=SWEEPS,
        rows=rows,
        session=session,
        capture_and_replay=capture.splitlines(),
    )


def native_row(cmd, reps, units, unit, check=None):
    def validate(output):
        if check and not check(output):
            raise ValueError(f"unexpected worker output for {cmd}: {output[:120]}")
        return output

    row = measure(cmd, reps, validate)
    metrics = (
        "cells",
        "cell_bytes",
        "increments",
        "decrements",
        "cell_increments",
        "cell_decrements",
    )
    if any(row[key] is None for key in metrics):
        raise ValueError(f"missing native counters for {cmd}")
    row.update(
        unit=unit,
        units=units,
        executable=lex.file_identity(cmd[0]),
        per_unit={
            key: row[key] / units
            for key in (*metrics, "instructions", "median_seconds")
            if row[key] is not None
        },
    )
    return row


def numeric(cli, directory, reps):
    rows = {}
    answers = {}

    def collect(name, source, units, unit, group, expected=None):
        path = directory / f"{name}.pr"
        path.write_text(source)
        exe = directory / name
        run([cli, "-O2", path, "-o", exe])
        result = run([exe]).stdout
        if expected is not None and float(result) != expected:
            raise ValueError(f"wrong {name} result: {result}")
        if answers.setdefault(group, result) != result:
            raise ValueError(f"{group} variants disagree at {name}")
        row = native_row([exe], reps, units, unit, lambda out: out == result)
        row.update(
            source=lex.bytes_identity(source.encode(), name),
            answer=result.decode().strip(),
        )
        rows[name] = row
        print(name, row["instructions"], row["cells"], flush=True)

    for name, source, size in loops.buffers():
        collect(
            name, source, loops.WRITES, "write", name, (loops.WRITES - 1) // (size - 1)
        )
    for name, source, order in loops.lu():
        updates = sum(i * (i + 1) for i in range(order))
        collect(name, source, updates, "trailing update including setup", order)
    for name, source in loops.kernels():
        collect(name, source, loops.INNER, "row update", "kernel", 1.5)
    return dict(flags=["-O2"], rows=rows)


def workers(cli, directory, reps, frame, packet, source, syntax_driver, rust):
    rows = {}
    for layer in lex.LAYERS:
        cmd = [syntax_driver, source, layer]
        count = int(run([rust, source, layer]).stdout.split()[0])
        rows[layer] = native_row(
            cmd,
            reps,
            source.stat().st_size,
            "source byte",
            lambda out, count=count: int(out) == count and count > 0,
        )
        rows[layer]["source"] = lex.file_identity(source)
    check = directory / "checker"
    run([cli, "packages/tc/src/Bootstrap.pr", "-o", check])
    cmd = [check, "--artifact-files", *packet]
    rows["checker"] = native_row(
        cmd,
        reps,
        Path(INPUTS[-1]).stat().st_size,
        "source byte",
        checked_facts,
    )
    rows["checker"]["packet"] = list(map(lex.file_identity, packet))
    rows["checker"]["source"] = lex.file_identity(INPUTS[-1])
    probe = directory / "core"
    run([cli, "benches/coreprobe.pr", "-o", probe])
    original = Path("packages/tc/src/Bootstrap.pr")
    rows["core"] = native_row(
        [probe, frame, "rewrite", str(SWEEPS)],
        reps,
        original.stat().st_size * SWEEPS,
        "source byte per sweep",
        lambda out: out.endswith(b"ok\n"),
    )
    rows["core"].update(
        source=lex.file_identity(original),
        frame=lex.file_identity(frame),
        sweeps=SWEEPS,
    )
    return rows


def compare(current, previous):
    for group in ("numeric", "workers"):
        left, right = current[group], previous[group]
        if group == "numeric":
            left, right = left["rows"], right["rows"]
        for name, row in left.items():
            for key in ("source", "frame", "result"):
                if key in row and row[key]["sha256"] != right[name][key]["sha256"]:
                    raise ValueError(f"{name} {key} differs between builds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--qualify",
        action="store_true",
        help="also check the per-class token instruction limit",
    )
    parser.add_argument(
        "--sample",
        action="store_true",
        help="collect macOS leaf samples on the baseline or current build",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        help="also profile a release tree prepared with just coreprobe",
    )
    parser.add_argument("--reps", type=int, default=DEFAULT_REPS)
    parser.add_argument(
        "--output", type=Path, default=Path("target/bootstrap-perf.json")
    )
    args = parser.parse_args()
    if args.reps < 1:
        parser.error("positive repetition count required")
    os.chdir(lex.ROOT)
    for name in ("PRISM_ALLOC_STATS", "PRISM_RC_STATS", "PRISM_CHECK_LEAKS"):
        os.environ.pop(name, None)
    os.environ["PRISM_COMPILER_CACHE"] = "0"
    rust, cli = lex.build_drivers(False)
    with tempfile.TemporaryDirectory() as directory:
        native = lex.compile_prism_driver(cli, Path(directory) / "lexbench")
        receipt = dict(
            host=lex.host_identity(),
            reps=args.reps,
            cache=False,
            rustc=lex.command_version(["rustc", "-Vv"]),
            clang=lex.command_version(["clang", "--version"]),
            profile="release",
            executables=list(map(lex.file_identity, [cli, rust, native])),
            sources=list(
                map(
                    lex.file_identity,
                    [
                        "benches/lexbench.pr",
                        "benches/lexbench.rs",
                        "benches/checkbench.rs",
                        "benches/checker_decode.pr",
                        COVERAGE,
                        "benches/coreprobe.pr",
                        "benches/ProbeWord.pr",
                        "packages/tc/src/Bootstrap.pr",
                        "packages/tc/src/Tc.pr",
                    ],
                )
            ),
        )
        receipt["syntax"] = syntax(rust, native, args.reps)
        if args.qualify:
            receipt["qualification"] = qualify(rust, native, Path(directory))
            print("Token instruction gate passed:", receipt["qualification"]["passes"])
        receipt["checker"] = checker(cli)
        receipt["core"] = core(args.reps)
        directory = Path(directory)
        run(
            [
                "cargo",
                "test",
                "--release",
                "-p",
                "prism-cli",
                "--lib",
                "capture_checker_packet",
                "--",
                "--ignored",
            ]
        )
        packet = checker_packet(INPUTS[-1])
        source = directory / "stdlib.pr"
        source.write_text(lex.classes("parse")[0][2](lex.SIZES[-1]))
        frame = Path("target/coreprobe-bootstrap.bin")
        receipt["numeric"] = numeric(cli, directory, args.reps)
        receipt["workers"] = workers(
            cli, directory, args.reps, frame, packet, source, native, rust
        )
        check = directory / "checker"
        decoder = directory / "checker-decode"
        run([cli, "benches/checker_decode.pr", "-o", decoder])
        authority, _ = lex.build_drivers(False, "checkbench")
        receipt["checker"]["cost"] = checker_cost(
            authority, check, decoder, receipt["checker"]["declarations"]
        )
        receipt["checker"]["deep"] = deep_checker(cli, check, directory)
        print("Checker instructions:", receipt["checker"]["cost"]["totals"])
        if args.baseline:
            root = args.baseline.resolve()
            cli = root / "target/release/prism"
            frame = root / frame
            previous = lex.compile_prism_driver(cli, directory / "previous")
            receipt["baseline"] = dict(
                compiler=lex.file_identity(cli),
                numeric=numeric(cli, directory, args.reps),
                workers=workers(
                    cli, directory, args.reps, frame, packet, source, previous, rust
                ),
            )
            compare(receipt, receipt["baseline"])
        if args.sample:
            target = receipt.get("baseline", receipt)
            target["samples"] = bootstrap_sample.collect(cli, frame, packet, source)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    for row in receipt["syntax"]:
        print(row["source"]["path"], row["layer"], row["instruction_ratio"])
    print("Checker and Core parity passed. Full receipt at", args.output)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(
            ((error.stdout or b"") + (error.stderr or b"")).decode(errors="replace")
        ) from error
