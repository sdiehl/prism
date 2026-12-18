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

import lexperf as lex
from bootstrap_shadow import core_session

INPUTS = ("lib/std/Data/List.pr", "lib/std/Data/Map.pr")
CHECKS = [f"tests/fixtures/bootstrap/t{i}.pr" for i in range(1, 4)] + list(INPUTS)
FRAMES = ("fixture", "list", "tc", "bootstrap")
DEFAULT_REPS = 3
SWEEPS = 500
HANDOVER_RATIO = 3
TOKEN_LAYERS = ("raw", "layout")


def run(args, **env):
    return subprocess.run(
        args, env={**os.environ, **env}, capture_output=True, check=True, timeout=600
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
    counted = run(cmd, PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1")
    if normalize(counted.stdout) != expected:
        raise ValueError(f"instrumentation changed result for {cmd}")
    stats = counted.stderr.decode()

    def counter(label):
        found = re.search(r"prism: (\d+) " + label, stats)
        return int(found[1]) if found else None

    if counter("cells leaked"):
        raise ValueError(f"worker leaked for {cmd}")
    return dict(
        seconds=samples,
        median_seconds=statistics.median(samples),
        max_rss_bytes=rss,
        instructions=insns,
        cells=counter("cells allocated"),
        cell_bytes=counter("cell bytes allocated"),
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
        if path in INPUTS and (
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--qualify",
        action="store_true",
        help="also check the per-class token instruction limit",
    )
    parser.add_argument("--reps", type=int, default=DEFAULT_REPS)
    parser.add_argument(
        "--output", type=Path, default=Path("target/bootstrap-perf.json")
    )
    args = parser.parse_args()
    if args.reps < 1:
        parser.error("positive repetition count required")
    os.chdir(lex.ROOT)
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
