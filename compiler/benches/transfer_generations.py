"""Measure how compiler generation changes transfer to other builds."""
import argparse
from contextlib import redirect_stdout
import csv
import re
import sys
from pathlib import Path
import shutil
import tempfile

from replay_generations import (
    ORDER, ROUTES, counters, instrument, measure, replay, report, require, timing, verify,
)

CASES = ("frontend", "formatter", "refract", "spectra")


def stage(root, work):
    """Give each Main its own import root and the same frozen library."""
    for case in CASES:
        path = work / case
        path.mkdir()
        shutil.copytree(root / "lib", path / "lib")
        if case in ("frontend", "formatter"):
            shutil.copytree(root / "src", path / "src")
        if case != "frontend":
            shutil.copytree(root / "transfer" / case, path / "src", dirs_exist_ok=True)


def run(case, folder, exe, log, measured):
    entry = "src/FormatProbe.pr" if case == "formatter" else "src/Main.pr"
    print(case, log.name, file=sys.stderr, flush=True)
    checksum, text = measure(folder, exe, entry, measured)
    (timing if measured else counters)(text)
    with log.open("x") as stream:
        stream.write(text)
    log.with_suffix(".sha256").write_text(checksum + "\n")
    return checksum


def trials(case, work, records, expected):
    for i, name in enumerate(ORDER, 1):
        log = records / case / f"{name}.{i}.time"
        actual = run(case, work / case, work / name, log, True)
        require(actual == expected, f"output mismatch for {log}")


def allocations(root, work, records):
    # Build each instrumented executable once and keep its runs out of the timings.
    for name in ROUTES:
        instrument(root, work, name)
        for case in CASES:
            folder = records / case
            log = folder / f"{name}.log"
            checksum = run(case, work / case, work / "counted", log, False)
            require(checksum == (folder / "baseline.sha256").read_text().strip(),
                    f"instrumented output mismatch for {log}")


def results(records):
    rows = {}
    for case in CASES:
        folder = records / case
        logs = [folder / f"{name}.log" for name in ROUTES]
        logs += [folder / f"{name}.{i}.time" for i, name in enumerate(ORDER, 1)]
        checksums = {log.with_suffix(".sha256").read_text().strip() for log in logs}
        require(len(checksums) == 1, f"inconsistent output for {case}")
        checksum = checksums.pop()
        require(re.fullmatch("[a-f0-9]{64}", checksum), f"bad digest for {case}")
        rows[case] = dict(sha256=checksum, **report(folder))
    return rows


def summary(rows, output):
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["workload", "generation", "mean_seconds", "mean_instructions",
                     "cells", "cell_bytes", "closures", "llvm_sha256"])
    for case, row in rows.items():
        for name in ROUTES:
            seconds, *fields = row["means"][name]
            writer.writerow([case, name, f"{seconds:.3f}", *fields, row["sha256"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--rebuild", action="store_true", help="repeat all builds and trials")
    args = parser.parse_args()
    root = args.folder.resolve()
    verify(root)
    original = results(root / "records/transfer")
    if args.rebuild:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            with redirect_stdout(sys.stderr):
                replay(root, work)
            stage(root, work)
            records = work / "transfer"
            for case in CASES:
                (records / case).mkdir(parents=True)
            allocations(root, work, records)
            for case in CASES:
                trials(case, work, records, original[case]["sha256"])
            fresh = results(records)
            for case in CASES:
                for name in ROUTES:
                    require(original[case]["means"][name][2:] == fresh[case]["means"][name][2:],
                            f"allocation mismatch for {case} {name}")
            summary(fresh, sys.stdout)
    else:
        summary(original, sys.stdout)
    verify(root)


if __name__ == "__main__":
    main()
