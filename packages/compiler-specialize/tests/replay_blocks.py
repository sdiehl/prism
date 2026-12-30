"""Compare full Sugarplum edits plus the same analysis on every emitted LLVM module."""
import argparse
import json
import math
import os
from pathlib import Path
import shutil
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter_ns as clock

from block_artifacts import FLAGS, LAYOUT, Store, inputs, setup
from block_sites import project
from build_inputs import BUNDLE, MODES, edits, pins, digest
from group_inputs import proposals, search
from projection import observe


def ordered(name):
    """Recheck the historic sequence and expectations outside the build process."""
    if name in edits.CASES:
        saved = json.loads((BUNDLE / "edits.json").read_text())
        cases = [r for r in saved["rows"] if r["case"] == name]
        for edit, row in zip(edits.EDITS, cases, strict=True):
            if row["edit"] != edit or not row["ok"]:
                raise ValueError("invalid edit order")
            sample = row["samples"][0]
            yield edit, dict(source=sample["source"], stdout=sample["stdout"])
        return
    labels, = [p for p in proposals() if name == "group-" + "".join(map(str, p))]
    history = json.loads((BUNDLE / "grouping.json").read_text())
    trial, = [r for r in history["results"] if r["proposal"] == labels and r["verdict"] == "pass"]
    order = [(edit, i, files) for edit in (*edits.EDITS, "coordinated")
             for i, files in enumerate(search.groups(labels))]
    for (edit, i, files), saved in zip(order, trial["checks"], strict=True):
        if (edit, files) != (saved["name"], saved["files"]):
            raise ValueError("invalid test grouping")
        stdout = [saved["expected"][search.MODULES.index(Path(f).stem)] for f in files]
        yield f"{edit}-{i}", dict(files=files, stdout=stdout)


def analyze(directory, store, world, specialized):
    start = clock()
    feed = store.work / "rows"
    with feed.open("wb") as out:
        evidence = project(directory / "input.ll", out, LAYOUT)
    prepared = clock()
    if specialized:
        answer, traversal, artifact, ready = store.answer(world, feed, evidence)
    else:
        command = [store.work / "reference", feed, *map(str, LAYOUT)]
        artifact = None
        ready = clock()
        answer, traversal = map(int, observe(*command, timeout=180).split())
        if traversal < 0:
            raise ValueError("negative traversal time")
    if answer != evidence["peak"]:
        raise ValueError((directory, answer, evidence))
    end = clock()
    return dict(**evidence, traversal_ns=traversal, extraction_ns=prepared-start,
                execution_ns=end-ready, analysis_ns=end-start, artifact=artifact)


def measure(base, name, store, world):
    rows = []
    for i, (edit, expected) in enumerate(ordered(name)):
        checks = {}
        # Alternate the two incremental analyses to avoid always running
        # the specialized process last in a pair.
        for mode in (MODES if i % 2 == 0 else reversed(MODES)):
            directory = base / name / mode / edit
            build = json.loads((directory / "result.json").read_text())
            if not build["ok"] or build["mode"] != mode or build["edit"] != edit.split("-")[0]:
                raise ValueError(directory)
            if any(build[k] != v for k, v in expected.items()):
                raise ValueError(f"differs from the frozen workload: {directory}")
            obs = analyze(directory, store, world, mode == "specialized")
            checks[mode] = dict(source=build["source"], stdout=build["stdout"],
                                files=build.get("files"), build_seconds=build["seconds"],
                                cache=build["receipt"], imports=build.get("imports"),
                                build_instructions=build.get("stages", {}).get("build", {}).get("instructions"),
                                **obs)
        for field in ("source", "stdout", "files", "ir", "rows", "peak", "sites", "allocating_blocks"):
            if any(c[field] != checks["clean"][field] for c in checks.values()):
                raise ValueError((name, edit, field, [c[field] for c in checks.values()]))
        if checks["incremental"]["cache"] != checks["specialized"]["cache"]:
            raise ValueError("different incremental decisions")
        rows.append(dict(workload=name, edit=edit, modes=checks))
    return rows


def summarize(rows):
    totals = {}
    for mode in MODES:
        samples = [row["modes"][mode] for row in rows]
        builds = sum(r["build_seconds"] for r in samples)
        analysis = sum(r["analysis_ns"] for r in samples) / 1e9
        walks = [r["traversal_ns"] for r in samples if r["traversal_ns"] is not None]
        totals[mode] = dict(build_s=builds, analysis_s=analysis, combined_s=builds+analysis,
                            answer_hits=len(samples)-len(walks),
                            traversal_ms=median(walks)/1e6 if walks else None)
    savings = []
    for r in rows:
        baseline, candidate = (r["modes"][k] for k in MODES[1:])
        if candidate["artifact"]["binary_hit"]:
            savings.append(baseline["execution_ns"] - candidate["execution_ns"]
                           - candidate["artifact"]["checked_ns"] - candidate["artifact"]["worker_ns"])
    return dict(trials=len(rows), costs=totals, median_warm_saving_ns=median(savings) if savings else None)


def run(driver, cc, directories, cache):
    os.environ["PRISM_CC"] = str(cc)
    expected = pins(driver, cc)
    if any(os.getenv(k) for k in ("PRISM_LIB", "PRISM_HOME")):
        raise ValueError("unset PRISM_LIB and PRISM_HOME for a pinned compiler replay")
    start = clock()
    world = inputs(driver, cc)
    pin_ns = clock() - start
    recorded = json.loads((BUNDLE / "edits.json").read_text())["pins"]
    report = dict(format="prism-block-replay/2", world=world, pins=expected,
                  proposals=proposals(), proposal_digest=digest(BUNDLE / "proposals.json"),
                  layout=LAYOUT, summary={}, rows=[], worker_flags=FLAGS,
                  frozen={k: recorded[k] for k in ("source", "vendor", "manifest", "lock")},
                  history={k: digest(BUNDLE / k) for k in ("edits.json", "grouping.json")},
                  harness={f.name: digest(f) for f in sorted(Path(__file__).parent.glob("*.py"))})
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        report["setup"] = dict(setup(driver, work), pin_ns=pin_ns)
        store = Store(driver, work, cache)
        for directory in directories:
            spec = json.loads((directory / "pins.json").read_text())
            if spec["inputs"] != expected:
                raise ValueError("different build inputs")
            for name in spec["names"]:
                if name in report["summary"]:
                    raise ValueError("repeated workload")
                rows = measure(directory, name, store, world)
                report["rows"].extend(rows)
                report["summary"][name] = summarize(rows)
                print(name, len(rows), "matched", flush=True)
        if not report["rows"]:
            raise ValueError("empty replay")
        first = report["rows"][0]["modes"]["specialized"]["artifact"]
        report["why"] = store.why(world, first["content"])
        report["receipt"] = json.loads((cache / "objects" / first["content"]).read_bytes())
    start = clock()
    if world != inputs(driver, cc) or pins(driver, cc) != expected:
        raise ValueError("changed replay inputs")
    report["setup"]["pin_ns"] += clock() - start
    projections = [r["modes"]["specialized"]["artifact"] for r in report["rows"]]
    if not projections or len({r["content"] for r in projections}) != 1:
        raise ValueError("expected one shared residual")
    setup_ns = projections[0]["checked_ns"] + projections[0]["worker_ns"]
    for item in report["summary"].values():
        saving = item["median_warm_saving_ns"]
        item["estimated_calls_to_amortize"] = math.ceil(setup_ns / saving) if saving and saving > 0 else None
    report["total"] = summarize(report["rows"])
    report["payback"] = payback(report)
    for mode, totals in report["total"]["costs"].items():
        tool = "generator_ns" if mode == "specialized" else "reference_ns"
        totals["from_source_s"] = totals["combined_s"] + (report["setup"][tool] + report["setup"]["pin_ns"]) / 1e9
    return report


def payback(report):
    # Compare the same analysis boundary, excluding independent rebuild noise.
    # Charge the first worker build and every validation to the projected path.
    spent = 0
    first = None
    upfront = report["setup"]["generator_ns"] - report["setup"]["reference_ns"]
    cold = None
    for index, row in enumerate(report["rows"], 1):
        normal, projected = (row["modes"][m] for m in MODES[1:])
        spent += projected["analysis_ns"] - projected["extraction_ns"]
        spent -= normal["analysis_ns"] - normal["extraction_ns"]
        if first is None and spent < 0:
            first = index
        if cold is None and spent + upfront < 0:
            cold = index
    return dict(first_recovery=first, net_saved_ns=-spent,
                first_recovery_from_source=cold, including_tool_builds_ns=-spent-upfront)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("directories", nargs="+", type=Path)
    parser.add_argument("--store", type=Path, required=True)
    parser.add_argument("--cc", type=Path, default=shutil.which("clang"))
    args = parser.parse_args()
    result = run(args.driver.resolve(), args.cc.resolve(), args.directories, args.store)
    edits.write_json(args.output, result)
