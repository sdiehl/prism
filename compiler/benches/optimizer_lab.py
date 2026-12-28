"""Qualify behavior and IR validity, then separately compare costs and LLVM."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import platform
import shutil
from pathlib import Path
import subprocess

from constructor_costs import probes
from rc_audit import measure
from native_matrix import PACKAGE, ROUTES, TRACE, case, checked_pair, digest, ir_directory
from llvm_audit import compare
from qualification import compile_worker, qualify, tools
from optimizer_scores import costs, performance, summarize, verify_ir
from scoreboard import limits
from resumptions import programs, check_controls


def check(args, path):
    name = path.stem
    if case(args, path):
        matrix = json.loads((args.output / f"{name}.json").read_text())
        observations = matrix["observations"]
        anchor = "interp-0"
        for key in matrix["failures"]:
            if key != anchor:
                qualify(args, path, (), [anchor, key], observations)
        return name, {"failed": True, "source": str(path)}
    if args.resumptions:
        matrix = json.loads((args.output / f"{name}.json").read_text())
        return name, matrix["observations"]["interp-0"]
    return name, {f"O{level}": report(args, path, level) for level in args.levels}


def report(args, path, level):
    name = path.stem
    directory = ir_directory(args.output, level)
    pair = checked_pair(directory, name)
    expected = pair["observations"][f"rust-{level}"]
    if expected["status"] != 0:
        raise ValueError(f"{name}: nonzero reference exit")
    if pair["source"] != digest(path.read_bytes()):
        raise ValueError(f"{path} changed during comparison")
    ir = [directory / f"{name}.{side}.ll" for side in ("rust", "prism")]
    verification = {side: verify_ir(args.opt, file) for side, file in zip(("rust", "prism"), ir)}
    row = dict(source=pair["source"], llvm=pair["llvm"], verification=verification,
               identical=pair["llvm"]["rust"] == pair["llvm"]["prism"])
    if not all(v["passed"] for v in verification.values()):
        return row
    counts = {side: measure(file, args.host.parent.parent / "runtime", path,
                            expected, allocations=True)
              for side, file in zip(("rust", "prism"), ir)}
    row.update(costs=counts, resources=costs(counts))
    try:
        audit, _, _ = compare(*(file.read_text() for file in ir))
        row.update(differences=audit["differences"], helpers=audit["helper_delta"])
        for side in counts:
            counts[side]["body_lines"] = audit["inputs"][side]["body_lines"]
    except ValueError as e:
        row["llvm_diagnostic"] = str(e)
    return row


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("reference", "host", "output"):
        parser.add_argument(key, type=lambda p: Path(p).absolute())
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--budget", type=int, default=12, help="reduction attempts per failing route")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--effects", action="store_true", help="score state replay and cleanup order")
    selection.add_argument("--constructors", action="store_true",
                           help="separate recursion, rendering and multishot costs")
    selection.add_argument("--lists", action="store_true", help="score list callbacks, fusion and constructor recursion")
    selection.add_argument("--resumptions", action="store_true", help="check cleanup laws without benchmarking")
    selection.add_argument("--suite", action="store_true", help="also check linked Core workloads")
    parser.add_argument("--runs", type=int, default=0, help="serial clean builds and runs per side after qualification")
    parser.add_argument("--backend-opt", default="2", choices=tuple("0123sz"), help="timed builds only")
    parser.add_argument("--budgets", type=Path, help="same JSON overrides as just scoreboard")
    parser.add_argument("--enforce-budgets", action="store_true", help="require timed handover thresholds")
    parser.add_argument("--guard-costs", action="store_true", help="reject allocation or RC growth against --baseline")
    parser.add_argument("--baseline", type=Path, help="prior scoreboard.json for the same cases")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    if args.runs < 0 or args.enforce_budgets and args.runs < 5:
        parser.error("use nonnegative --runs and at least five for budget enforcement")
    if args.guard_costs and not args.baseline:
        parser.error("--guard-costs requires --baseline")
    if args.resumptions and (args.runs or args.baseline):
        parser.error("resumptions are semantic controls only")
    args.targets = limits(args.budgets)
    args.cc = shutil.which(os.environ.get("PRISM_CC", "clang"))
    args.opt = shutil.which("opt") or shutil.which("opt-22")
    if not args.resumptions and not (args.opt and args.cc):
        parser.error("need LLVM opt and clang")
    root = Path(__file__).resolve().parents[1]
    paths = sorted((root / "tests/optimizer/cases").glob("*.pr")) + [TRACE]
    args.levels = (1, 0, 2)
    args.routes = ("interp", *ROUTES)
    args.ir_levels = args.levels
    for level in args.ir_levels:
        ir_directory(args.output, level).mkdir(parents=True)
    if args.effects:
        paths = [TRACE, root / "fixtures/core/Cell.pr", root / "fixtures/core/Cleanup.pr",
                 root / "tests/lowering/cases/StateReplay.pr", root / "tests/lowering/cases/UnwindOrder.pr"]
    elif args.constructors:
        paths = list(probes(args.output, root / "tests/lowering/cases/ConstructorLoops.pr"))
    elif args.lists:
        paths = [root / "tests/lowering/cases" / f"{name}.pr"
                 for name in ("ListCallbacks", "ListFusion", "ConstructorLoops")]
    elif args.suite:
        fixtures = root / "fixtures/core"
        paths.extend(fixtures / f"{name}.pr" for name in
                     ("Identity", "Map", "Poly", "Ask", "Cell", "Cleanup"))
    if args.names:
        paths = [p for p in paths if p.stem in args.names]
        if set(args.names) != {p.stem for p in paths}:
            parser.error("unknown optimizer case")
    if args.resumptions:
        paths = list(programs(args.output))
    args.observer = args.output / "observe"
    subprocess.run([args.reference, PACKAGE / "tools/Observe.pr", "-o", args.observer], check=True)
    compile_worker(args)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = dict(pool.map(lambda p: check(args, p), paths))
    output = args.output / "scoreboard.json"
    save(output, rows)
    failures = [name for name, row in rows.items() if row.get("failed")]
    invalid = [] if args.resumptions else [
        (name, key, side) for name, row in rows.items() if not row.get("failed")
        for key, result in row.items() for side, verdict in result["verification"].items()
        if not verdict["passed"]]
    summary = dict(execution_failures=failures, verification_failures=invalid,
                   tools=tools(args), host=platform.platform(), runs=args.runs,
                   provisional=args.runs < 5, backend_opt=args.backend_opt, levels={})
    save(args.output / "summary.json", summary)
    if failures or invalid:
        raise SystemExit(f"Execution failures {failures}, verification failures {invalid}. See {args.output}.")
    print(f"{len(rows) * len(args.routes) * len(args.levels)} executions agreed.", flush=True)
    if args.resumptions:
        check_controls(rows)
        print("Resumption laws and changed-answer control passed.")
        return
    old = json.loads(args.baseline.read_text()) if args.baseline else None
    if old is not None and old.keys() != rows.keys():
        raise SystemExit("baseline and candidate must contain the same programs")
    summary["llvm_tools"] = {t: subprocess.check_output([t, "--version"], text=True)
                             for t in (args.cc, args.opt)}
    failed = False
    for level in sorted(args.levels):
        key = f"O{level}"
        if args.runs:
            for path in paths:
                pair = checked_pair(ir_directory(args.output, level), path.stem)
                expected = pair["observations"]["interp-0"]
                rows[path.stem][key]["performance"] = performance(args, path, level, expected)
        result = summarize(rows, key, old)
        summary["levels"][key] = result
        failed |= bool((args.guard_costs and result["regressions"]) or
                       (args.enforce_budgets and result["misses"]))
        print(f"{key}   Rust / Prism", flush=True)
        for metric, values in result["totals"].items():
            print(f"  {metric:24} {values['rust']:10} / {values['prism']:10}")
        for label in ("misses", "regressions"):
            if result[label]:
                print(f"  {label}: {result[label]}")
        save(output, rows)
        save(args.output / "summary.json", summary)
    if failed:
        raise SystemExit("Selected performance budgets exceeded")


if __name__ == "__main__":
    main()
