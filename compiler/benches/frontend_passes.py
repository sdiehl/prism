"""Split the allocation counters of a frozen packaged rebuild by frontend pass.

Run with a native-rebuild report, its frozen C runtime source and -o FILE.
Example: python3 benches/frontend_passes.py target/native/rebuild-XXX/report.json
    --runtime-src /path/to/frozen/runtime -o passes.json [--timings]

Only temporary copies of the driver and frontend are instrumented. The stage
and original report must remain in place. Names are milestones in execution
order, not inclusive function costs. The transfer interval includes splitting
the reply and saving both artifacts. Pipe and launch costs are in the driver
request intervals. With --timings those intervals include the child process,
so the summary subtracts child durations before adding their breakdown.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from frozen_stage import copy_inputs, seat
from native_bootstrap import PHASES, environment, link_tools
from rebuild import counters, digest, tree_digest

DRIVER = [
    ("config_request", "Driver.Worker.request"),
    ("native_request", "Driver.Worker.request"),
    ("transfer", "Backend.Capture.capture"),
    ("decode", "Backend.Pipeline.emit_native_ir"),
    ("ownership", "Ownership.Pipeline.own_native"),
    ("llvm", "Backend.Emit.emit_module"),
    ("render", "LLVM.Print.render"),
    ("linker", "Backend.Pipeline.link_ir"),
]
# First entry through the named function starts an interval. The two library
# passes straddle the retry of prelude inference. Config skips native output.
BOUNDARIES = [
    ("load", "Frontend.Parser.parse_source_items"),
    ("imports", "Frontend.Resolve.read_sources"),
    ("signatures", "Infer.infer_sources"),
    ("prelude", "Infer.Project.infer_program"),
    ("library_seed", "Infer.Module.library_pass"),
    ("library_check", "Infer.Module.library_pass"),
    ("headers", "Infer.Project.source_headers"),
    ("source_plans", "Infer.Project.solve_project"),
    ("library_plans", "Infer.Project.library_plans"),
    ("library_edges", "Infer.Project.prelude_edges"),
    ("reachability", "Infer.Project.settled_calls"),
    ("entry", "Infer.Project.world_entry"),
    ("prelude_inputs", "Infer.Project.prelude_inputs"),
    ("inference", "Infer.Project.check_group"),
    ("methods", "Infer.Project.emit_project"),
    ("layouts", "Elaborate.elaborate_module"),
    ("hir_headers", "Infer.HIR.build_hir"),
    ("bodies", "Elaborate.function_body"),
    ("link", "Elaborate.link_methods"),
    ("optimize", "Driver.Native.selected_core"),
    ("core", "Core.Wire.checked_document"),
    ("core_encoding", "Core.Wire.encode_document"),
    ("lower", "Lower.lower_module"),
    ("config_projection", "Driver.Configure.projection"),
]
# Effect lowering returns pending work to the driver. Even source-level pure
# functions may finish after their LLVM return, so use the next consumer to
# close each interval. A transition is valid only from the named phase(s).
TRANSITIONS = [
    ("lex_tables", "Frontend.Lexer.tokenize", ["load", "imports", "desugar"]),
    ("lex", "Syntax.Lex.lx_loop", ["lex_tables"]),
    ("layout", "Syntax.Layout.layout_tokens", ["lex"]),
    # ly_step consumes the first gap before ly_prev_line. The second
    # includes construction of the next state until control returns to ly_run.
    ("gap_and_resume", "Syntax.Layout.ly_gap", ["layout"]),
    ("layout", "Syntax.Layout.ly_prev_line", ["gap_and_resume"]),
    ("layout", "Syntax.Layout.ly_opens_decl", ["gap_and_resume"]),
    ("layout", "Syntax.Layout.ly_same_line", ["gap_and_resume"]),
    ("layout", "Syntax.Layout.ly_run", ["gap_and_resume"]),
    ("parse", "Syntax.Parse.parse_program_tokens", ["layout"]),
    ("quotes", "Desugar.Reflect.splice_quotes", ["parse"]),
    ("desugar", "Frontend.Desugar.expand_items", ["quotes"]),
    ("imports", "Frontend.Resolve.imports", ["desugar"]),
    ("lower_encoding", "Json.encode", ["lower"]),
]


def labels(driver):
    markers = DRIVER if driver else BOUNDARIES
    recurrent = [] if driver else [name for name, _, _ in TRANSITIONS]
    return list(dict.fromkeys(["startup", *(name for name, _ in markers), *recurrent]))

# Wire order emitted by frontend_probe.c.
FIELDS = ("cells", "allocated_bytes", "rc_inc", "rc_dec")


def instrument(src, dest, driver=False):
    instrument_phases(src, dest, labels(driver), DRIVER if driver else BOUNDARIES,
                      [] if driver else TRANSITIONS)


def instrument_phases(src, dest, names, boundaries, transitions, *, groups=False):
    points = defaultdict(list)
    for name, fn in boundaries:
        points[fn].append(("mark", name, len(points[fn]) + 1))
    for name, fn, allowed in transitions:
        mask = sum(1 << names.index(key) for key in allowed)
        points[fn].append(("transition", name, mask))
    if len(names) > 63:
        raise ValueError("phase mask overflow")
    points = {"prismfn_" + fn.replace(".", "Zd"): actions for fn, actions in points.items()}
    # Current compilers check methods and audit the prelude after solving
    # the last group. Older frozen sources only expose emit_project.
    stop = "finish_project" if "prismfn_InferZdProjectZdfinish_project" in points else "emit_project"
    markers = {"prismfn_InferZdProjectZdcheck_group": "%arg1",
               f"prismfn_InferZdProjectZd{stop}": "0"} if groups else {}
    pending = []
    marker = None
    with src.open() as inp, dest.open("w") as out:
        for line in inp:
            if line.startswith("define "):
                symbol = line.split("@", 1)[1].split("(", 1)[0]
                pending = points.pop(symbol, [])
                marker = markers.pop(symbol, None)
                if marker == "%arg1" and "i64 %arg1," not in line:
                    raise ValueError("unexpected check_group signature")
            out.write(line)
            if marker and line.strip() == "entry:":
                out.write(f"  call void @frontend_group(i64 {marker})\n")
                marker = None
            if pending and line.strip() == "entry:":
                for action, name, argument in pending:
                    index = names.index(name)
                    out.write(f"  call void @frontend_{action}(i64 {index}, i64 {argument})\n")
                pending = []
            if (pending or marker) and line.startswith("}"):
                raise ValueError(f"unsupported body for {symbol}")
        out.write("declare void @frontend_mark(i64, i64)\n"
                  "declare void @frontend_transition(i64, i64)\n")
        if groups:
            out.write("declare void @frontend_group(i64)\n")
    if points or markers:
        raise ValueError(f"missing frontend functions {[*points, *markers]}")


def build(stage, runtime, folder, cc, timed, tool):
    driver = tool == "compiler"
    instrument(stage / (tool + ".ll"), folder / "observed.ll", driver)
    flags = ["-DPROFILE_CLOCK"] if timed else []
    subprocess.run([cc, "-O2", "-ffp-contract=off", "-I", runtime, *flags,
                    f"-DPASS_COUNT={len(labels(driver))}", "-c", HERE / "frontend_probe.c",
                    "-o", "phase.o"], cwd=folder, check=True)
    subprocess.run([cc, "-O0", "-Wno-override-module", "observed.ll", "phase.o",
                    stage / "runtime/libprism_rt.a", stage / "runtime/libprism_libm.a",
                    "-lm", "-pthread", "-o", tool], cwd=folder, check=True)


def parse(log, mode, expected, timed):
    names = labels(mode == "driver")
    boundaries = DRIVER if mode == "driver" else BOUNDARIES
    order = [name for name, _ in boundaries]
    if mode == "config":
        order = order[:order.index("optimize")] + ["config_projection"]
    elif mode == "native":
        order.remove("config_projection")
    rows, seconds, seen = {}, {}, []
    for line in log.read_text().splitlines():
        if line.startswith("begin "):
            seen.append(names[int(line.split()[1])])
        elif line.startswith("pass "):
            _, i, entries, *values = line.split()
            row = dict(zip(FIELDS, map(int, values), strict=True))
            if int(i) != len(rows) or min(row.values()) < 0:
                raise ValueError("duplicate, missing or invalid counter row")
            rows[names[int(i)]] = dict(entries=int(entries), **row)
        elif line.startswith("seconds "):
            _, i, value = line.split()
            seconds[names[int(i)]] = float(value)
    if seen != order or list(rows) != names or list(seconds) != (names if timed else []):
        raise ValueError(f"{log}: unexpected phase sequence {seen}")
    if mode != "driver":
        files = rows["parse"]["entries"]
        if not files or any(rows[key]["entries"] != files for key in
                            ("lex_tables", "lex", "quotes", "desugar")):
            raise ValueError(f"{log}: incomplete source traversal")
        if rows["layout"]["entries"] != files + rows["gap_and_resume"]["entries"]:
            raise ValueError(f"{log}: unbalanced layout probes")
    totals = {key: sum(row[key] for row in rows.values()) for key in FIELDS}
    if counters(log) != totals or any(totals[key] != expected[key] for key in FIELDS):
        raise ValueError(f"{log}: allocation counts differ from frozen run: {totals} vs {expected}")
    for key, value in seconds.items():
        rows[key]["seconds"] = value
    return {name: row for name, row in rows.items() if row["entries"]}


def measure(work, env, unit, source, reference, timed):
    log = work / (unit + ".log")
    with log.open("wb") as out:
        subprocess.run(["bin/compiler", "build", "--save-temps", source, "-o", unit, "--backend-opt", "0"],
                       env=dict(env, WORKER_LOG=str(work / (unit + ".worker"))), cwd=work,
                       stdout=out, stderr=out, check=True, timeout=1800)
    for suffix, phase in PHASES:
        if digest(work / (unit + suffix)) != reference["outputs"][phase]["sha256"]:
            raise ValueError(f"{unit}: different {phase}")
    profiles = {"driver": parse(log, "driver", reference["driver"], timed)}
    if len(list(work.glob(f"{unit}.worker.*"))) != 2:
        raise ValueError(f"unexpected worker count for {unit}")
    calls = reference["worker_calls"]
    if sorted(c["mode"] for c in calls) != ["config", "native"]:
        raise ValueError("expected one manifest and one compilation")
    for call in calls:
        mode = call["mode"]
        path, = work.glob(f"{unit}.worker.{mode}.*")
        profiles[mode] = parse(path, mode, call, timed)
    return profiles


def summarize(units, timed):
    """Both tools together, stopping before LLVM emission in the driver."""
    fields = (*FIELDS, "seconds") if timed else FIELDS
    totals = defaultdict(lambda: dict.fromkeys(fields, 0))

    def add(label, row):
        for field in fields:
            totals[label][field] += row[field]

    for unit in units.values():
        for key, row in unit["native"].items():
            add(key, row)
        for row in unit["config"].values():
            add("manifest", row)
        for key in ("startup", "config_request", "native_request"):
            add("driver_requests", unit["driver"][key])
        add("transfer", unit["driver"]["transfer"])
        if timed:
            for mode in ("config", "native"):
                totals["driver_requests"]["seconds"] -= sum(
                    row["seconds"] for row in unit[mode].values())
    return dict(sorted(totals.items(), key=lambda pair: -pair[1]["allocated_bytes"]))


def profile(report, runtime, timed):
    frozen = json.loads(report.read_text())
    stage = seat(Path(frozen["stage2"]))
    if frozen["opt"] != "-O0" or not (stage / "prism.pr").is_file():
        raise ValueError("expected installed package bootstrap at O0")
    cc = frozen["cc"]
    # Preserve the path lengths recorded in the original worker counters.
    with TemporaryDirectory(prefix="rebuild-", dir=report.parent.parent) as tmp:
        root = Path(tmp)
        tools = link_tools(root)
        work = copy_inputs(stage, root / "run-1")
        for key, checksum in frozen["inputs"].items():
            if tree_digest(root / "run-1" / key) != checksum:
                raise ValueError(f"stale input {key}")
        folder = work / "bin"
        folder.mkdir()
        for unit in ("frontend", "compiler"):
            build(stage, runtime, folder, cc, timed, unit)
        wrapper = folder / "profile"
        wrapper.write_text('#!/bin/sh\nset -C\nexec bin/frontend "$@" 2>"$WORKER_LOG.$1.$$"\n')
        wrapper.chmod(0o755)
        env = environment(work, tools)
        env.update(PRISM_FRONTEND=str(wrapper), PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1",
                   PRISM_CHECK_LEAKS="1", PRISM_HOME=str(work), PRISM_CC=cc)
        profiles = {}
        # Replay in build order. Only the first unit unpacks the LLVM bundle.
        for unit, source in (("frontend", "src/Main.pr"), ("compiler", "src/Compiler.pr")):
            profiles[unit] = measure(work, env, unit, source, frozen["runs"][0]["units"][unit], timed)
            print(f"{unit}: all four artifacts and runtime counters match", flush=True)
        return dict(format="prism-frontend-passes-v1", baseline=digest(report),
                    runtime_source=digest(runtime / "prism_mem.c"), timed=timed, units=profiles,
                    frontend_and_transfer=summarize(profiles, timed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="original rebuild-*/report.json")
    parser.add_argument("--runtime-src", required=True, type=Path)
    parser.add_argument("--timings", action="store_true", help="enable clocks on a quiet host")
    parser.add_argument("-o", required=True, type=Path)
    args = parser.parse_args()
    result = profile(args.report.resolve(), args.runtime_src.resolve(), args.timings)
    for name, row in result["frontend_and_transfer"].items():
        duration = f" {row['seconds']:8.3f} s" if args.timings else ""
        print(f"{name:20} {row['allocated_bytes'] / 1e9:8.3f} GB{duration}")
    args.o.write_text(json.dumps(result, indent=2) + "\n")
