"""Compare self-hosted rebuilds with identical Core settings and different code generators.

Run just compiler-scoreboard IMAGE OUTPUT. Preparation builds both tools for every
route. Each pair rebuilds the driver from a fresh source copy. Use --both for
the frontend too. A separate, untimed rebuild measures allocation and RC traffic
because PRISM_RC_STATS disables the ARM64 inline count path.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from rebuild import counters, digest, tree_digest

ROUTES = {"llvm-O0": ("llvm", "0"), "llvm-O2": ("llvm", "2"),
          "native-stack": ("native-stack", "0"), "native-scan": ("native-scan", "0")}
SOURCES = {"compiler": "src/Compiler.pr", "frontend": "src/Main.pr"}
DARWIN = sys.platform == "darwin"
# On Darwin, time reports instructions for its direct child only. CPU and
# maximum RSS, in contrast, include waited-for children. Wrap each frontend.
TIME = ["/usr/bin/time", "-lp"] if DARWIN else [
    "/usr/bin/time", "-f", "real %e\nuser %U\nsys %S\n%M maximum resident set size"]


def snapshot(src, dst):
    dst.mkdir()
    for name in ("src", "vendor"):
        shutil.copytree(src / name, dst / name)
    for name in ("prism.pr", "prism.lock"):
        shutil.copy2(src / name, dst / name)


def command(driver, route, unit):
    backend, level = ROUTES[route]
    return [driver, "build", "--backend", backend, "--backend-opt", level,
            "-O1", SOURCES[unit], "-o", unit]


def environment(home, work, cc, worker):
    return dict(PATH=os.environ["PATH"], LC_ALL="C", TZ="UTC", HOME=str(work),
                TMPDIR=str(work), PRISM_COMPILER_CACHE="0", PRISM_HOME=str(home),
                PRISM_FRONTEND=str(worker), PRISM_CC=str(cc))


def prepare(home, tree, cc, hosts, route):
    dest = hosts / route
    dest.mkdir(parents=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp) / "project"
        snapshot(tree, work)
        env = environment(home, work, cc, home / "bin/frontend")
        for unit in SOURCES:
            print(f"preparing {route}/{unit}", flush=True)
            subprocess.run(command(home / "bin/compiler", route, unit), cwd=work,
                           env=env, check=True)
            shutil.copy2(work / unit, dest / unit)


def wrapper(path, tool):
    # Redirect diagnostics separately so instrumentation from successful
    # child processes is retained even when the driver consumes stderr.
    label = 'frontend.$1.$$' if tool == "frontend" else 'cc.$$'
    path.write_text(f'''#!/bin/sh
set -eu
log="$SCORE_LOG/{label}"
exec {shlex.join(TIME)} -o "$log.time" "$SCORE_{tool.upper()}" "$@" 2>"$log.err"
''')
    path.chmod(0o755)


def read_time(path):
    text = path.read_text()
    def number(key):
        match = re.search(rf"^{key}\s+([0-9.]+)$", text, re.M)
        if not match:
            raise ValueError(f"missing {key} in {path}")
        return float(match[1])
    def counter(label):
        match = re.search(rf"^\s*(\d+)\s+{label}$", text, re.M)
        return (int(match[1]) or None) if match else None

    rss = re.search(r"^\s*(\d+)\s+maximum resident set size$", text, re.M)
    if not rss:
        raise ValueError(f"missing maximum RSS in {path}")
    return dict(wall=number("real"), cpu=number("user") + number("sys"),
                instructions=counter("instructions retired"), cycles=counter("cycles elapsed"),
                rss=int(rss[1]) * (1 if DARWIN else 1024))


def total(rows, key):
    values = [r[key] for r in rows]
    return sum(values) if values and None not in values else None


def metrics(folder, route, elapsed, lowered=False):
    driver = read_time(folder / "driver.time")
    workers = sorted(folder.glob("frontend.*.time"))
    mode = "machine" if not lowered and ROUTES[route][0] == "llvm" else "lowered"
    if len(list(folder.glob(f"frontend.{mode}.*.time"))) != 1:
        raise ValueError(f"missing or repeated {mode} frontend in {folder}")
    front = [read_time(p) for p in workers]
    cc = [read_time(p) for p in folder.glob("cc.*.time")]
    if not cc and not lowered:
        raise ValueError(f"missing C driver in {folder}")
    instructions = total([driver, *front], "instructions")
    cycles = total([driver, *front], "cycles")
    row = {"wall": elapsed, "cpu": driver["cpu"], "rss": driver["rss"],
           "instructions": instructions, "cycles": cycles,
           "ipc": instructions / cycles if instructions and cycles else None,
           "driver_instructions": driver["instructions"],
           "frontend_instructions": total(front, "instructions")}
    for key in ("wall", "cpu"):
        row["frontend_" + key] = total(front, key)
        row["cc_" + key] = total(cc, key) if cc else 0
        # Builds issue synchronous frontend and toolchain requests.
        row["driver_" + key] = max(0, row[key] - total(front + cc, key))
    return row


def traffic(folder):
    workers = [counters(p) for p in folder.glob("frontend.*.err")]
    if not workers:
        raise ValueError(f"missing frontend counters in {folder}")
    driver = counters(folder / "driver.err")
    frontend = {k: total(workers, k) for k in driver}
    return {"driver": driver, "frontend": frontend,
            "total": {k: driver[k] + frontend[k] for k in driver}}


def trial(home, tree, cc, hosts, route, unit, folder, counted, *, lowered=False):
    folder.mkdir(parents=True)
    print(folder, flush=True)
    tools = hosts / route
    with TemporaryDirectory() as tmp:
        work = Path(tmp) / "project"
        snapshot(tree, work)
        wrapper(folder / "worker", "frontend")
        wrapper(folder / "clang", "cc")
        env = environment(home, work, folder / "clang", folder / "worker")
        env.update(SCORE_LOG=str(folder), SCORE_CC=str(cc),
                   SCORE_FRONTEND=str(tools / "frontend"))
        if counted:
            env.update(PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1", PRISM_CHECK_LEAKS="1")
        driver = tools / "compiler"
        argv = ([driver, "dump", "lowered", "-O1", SOURCES[unit]] if lowered
                else command(driver, route, unit))
        with (folder / "driver.err").open("wb") as log, (work / "stdout").open("wb") as out:
            start = monotonic()
            run = subprocess.run([*TIME, "-o", folder / "driver.time", *argv],
                                 cwd=work, env=env, stderr=log, stdout=out)
            elapsed = monotonic() - start
        if run.returncode:
            raise RuntimeError(f"{route} exited {run.returncode}, see {folder}/*.err")
        output = work / ("stdout" if lowered else unit)
        row = traffic(folder) if counted else metrics(folder, route, elapsed, lowered)
        row.update(size=output.stat().st_size, sha256=digest(output))
        if not lowered:
            row["matches_host"] = row["sha256"] == digest(tools / unit)
        (folder / "result.json").write_text(json.dumps(row, indent=2) + "\n")
        print(row, flush=True)
        return row


def combine(samples, counts, lowered):
    """Only compare instrumentation with clean builds of the same exact program."""
    if len({r["sha256"] for r in [*samples, counts]}) != 1:
        raise ValueError("the clean and counted builds produced different executables")
    timing = {k: median(r[k] for r in samples) if all(r[k] is not None for r in samples) else None
              for k in samples[0] if k not in ("sha256", "matches_host")}
    instructions = [r["instructions"] for r in samples]
    spread = None
    if len(samples) > 1 and timing["instructions"]:
        spread = 100 * (max(instructions) - min(instructions)) / timing["instructions"]
    return dict(median=timing, instruction_spread_pct=spread,
                samples=samples, counts=counts, lowered=lowered,
                fixed_point=all(r["matches_host"] for r in [*samples, counts]))


def load_unit(folder, runs):
    def read(name):
        return json.loads((folder / name / "result.json").read_text())
    return combine([read(str(n + 1)) for n in range(runs)], read("counts"), read("lowered"))


def scaled(value, divisor=1e9):
    return "n/a" if value is None else f"{value / divisor:,.2f}"


def markdown(data):
    lines = ["# Compiler rebuild scoreboard", "",
             f"{data['system']} · {data['runs']} clean builds per route · Prism -O1",
             "", data["compiler"], "", f"Source fingerprint `{data['source_sha256']}`", "",
             "Each frontend and driver pair rebuilds the same source with the backend that built the pair. "
             "Preparation is excluded. Times and instruction counts are medians. "
             "Use retired instructions to compare Prism work on a busy host. "
             "They exclude external tools, so use total CPU to include Clang and linking.", ""]
    if "notes" in data:
        lines += [data["notes"], ""]
    for unit, routes in data["units"].items():
        lines += [f"## {SOURCES[unit]}", "",
                  "| Route | Prism Ginst | Spread % | CPU s | Wall s | Peak RSS MiB | Output MiB | Fixed point |",
                  "|---|---:|---:|---:|---:|---:|---:|---|"]
        for name, record in routes.items():
            m = record["median"]
            lines.append(f"| {name} | {scaled(m['instructions'])} | "
                         f"{scaled(record['instruction_spread_pct'], 1)} | {m['cpu']:.2f} | {m['wall']:.2f} | "
                         f"{scaled(m['rss'], 2**20)} | {scaled(m['size'], 2**20)} | "
                         f"{'yes' if record['fixed_point'] else 'no'} |")
        lines += ["", "### Where the work runs", "",
                  "| Route | Frontend Ginst | Driver Ginst | Frontend CPU s | Driver CPU s | Clang + link CPU s |",
                  "|---|---:|---:|---:|---:|---:|"]
        for name, record in routes.items():
            m = record["median"]
            lines.append(f"| {name} | {scaled(m['frontend_instructions'])} | {scaled(m['driver_instructions'])} | "
                         f"{m['frontend_cpu']:.2f} | {m['driver_cpu']:.2f} | {m['cc_cpu']:.2f} |")
        lines += ["", "The LLVM frontend emits LLVM IR. The native frontend emits lowered IR and the driver "
                  "selects instructions and writes the object. The independent `dump lowered` probe stops "
                  "at the same boundary on all four routes. Its output must match byte for byte.",
                  "", "### Prism hardware counters", "",
                  "| Route | Build Gcycles | Build IPC | Lowered Ginst | Lowered Gcycles | Lowered IPC |",
                  "|---|---:|---:|---:|---:|---:|"]
        for name, record in routes.items():
            m, probe = record["median"], record["lowered"]
            lines.append(f"| {name} | {scaled(m['cycles'])} | {scaled(m['ipc'], 1)} | "
                         f"{scaled(probe['instructions'])} | {scaled(probe['cycles'])} | {scaled(probe['ipc'], 1)} |")
        lines += ["", "Gcycles means billions of cycles and IPC means instructions per cycle. "
                  "Each route runs the lowered probe once. Core placement and system load can affect IPC.",
                  "", "### Allocation and reference counting", "",
                  "| Route | Total GiB | Frontend GiB | Driver GiB | Million cells | Million retains | Million releases |",
                  "|---|---:|---:|---:|---:|---:|---:|"]
        for name, record in routes.items():
            c = record["counts"]["total"]
            lines.append(f"| {name} | {scaled(c['allocated_bytes'], 2**30)} | "
                         f"{scaled(record['counts']['frontend']['allocated_bytes'], 2**30)} | "
                         f"{scaled(record['counts']['driver']['allocated_bytes'], 2**30)} | "
                         f"{scaled(c['cells'], 1e6)} | "
                         f"{scaled(c['rc_inc'], 1e6)} | {scaled(c['rc_dec'], 1e6)} |")
        lines += [""]
    lines += ["Ginst means billions of retired instructions. Spread is the range divided by the median. "
              "Unavailable counters appear as n/a. "
              "Driver CPU is total CPU less frontend and toolchain CPU. Peak RSS is the largest "
              "individual process peak. Allocation counts sum requested cell sizes, including cell cache hits.",
              "", "Counters come from a separate leak-checked rebuild because RC statistics change "
              "the fast path. A fixed point requires every rebuilt executable, including the counted "
              "one, to match its builder byte for byte.", ""]
    return "\n".join(lines)


def report(root, info, units, runs):
    data = dict(info, runs=runs, units={})
    for unit in units:
        records = {name: load_unit(root / "results" / name / unit, runs) for name in ROUTES}
        if len({r["lowered"]["sha256"] for r in records.values()}) != 1:
            raise ValueError(f"different lowered IR for {unit}")
        data["units"][unit] = records
    (root / "scoreboard.json").write_text(json.dumps(data, indent=2) + "\n")
    summary = markdown(data)
    (root / "scoreboard.md").write_text(summary)
    print(summary)
    if not all(row["fixed_point"] for rows in data["units"].values() for row in rows.values()):
        raise ValueError("one or more rebuilt executables differ from their builders")


def metadata(tree, home, hosts, cc):
    return dict(system=f"{platform.system()} {platform.release()} {platform.machine()}",
                source_sha256=tree_digest(tree), compiler=subprocess.check_output(
                    [cc, "--version"], text=True).splitlines()[0],
                inputs={key: tree_digest(home / key) for key in ("lib", "runtime")},
                tools={r: {u: digest(hosts / r / u) for u in SOURCES} for r in ROUTES},
                flags={r: command("compiler", r, "compiler")[2:-3] for r in ROUTES})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path, help="installed seed with both native allocators")
    parser.add_argument("output", type=Path, help="new directory for the snapshot, logs and reports")
    parser.add_argument("--runs", type=int, default=2, help="clean trials per route")
    parser.add_argument("--both", action="store_true", help="also rebuild src/Main.pr")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    cc = shutil.which(os.environ.get("PRISM_CC", "clang"))
    if not cc or not Path(TIME[0]).is_file():
        parser.error("requires clang and /usr/bin/time (BSD time on macOS, GNU time on Linux)")
    root = args.output.resolve()
    root.mkdir(parents=True)
    tree, home, hosts = root / "tree", root / "seed", root / "hosts"
    snapshot(ROOT, tree)
    for name in ("bin", "lib", "runtime"):
        shutil.copytree(args.image / name, home / name)
    if not (tree / "src/Stage0.pr").exists():
        shutil.copyfile(home / "lib/packages/Stage0.pr", tree / "src/Stage0.pr")
    for route in ROUTES:
        prepare(home, tree, cc, hosts, route)
    info = metadata(tree, home, hosts, cc)
    units = list(SOURCES) if args.both else ["compiler"]
    for unit in units:
        for n in range(args.runs):
            for route in (reversed(ROUTES) if n % 2 else ROUTES):
                folder = root / "results" / route / unit / str(n + 1)
                trial(home, tree, cc, hosts, route, unit, folder, False)
        for route in ROUTES:
            folder = root / "results" / route / unit
            trial(home, tree, cc, hosts, route, unit, folder / "counts", True)
            trial(home, tree, cc, hosts, route, unit, folder / "lowered", False, lowered=True)
    report(root, info, units, args.runs)


if __name__ == "__main__":
    main()
