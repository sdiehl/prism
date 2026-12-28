"""Measure two frontend binaries compiling one frozen candidate tree.

Stage 2 always contains the candidate sources. Its compiler cost on a fixed
workload isolates the quality of code emitted by the two input frontends.
Only the candidate is required to reproduce its own frontend at stage 3.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from scoreboard import digest, files, measure, ROOT
from runtime import CC


def compile_one(front, image, source, level, work, label):
    cmd = [front, "machine", "--opt", str(level), "--lib", image / "lib",
           "--root", source.parent, source]
    darwin = sys.platform == "darwin"
    if darwin:
        cmd = ["/usr/bin/time", "-l", *cmd]
    env = dict(os.environ, PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1")
    try:
        stats = measure(cmd, work, env, work, label)
    except RuntimeError as error:
        raise RuntimeError((work / (label + ".err")).read_text()[:800]) from error
    log = (work / (label + ".err")).read_text()
    if log.count("prism: 0 cells leaked\n") != 1:
        raise RuntimeError(log[-800:])

    def counter(pattern):
        values = re.findall(pattern, log)
        if len(values) != 1:
            raise ValueError((pattern, values))
        return int(values[0])

    ir = work / (label + ".ll")
    (work / (label + ".out")).rename(ir)
    return ir, dict(llvm_bytes=ir.stat().st_size, llvm_sha256=stats["stdout"],
                    cells=counter(r"prism: (\d+) cells allocated"),
                    allocated_bytes=counter(r"prism: (\d+) cell bytes allocated"),
                    peak_rss_bytes=counter(r"(\d+)\s+maximum resident set size") if darwin else stats["rss"],
                    instructions=counter(r"(\d+)\s+instructions retired") if darwin else None,
                    seconds=stats["seconds"])


def link(ir, image, exe):
    rt = image / "runtime"
    subprocess.run([CC, "-O0", "-Wno-override-module", ir, rt / "libprism_rt.a",
                    rt / "libprism_libm.a", "-lm", "-pthread", "-o", exe],
                   check=True, timeout=300)


def compare(args, tmp):
    source = tmp / "src/Main.pr"
    shutil.copytree(args.src, source.parent)
    work = tmp / "work/Input.pr"
    work.parent.mkdir()
    shutil.copyfile(args.workload, work)
    inputs = files(source.parent)
    expected = args.expected.read_bytes()
    result = dict(level=args.level, clang=subprocess.check_output([CC, "--version"], text=True).splitlines()[0],
                  clang_opt=0, workload_sha256=digest(work), source=inputs,
                  library=files(args.image / "lib"), runtime=files(args.image / "runtime"))
    for label in ("before", "after"):
        front = getattr(args, label)
        out = tmp / label
        out.mkdir()
        ir, build = compile_one(front, args.image, source, args.level, out, "self")
        stage = out / "frontend"
        link(ir, args.image, stage)
        build["exe_bytes"] = stage.stat().st_size
        build["exe_sha256"] = digest(stage)
        workload_ir, run = compile_one(stage, args.image, work, args.level, out, "workload")
        program = out / "program"
        link(workload_ir, args.image, program)
        p = subprocess.run([program], cwd=out, capture_output=True, timeout=30,
                           env=dict(os.environ, PRISM_CHECK_LEAKS="1"))
        if (p.returncode, p.stdout, p.stderr) != (0, expected, b"prism: 0 cells leaked\n"):
            raise ValueError((label, p.returncode, p.stdout[:200], p.stderr[:200]))
        result[label] = dict(frontend_sha256=digest(front), build=build, workload=run)
        print(label, build, run, file=sys.stderr, flush=True)
    next_ir, rebuild = compile_one(stage, args.image, source, args.level, out, "stage3")
    # Use identical link paths for toolchains with path-dependent metadata.
    next_ir.replace(ir)
    link(ir, args.image, stage)
    rebuild["exe_bytes"] = stage.stat().st_size
    rebuild["exe_sha256"] = digest(stage)
    result["stage3"] = rebuild
    result["fixed"] = all(rebuild[k] == build[k] for k in ("llvm_sha256", "exe_sha256"))
    result["same_workload_ir"] = result["before"]["workload"]["llvm_sha256"] == run["llvm_sha256"]
    if (files(source.parent) != inputs or files(args.image / "lib") != result["library"]
            or files(args.image / "runtime") != result["runtime"] or digest(work) != result["workload_sha256"]):
        raise ValueError("inputs changed during comparison")
    result["change_pct"] = {}
    for phase in ("build", "workload"):
        a, b = (result[k][phase] for k in ("before", "after"))
        result["change_pct"][phase] = {key: round(100 * (b[key] / v - 1), 3)
                                       for key, v in a.items() if isinstance(v, (int, float)) and v}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("before", "after", "image", "workload", "expected"):
        parser.add_argument(arg, type=lambda s: Path(s).resolve())
    parser.add_argument("--src", type=Path, default=ROOT / "src")
    parser.add_argument("--level", type=int, default=2, choices=range(3))
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = compare(args, Path(folder))
    print(json.dumps(result, indent=2))
    if not result["fixed"]:
        raise SystemExit("candidate stage 2/3 frontend LLVM or executable differs")
