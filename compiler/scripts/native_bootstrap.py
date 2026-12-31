"""Rebuild the native toolchain twice in clean directories and compare outputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import mkdtemp
from time import monotonic

from build import DRIVER, FRONT, ROOT, OUT, build, stage_reference
import seed
from runtime import CC, RUNTIME, libraries

PHASES = ((".core", "Typed Core"), (".lowered", "effect lowering"),
          (".ll", "LLVM"), ("", "executable"))
UNITS = {"frontend": "src/Main.pr", "compiler": "src/Driver.pr"}


def link_tools(run):
    tools = run / "tools"
    tools.mkdir()
    for name in ("ld", "as", "xcrun", "dsymutil"):
        tool = shutil.which(name)
        if tool:
            (tools / name).symlink_to(tool)
    return tools


def environment(work, tools):
    for name in ("home", "tmp"):
        (work / name).mkdir()
    return {"PATH": str(tools), "HOME": str(work / "home"), "TMPDIR": str(work / "tmp"),
            "LC_ALL": "C", "TZ": "UTC", "PRISM_FRONTEND": str(work / "bin/frontend")}


def run_stage(work, name, source, env, cc, opt, installed=False):
    cmd = ["bin/compiler", "build", source, "lib", "runtime", name, cc, opt]
    if installed:
        cmd = ["bin/compiler", "build", "--save-temps", source, "-o", name, "--backend-opt", opt.removeprefix("-O")]
        env = dict(env, PRISM_HOME=str(work), PRISM_CC=cc)
    start = monotonic()
    with (work / f"{name}.log").open("wb") as log:
        with subprocess.Popen(cmd, cwd=work, env=env, stdout=log, stderr=log) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
    elapsed = monotonic() - start
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    record = {"seconds": round(elapsed, 3), "max_rss_bytes": peak,
              "cpu_seconds": round(usage.ru_utime + usage.ru_stime, 3),
              "exit": proc.returncode, "outputs": {}}
    for suffix, phase in PHASES:
        path = work / (name + suffix)
        if not path.is_file():
            break
        with path.open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        record["outputs"][phase] = {"bytes": path.stat().st_size, "sha256": digest}
    (work / f"{name}.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{work.name}/{name} {elapsed:.2f}s, peak {peak / 2**20:.1f} MiB", flush=True)
    if proc.returncode or len(record["outputs"]) != len(PHASES):
        print((work / f"{name}.log").read_text(errors="replace")[-2000:], file=sys.stderr)
        raise SystemExit(f"failed building {work.name}/{name} after {list(record['outputs'])}")
    return record


def compare(previous, current, name):
    for _, phase in PHASES:
        a, b = (run["outputs"][phase] for run in (previous, current))
        if a != b:
            raise SystemExit(f"{name} first differs at {phase}: {a} versus {b}")
        print(f"{name} {phase} identical ({a['bytes']} bytes)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="prepare stage one and C runtime")
    probes = parser.add_mutually_exclusive_group()
    probes.add_argument("--smoke", action="store_true", help="repeat a fixture with stage one")
    probes.add_argument("--stage2", action="store_true", help="compare the rebuilt tools on a fixture")
    parser.add_argument("--opt", choices=["0", "2"], default="0")
    parser.add_argument("--repeat", action="store_true", help="compare two independent bootstraps")
    args = parser.parse_args()
    cc = shutil.which(CC)
    if not cc:
        parser.error(f"missing compiler {CC}")
    first = bootstrap(args, cc)
    if args.repeat:
        second = bootstrap(args, cc)
        for name, record in first.items():
            compare(record, second[name], f"independent {name}")


def bootstrap(args, cc):
    if args.build:
        libraries()
        build()
    run = Path(mkdtemp(prefix="bootstrap-", dir=OUT))
    print(run, flush=True)
    tools = link_tools(run)
    tree = run / "inputs"
    stage_reference(tree / "src")
    seed.sources("lib", tree / "lib")
    shutil.copytree(RUNTIME, tree / "runtime")
    shutil.copyfile(ROOT / "tests/lowering/cases/BoxedChoice.pr", tree / "Choice.pr")
    binaries = {"compiler": DRIVER, "frontend": FRONT}
    previous = {}
    for number in (2, 3):
        work = run / f"stage{number}"
        shutil.copytree(tree, work)
        (work / "bin").mkdir()
        for name, path in binaries.items():
            shutil.copyfile(path, work / "bin" / name)
            (work / "bin" / name).chmod(0o755)
        env = environment(work, tools)
        fixture = run_stage(work, "choice", "Choice.pr", env, cc, "-O" + args.opt)
        if subprocess.check_output(["./choice"], cwd=work, env=env) != b"[2, 1]\n":
            raise SystemExit("incorrect multishot state")
        if number == 3:
            compare(previous["choice"], fixture, "choice")
        previous["choice"] = fixture
        if args.smoke or (args.stage2 and number == 3):
            continue
        for name, source in UNITS.items():
            record = run_stage(work, name, source, env, cc, "-O" + args.opt)
            if name in previous:
                compare(previous[name], record, name)
            previous[name] = record
        binaries = {name: work / name for name in UNITS}
    if args.smoke:
        print("fixture repeatability passed")
    elif args.stage2:
        print("rebuilt compiler fixture passed")
    else:
        print("native fixed point passed")
    return previous


if __name__ == "__main__":
    main()
