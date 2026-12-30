"""Darwin-only exclusive REPL intervals from a private unified LLVM build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from repl_bench import CASES
import seed
import single_binary
import successor

STAGES = ("check", "elaborate", "execute", "render", "display")
FIELDS = ("instructions", "cycles", "bytes", "cells", "increments", "decrements", "visits")
HOOKS = {
    "Interactive.entry": 0,
    "Elaborate.elaborate_module": 1,
    "Core.Evaluate.run_session": 2,
    "Core.Evaluate.enter": None,
    "Interactive.with_effects": 4,
    "Interactive.read_entry": len(STAGES),
}


def instrument(src, dest):
    pending = {"prismfn_" + k.replace(".", "Zd"): v for k, v in HOOKS.items()}
    hook = ""
    with src.open() as inp, dest.open("x") as out:
        for line in inp:
            if line.startswith("define "):
                symbol = line.partition("@")[2].partition("(")[0]
                if symbol in pending:
                    stage = pending.pop(symbol)
                    if stage is None:
                        if "i64 %arg3)" not in line:
                            raise ValueError("unexpected evaluator ABI")
                        hook = "repl_enter(i64 %arg3)"
                    else:
                        hook = f"repl_phase(i64 {stage})"
            out.write(line)
            if hook and line.strip() == "entry:":
                out.write(f"  call void @{hook}\n")
                hook = ""
            if hook and line.startswith("}"):
                raise ValueError("missing function entry")
        if pending:
            raise ValueError(f"missing REPL boundaries {pending}")
        out.write("declare void @repl_phase(i64)\ndeclare void @repl_enter(i64)\n")


def parse(stderr):
    phases = {}
    for line in stderr.splitlines():
        if line.startswith("phase "):
            _, i, *values = line.split()
            if int(i) in phases:
                raise ValueError("duplicate phase")
            stats = dict(zip(FIELDS, map(int, values), strict=True))
            # RC tracing is disabled because it changes the fast path.
            phases[int(i)] = {k: v for k, v in stats.items() if k not in ("increments", "decrements")}
    for field, name in [("cells", "cells"), ("bytes", "cell bytes")]:
        total = sum(row[field] for row in phases.values())
        if f"prism: {total} {name} allocated" not in stderr.splitlines():
            raise ValueError(f"{field} accounting mismatch")
    result = {"startup": phases.pop(0), "input_and_shutdown": phases.pop(63)}
    for i, (name, _, _) in enumerate(CASES):
        row = {}
        for j, label in enumerate(STAGES):
            key = i * len(STAGES) + j + 1
            if label == "elaborate" and name.startswith("repeat"):
                if key in phases:
                    raise ValueError(f"expected a checked Core hit for {name}")
                continue
            row[label] = phases.pop(key)
            if row[label]["visits"] != 1:
                raise ValueError(f"unexpected visit count for {name} {label}")
            if not row[label]["instructions"]:
                raise ValueError(f"missing instructions for {name} {label}")
        result[name] = row
    if phases:
        raise ValueError("unexpected submissions")
    return result


def answers(stdout):
    # A result type alone cannot tell us whether a cached println ran twice.
    lines = stdout.decode().splitlines()
    if not lines or not lines[0].startswith("prism "):
        raise ValueError("missing REPL banner")
    expected = []
    for name, expr, marker in CASES:
        if "range" in name or "short" in name:
            n = int(expr[4:-1])
            expected.append(f"{list(range(1, n + 1))} : List(Int)")
        else:
            if "println" in name:
                expected.append(json.loads(expr[len("println("):-1]))
            expected.append(marker.decode())
    if lines[1:] != expected:
        raise ValueError("unexpected REPL output")


def build(previous, work):
    work.mkdir()
    source = seed.ROOT
    resources = work / "resources"
    successor.pinned_resources(resources, source)
    single_binary.emit(source, resources, work / "plain", previous, "clang", 2)
    return work


def profile(project, work):
    work.mkdir()
    ir = project / "plain/prism.ll"
    instrument(ir, work / "prism.ll")
    seed.sources("runtime", work / "headers")
    obj = work / "probe.o"
    subprocess.run(["clang", "-O2", "-I", work / "headers", "-c", HERE / "repl_probe.c",
                    "-o", obj], check=True)
    binary = single_binary.link(seed.ROOT, project / "resources", work, "clang", 2,
                                extra_objects=[obj])
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(HOME=tmp, TMPDIR=tmp, PATH=os.environ["PATH"], PRISM_CHECK_LEAKS="1",
                   PRISM_ALLOC_STATS="1")
        data = "".join(expr + "\n" for _, expr, _ in CASES) + ":quit\n"
        trial = subprocess.run([binary, "repl"], input=data.encode(), env=env, cwd=tmp,
                               timeout=90, capture_output=True)
    (work / "stderr").write_bytes(trial.stderr)
    (work / "stdout").write_bytes(trial.stdout)
    trial.check_returncode()
    answers(trial.stdout)
    if b"prism: 0 cells leaked" not in trial.stderr:
        raise ValueError("failed leak check")
    result = dict(ir=hashlib.sha256(ir.read_bytes()).hexdigest(), phases=parse(trial.stderr.decode()))
    (work / "profile.json").write_text(json.dumps(result, indent=2) + "\n")
    print(work / "profile.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--previous", type=Path)
    choice.add_argument("--prepared", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    project = args.prepared.resolve() if args.prepared else build(args.previous.resolve(), work.with_suffix(".base"))
    profile(project, work)
