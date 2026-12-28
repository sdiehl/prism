"""Compare two native frontend builds of one frozen tree using an installed driver.

Run only trusted compiler builds. Instrument the exact LLVM that was bootstrapped.
The workload emits raw Core, so a change to the optimizer cannot excuse output drift.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory

from why_alloc import CC, COMPILER, RUST, build_tool, digest, measure, run
from frozen_stage import copy_inputs, packaged
from rebuild import tree_digest

ENTRY = "src/Main.pr"
WORKLOAD = ["core", "--lib", "lib", ENTRY]
CONSUMER = RUST / "packages/compiler-explain/examples/Rebuild.pr"


def profile(tool, stage, work, name, runs):
    copy_inputs(stage, work)
    capture = stage / "frontend.lowered"
    plain = work / "plain.ll"
    report = json.loads(run(tool, "installed", name, capture, plain, work / "observed.ll"))
    if plain.read_bytes() != (stage / "frontend.ll").read_bytes():
        raise ValueError("observer failed to reproduce frontend LLVM")
    if report["truncated"] or not report["sites"]:
        raise ValueError("need a complete allocation report with product sites")
    record = measure(work, report["sites"], "0", runs, WORKLOAD, work / "runtime")
    record.update(format="prism-alloc-profile-v1", subject=report["subject"],
                  function=name, backend=report["backend"], sites=report["sites"],
                  target=platform.platform(), clang=run(CC, "--version").decode().splitlines()[0],
                  runtime=tree_digest(work / "runtime"), opt="0",
                  workload=digest(json.dumps([WORKLOAD, tree_digest(work / "src"),
                                              tree_digest(work / "lib")]).encode()),
                  input=digest(capture.read_bytes()), observer=digest(tool.read_bytes()))
    return record


def environment(work):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(PRISM_CHECK_CACHE=str(work / "receipts"), PRISM_LIB=str(work / "lib"),
               PRISM_RUNTIME=str(work / "runtime"), PRISM_CC=CC)
    return env


def compile_candidate(image, baseline, dest):
    if packaged(baseline):
        raise ValueError("expected flattened native-bootstrap sources")
    work = copy_inputs(baseline, dest)
    run(image / "bin/prism", "build", ENTRY, "--save-temps", "-O", "1",
        "--backend-opt", "0", "-o", "frontend", cwd=work, env=environment(work))
    return work


def queries(image, work, out, name, effect, before, after):
    env = environment(work)
    exe = image / "bin/prism"

    def query(label, *args):
        result = run(exe, "why-" + label, *args, "--json", cwd=work, env=env)
        path = out / (label + ".json")
        path.write_bytes(result)
        return path

    run(exe, "check", ENTRY, cwd=work, env=env)
    return [query("alloc", name, ENTRY, "-O", "1", "--profile", after),
            query("effect", name, effect, ENTRY),
            query("rebuild", ENTRY),
            query("slower", name, after, "--against", before)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for path in ("baseline", "image", "out"):
        ap.add_argument(path, type=Path)
    ap.add_argument("--current", type=Path, help="reuse a candidate build of the same frozen sources")
    ap.add_argument("--function", default="Data.Map.map_lookup")
    ap.add_argument("--effect", default="Output")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--tool", type=Path)
    args = ap.parse_args()
    if args.runs < 1:
        ap.error("need positive sample count")
    out = args.out.resolve()
    out.mkdir(parents=True)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        observer = args.tool or build_tool(root)
        current = args.current or compile_candidate(args.image.resolve(), args.baseline.resolve(),
                                                     root / "candidate")
        profiles = []
        for side, stage in (("baseline", args.baseline), ("current", current)):
            data = profile(observer, stage.resolve(), root / side,
                           args.function, args.runs)
            path = out / (side + ".json")
            path.write_text(json.dumps(data) + "\n")
            profiles.append(path)
            print(side, data["totals"], flush=True)
        a, b = (json.loads(p.read_bytes()) for p in profiles)
        for key in ("workload", "runtime", "output"):
            if a[key] != b[key]:
                raise ValueError("inconsistent " + key)
        docs = queries(args.image.resolve(), root / "current", out, args.function,
                       args.effect, *profiles)
        consumer = root / "reader"
        run(COMPILER, CONSUMER, "-o", consumer)
        result = run(consumer, *docs, *profiles)
        (out / "finding.json").write_bytes(result)
        print(result.decode().strip())
        # A stale report must never substantiate a win.
        bad = root / "stale.json"
        bad.write_bytes(docs[0].read_bytes().replace(b'"phase":"ownership"', b'"phase":"other"'))
        check = subprocess.run([consumer, bad, *docs[1:], *profiles], capture_output=True)
        if check.returncode != 1 or b"inconsistent query evidence" not in check.stderr:
            raise ValueError("expected stale evidence refusal")


if __name__ == "__main__":
    main()
