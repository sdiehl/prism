"""Matched frontend builds on private library copies, after independent review."""

import argparse
import json
from time import monotonic_ns
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

import search
import routes
from project_pack import restore, unpack
from project_offline import digest

ORDER = ("original", "empty-right", "left-first")


def replacement(data, raw):
    # Pinned proposals have exactly one public signature and self calls.
    start = data.index("pub fn append(")
    end = data.index("\n\n", start)
    definition = search.program(routes.BASE, raw)
    body = definition.replace("candidate(", "append(")
    if body.splitlines()[0] != data[start:end].splitlines()[0]:
        raise ValueError("signature drift")
    return data[:start] + body + data[end:]


def prepare(g, root, cases, out, review):
    template = (search.HERE / "Trace.pr").read_text()
    common = search.premises(g, root, template)
    image = g / "recovered"
    out.mkdir()
    packed = out / "packed"
    unpack(g / "bundle/payload/graph.tar", packed)

    def run(*args, cwd):
        return routes.tool(image, cwd, *args)

    restore(run, packed, "Main.pr", out / "project")
    data = (image / "lib/std/Data/List.pr").read_text()
    for name in ORDER:
        work = out / name
        work.mkdir()
        lib = work / "lib"
        shutil.copytree(image / "lib", lib)
        if name != "original":
            pin = cases[name]
            if not re.fullmatch("[0-9a-f]{64}", pin):
                raise ValueError("expected a reviewed receipt digest")
            case = review / pin
            raw = (search.PROPOSALS / (name + ".pr")).read_bytes()
            receipt = json.loads((case / "receipt.json").read_bytes())
            if (
                search.digest(search.canonical(receipt)) != pin
                or receipt["verdict"] != "proved"
                or receipt["inputs"]["source"] != search.digest(raw)
            ):
                raise ValueError("expected the reviewed implementation")
            search.replay(image, work, template, common, case, pin)
            (lib / "std/Data/List.pr").write_text(replacement(data, raw))
        env = routes.environment(work)
        env["PRISM_LIB"] = str(lib)
        subprocess.run(
            [
                image / "bin/prism",
                "build",
                "src/Main.pr",
                "--save-temps",
                "--opt",
                "2",
                "--backend-opt",
                "0",
                "-o",
                work / "frontend",
            ],
            cwd=out / "project",
            env=env,
            timeout=900,
            check=True,
        )
        same = digest(work / "frontend") == digest(image / "bin/frontend")
        if same != (name == "original"):
            raise ValueError("unreproduced baseline or inactive candidate library")
        print(name, digest(work / "frontend"), flush=True)


def sample(exe, project, lib, entry):
    env = dict(
        routes.environment(project),
        PRISM_CHECK_LEAKS="1",
        PRISM_ALLOC_STATS="1",
        PRISM_RC_STATS="1",
    )
    output = exe.parent / "rebuild.ll"
    log = exe.parent / "stats.log"
    argv = [exe, "machine", "--opt", "2", "--lib", lib, "src/" + entry]
    with output.open("wb") as stdout, log.open("wb") as stderr:
        start = monotonic_ns()
        with subprocess.Popen(
            argv, cwd=project, env=env, stdout=stdout, stderr=stderr
        ) as proc:
            # wait4 returns this child's high water mark, never the parent or earlier jobs.
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = monotonic_ns() - start
    stats = log.read_text()
    if (
        proc.returncode
        or "prism: 0 cells leaked" not in stats.splitlines()
        or not output.stat().st_size
    ):
        raise ValueError(f"{entry} failed: {stats[:500]}")
    return dict(
        wall_us=elapsed // 1000,
        cpu_us=round((usage.ru_utime + usage.ru_stime) * 1e6),
        peak=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
        counters=stats,
        llvm=digest(output),
    )


def measure(g, root, cases, out):
    image = g / "recovered"
    template = (search.HERE / "Trace.pr").read_text()
    manifest = json.loads((g / "bundle/build.json").read_bytes())

    def run(*args, cwd):
        return routes.tool(image, cwd, *args)

    variants = []
    for name in ORDER:
        work = out / name
        exe = work / "frontend"
        rec = dict(
            name=name,
            binary=digest(exe),
            size=exe.stat().st_size,
            library=digest(work / "lib/std/Data/List.pr"),
            receipt=cases.get(name, "original"),
            samples=[],
        )
        if name != "original":
            rec["source"] = (work / "subject/Main.pr").read_text()
            rec["allocation"] = run(
                "why",
                "alloc",
                "candidate",
                "Main.pr",
                "--json",
                "-O0",
                cwd=work / "subject",
            )
        else:
            rec.update(source=template, allocation="")
        variants.append(rec)
    report = dict(build=root, variants=variants)
    for entry, repeats in [("Emit.pr", 3), ("Driver.pr", 3), ("Main.pr", 1)]:
        project = out / "project" if entry == "Main.pr" else out / entry
        if entry != "Main.pr":
            restore(run, out / "packed", entry, project)
        expected = digest(out / "original/frontend.ll") if entry == "Main.pr" else None
        for i in range(repeats):
            for rec in variants[i:] + variants[:i]:
                name = rec["name"]
                row = sample(out / name / "frontend", project, image / "lib", entry)
                if expected is None:
                    expected = row["llvm"]
                if row["llvm"] != expected:
                    raise ValueError(f"{name} changed {entry} LLVM")
                row.update(
                    entry=entry,
                    generation=manifest["generations"][entry]["root"],
                    round_id=i,
                )
                rec["samples"].append(row)
                print(entry, i, name, row["cpu_us"], row["peak"], flush=True)
                (out / "partial.json").write_text(json.dumps(report, indent=2) + "\n")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("root")
    parser.add_argument("review", type=Path)
    parser.add_argument("empty_right")
    parser.add_argument("left_first")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    cases = dict(zip(ORDER[1:], [args.empty_right, args.left_first]))
    g, out = args.graph.resolve(), args.destination.resolve()
    prepare(g, args.root, cases, out, args.review.resolve())
    measure(g, args.root, cases, out)
