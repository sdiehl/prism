"""Qualify the private proposal without installing or promoting it."""

from pathlib import Path
import json
import shutil
import sys
from time import monotonic_ns

from batch import HERE, create, digest, quiet, run, tree_digest
from project import build, candidate, SUBJECT, TAIL
from edits import loop

sys.path.insert(0, str(HERE.parent / "helper"))
import routes

GENS = ["g0", "g1", "g2"]


def split(base, name, frontend):
    image = base / name
    shutil.copytree(base / "installed", image)
    shutil.copy2(frontend, image / "bin/frontend")
    return image


def fixed(base, gen, image):
    # The driver stays fixed. Only the worker that compiles itself changes.
    stages = []
    for level in (2, 3):
        name = f"{gen}-stage{level}"
        loop.snapshot(base / gen, base / name)
        stages.append(build(base, name, image))
        if level == 2:
            image = split(base, gen + "-builder", base / name / "front")
    if any(stages[0][k] != stages[1][k] for k in ("llvm", "binary")):
        raise ValueError((gen, stages))
    return stages


def held(base, budget):
    rows = []
    for depth in budget["held"]:
        path = create(base, "first", depth)
        for i in range(budget["rounds"]):
            for gen in GENS[i:] + GENS[:i]:
                print("core", depth, i, gen, flush=True)
                rows.append(
                    dict(
                        gen=gen,
                        depth=depth,
                        source=digest(path),
                        **quiet(base, run, gen, path, "core"),
                    )
                )
        here = [r for r in rows if r["depth"] == depth]
        for gen in GENS:
            if len({r["digest"] for r in here if r["gen"] == gen}) != 1:
                raise ValueError("nondeterministic core")
        if len({r["digest"] for r in here if r["gen"] != "g0"}) != 1:
            raise ValueError("short circuit changed typed core")
        if len({r["diagnostic"] for r in here}) != 1:
            raise ValueError("diagnostics changed")
        for gen in GENS:
            result = quiet(base, run, gen, path, "observe")
            if result["output"] != "output: [42, 1]\nresult: ()":
                raise ValueError(result)
    return rows


def routes_gate(base, depth):
    results = []
    for gen in GENS:
        image = base / {"g0": "original", "g1": "installed", "g2": "second"}[gen]
        work = create(base, "first", depth).parent
        for route in routes.ROUTES:
            print(gen, route, flush=True)
            try:
                obs = routes.observe(routes.compile_route(image, work, route), (0, 0))
            except ValueError as exc:
                results.append(dict(gen=gen, route=route, refusal=str(exc).strip()))
                continue
            if obs != dict(status=0, stdout="42\n1\n", stderr="", leaks=0):
                raise ValueError((gen, route, obs))
            results.append(dict(gen=gen, route=route, **obs))
    return results


def main(base):
    training = json.loads((base / "training.json").read_text())
    budget = training["budget"]
    if budget != json.loads((base / "budget.json").read_text()):
        raise ValueError("budget changed after search")
    for before, after, subject in (("g0", "g1", TAIL), ("g1", "g2", SUBJECT)):

        def files(gen):
            return {
                p.relative_to(base / gen): digest(p)
                for p in (base / gen / "src").rglob("*")
                if p.is_file()
            }

        old, new = files(before), files(after)
        if {p for p in old.keys() | new.keys() if old.get(p) != new.get(p)} != {
            subject
        }:
            raise ValueError("unrelated change in compiler sources")
    # Reproduce the source from the declared edit, including its formatter.
    expected = base / "Expected.pr"
    expected.write_text(candidate((base / "g1" / SUBJECT).read_text()))
    routes.tool(base / "installed", base, "fmt", expected)
    if expected.read_bytes() != (base / "g2" / SUBJECT).read_bytes():
        raise ValueError("proposal changed")
    print("build g2", flush=True)
    result = build(base, "g2", base / "seed")
    loop.write_json(base / "build2.json", result)
    split(base, "original", base / "g0/front")
    split(base, "second", base / "g2/front")
    start = monotonic_ns()
    loop.write_json(base / "held.json", held(base, budget))
    loop.write_json(base / "held-cost.json", (monotonic_ns() - start) / 1e9)
    bootstrap_workers(base)
    route_report(base, budget)


def route_report(base, budget):
    start = monotonic_ns()
    depth = budget["held"][0]
    evidence = routes_gate(base, depth)
    blocked = [r for r in evidence if "refusal" in r]
    smaller = max(budget["training"])
    control = routes_gate(base, smaller) if blocked else []
    loop.write_json(
        base / "routes.json",
        dict(
            depth=depth,
            rows=evidence,
            control_depth=smaller,
            control=control,
            ns=monotonic_ns() - start,
        ),
    )
    if blocked:
        raise ValueError(("route refusals", blocked))


def bootstrap_workers(base):
    for gen, image in [("g1", "installed"), ("g2", "successor")]:
        if gen == "g2":
            # Independent of matched seed timings, let the first successor
            # build the next frontend before it starts rebuilding itself.
            loop.snapshot(base / "g2", base / "g2-stage1")
            bootstrap = build(base, "g2-stage1", base / "g1-builder")
            loop.write_json(base / "handover.json", bootstrap)
            split(base, image, base / "g2-stage1/front")
        print("fixed point", gen, flush=True)
        loop.write_json(base / (gen + "-fixed.json"), fixed(base, gen, base / image))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
