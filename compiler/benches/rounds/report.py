"""Summarize the receipts. This does not authorize promotion."""

import json
import math
from pathlib import Path
import platform
from statistics import median
import sys

from batch import HERE, digest, tree_digest
from edits import loop


def summary(base):
    def read(name):
        return json.loads((base / (name + ".json")).read_text())

    training, held, routes = map(read, ("training", "held", "routes"))
    budget = training["budget"]
    verdict = read("verdict")
    if len(verdict["rows"]) != len(budget["full_edit"]) * len(loop.EDITS):
        raise ValueError("missing edit")
    workers = {}
    for gen in ("g0", "g1", "g2"):
        worker = base / gen / "front"
        seconds = (
            read("build2")["seconds"]
            if gen == "g2"
            else float((base / (gen + ".log")).read_text().split("real ")[1].split()[0])
        )
        workers[gen] = dict(
            source=tree_digest(worker.parent / "src"),
            binary=digest(worker),
            bytes=worker.stat().st_size,
            build_s=seconds,
            patch=digest(base / (gen + ".patch")) if gen != "g0" else None,
        )
    fixed = {g: read(g + "-fixed") for g in ("g1", "g2")}
    times = {}
    for gen in workers:
        samples = {}
        for depth in budget["held"]:
            subset = [r for r in held if r["depth"] == depth and r["gen"] == gen]
            walls = [row["ns"] / 1e9 for row in subset]
            if len(walls) != budget["rounds"]:
                raise ValueError("incomplete held replay")
            samples[depth] = dict(
                seconds=median(walls),
                range_s=[min(walls), max(walls)],
                cells=median(r["cells"] for r in subset),
            )
        times[gen] = samples
    total = {g: sum(r["seconds"] for r in t.values()) for g, t in times.items()}
    # Charge all repetitions and refusals, plus the common qualification gates.
    excluded = base / "excluded.jsonl"
    charges = dict(
        excluded=(
            sum(
                json.loads(x)["ns"]
                for x in excluded.read_text().splitlines()
                if json.loads(x)["name"] in ("search", "aborted-route-suite")
            )
            / 1e9
            if excluded.exists()
            else 0
        ),
        search=sum(r["ns"] for r in training["search"]) / 1e9,
        lean=training["proof"]["ns"] / 1e9,
        builds=sum(w["build_s"] for w in workers.values()),
        handover=read("handover")["seconds"],
        held=read("held-cost"),
        routes=routes["ns"] / 1e9,
        fixed=sum(r["seconds"] for rows in fixed.values() for r in rows),
    )
    prices = {}
    for a, b in [("g0", "g1"), ("g1", "g2")]:
        saving = total[a] - total[b]
        pct = 100 * saving / total[a]
        prices[b] = dict(
            saving_s=saving,
            percent=pct,
            threshold=pct >= budget["min_percent"],
            suites=math.ceil(sum(charges.values()) / saving) if saving > 0 else None,
        )
    failures = [row for row in routes["rows"] + routes["control"] if "refusal" in row]
    return dict(
        status="blocked" if failures else "review only",
        route_refusals=len(failures),
        host=platform.platform(),
        seed=tree_digest(base / "seed"),
        installation=tree_digest(base / "installed"),
        workers=workers,
        fixed=fixed,
        handover=read("handover"),
        summary=times,
        charges_s=charges,
        comparisons=prices,
        analysis=verdict["totals"],
        diagnostics_equal=all(r["diagnostics_equal"] for r in verdict["rows"]),
        harness={
            f.name: digest(f)
            for f in HERE.iterdir()
            if f.is_file() and f.suffix != ".md"
        },
    )


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    loop.write_json(root / "report.json", summary(root))
