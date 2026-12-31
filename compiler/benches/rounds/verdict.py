"""Price the same block query after cold and warm edits, with a shared build control."""

import hashlib
import json
from pathlib import Path
import shutil
import sys

from edits import analyze, digest, inputs, loop, setup, Store
from replay_blocks import summarize


def diagnostics(folder, warm):
    home = folder.parent / "shared" if warm else folder / "home"
    lines = (folder / "check.err").read_text().replace(str(home), "<home>").splitlines()
    data = "\n".join(line for line in lines if not line.startswith("check "))
    return hashlib.sha256(data.encode()).hexdigest()


def hits(folder):
    return {
        line.removeprefix("checked import hit ")
        for line in (folder / "build.err").read_text().splitlines()
        if line.startswith("checked import hit ")
    }


def measure(base):
    driver = base / "installed/bin/prism"
    cc = Path(shutil.which("clang"))
    world = inputs(driver, cc)
    work = base / "analysis"
    work.mkdir()
    costs = setup(driver, work)
    store = Store(driver, work, base / "store")
    rows = []
    for name in json.loads((base / "budget.json").read_text())["full_edit"]:
        for i, edit in enumerate(loop.EDITS):
            print(name, edit, flush=True)
            modes = {}
            order = ["clean", "incremental", "specialized"]
            for mode in (order if i % 2 == 0 else reversed(order)):
                temp = "cold" if mode == "clean" else "warm"
                folder = base / "measured" / name / (edit + "-" + temp)
                row = json.loads((folder / "row.json").read_text())
                if not row["ok"] or row["llvm"] != digest(folder / "input.ll"):
                    raise ValueError(folder)
                row["diagnostic"] = diagnostics(folder, temp == "warm")
                result = analyze(folder, store, world, mode == "specialized")
                modes[mode] = dict(**row, build_seconds=row["seconds"], **result)
            for key in (
                "binary",
                "source",
                "stdout",
                "llvm",
                "ir",
                "rows",
                "peak",
                "sites",
                "allocating_blocks",
            ):
                if any(r[key] != modes["clean"][key] for r in modes.values()):
                    raise ValueError((name, edit, key))
            diagnostics_equal = (
                modes["clean"]["diagnostic"] == modes["incremental"]["diagnostic"]
            )
            rows.append(
                dict(
                    workload=name,
                    edit=edit,
                    modes=modes,
                    diagnostics_equal=diagnostics_equal,
                    lost_hits=(
                        sorted(
                            hits(folder.parent / "repeat-warm")
                            - hits(folder.parent / (edit + "-warm"))
                        )
                        if edit in ("private", "revert")
                        else []
                    ),
                )
            )
    report = dict(world=world, setup=costs, rows=rows, totals=summarize(rows))
    loop.write_json(base / "verdict.json", report)
    if not all(row["diagnostics_equal"] for row in rows):
        raise ValueError("incremental diagnostics changed")


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve())
