"""Replay current edits with exclusive frontend intervals and paired LLVM analyses."""

import json
from dataclasses import replace
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[3]
BENCH = ROOT / "compiler/benches"
sys.path[:0] = [str(BENCH), str(ROOT / "packages/compiler-specialize/tests")]
import edit_loop as loop
from frontend_passes import instrument_phases
from rebuild import digest
from block_artifacts import inputs, setup, Store
from replay_blocks import analyze

POINTS = {
    "parse": "Frontend.Parser.parse_source_items",
    "cache": "Driver.CheckedBuild.candidates",
    "library": "Infer.Project.infer_program",
    "resolve": "Infer.Project.solve_project",
    "infer": "Infer.Groups.check_group",
    "audit": "Infer.Project.finish_project",
    "elaborate": "Elaborate.elaborate_module",
    "optimize": "Driver.Native.machine_module",
    "lower": "Lower.lower_module",
    "ownership": "Ownership.Pipeline.own_selected",
    "emit": "Backend.Emit.generate",
    "render": "LLVM.Print.render",
}
NAMES = ["startup", *POINTS]


def probe(base, work, cc):
    work.mkdir()
    image = work / "image"
    shutil.copytree(base / "installed", image)
    instrument_phases(
        base / "g1/front.ll",
        work / "probe.ll",
        NAMES,
        [],
        [(k, v, NAMES) for k, v in POINTS.items()],
    )
    subprocess.run(
        [
            cc,
            "-O2",
            "-c",
            BENCH / "frontend_probe.c",
            "-I",
            base / "runtime",
            "-DPROFILE_CLOCK",
            f"-DPASS_COUNT={len(NAMES)}",
            "-o",
            work / "counters.o",
        ],
        check=True,
    )
    subprocess.run(
        [
            cc,
            "-O0",
            work / "probe.ll",
            work / "counters.o",
            image / "runtime/libprism_rt.a",
            image / "runtime/libprism_libm.a",
            "-lm",
            "-pthread",
            "-o",
            image / "bin/observed",
        ],
        check=True,
    )
    # The driver forwards only import diagnostics. Capture every interval
    # without configuring an override worker, which disables cache reuse.
    worker = image / "bin/frontend"
    worker.write_text(f"""#!/bin/sh
# worker {digest(image / "bin/observed")}
log="$CC_REPORT.$$.phases"
"$(dirname "$0")/observed" "$@" 2>"$log"
rc=$?
grep -vE '^(seconds|pass) [0-9]+ ' "$log" >&2
exit $rc
""")
    worker.chmod(0o755)
    driver = work / "run"
    driver.write_text(f"""#!/bin/sh
if [ "$1" = build ]; then shift; set -- build --save-temps "$@"; fi
exec "{image}/bin/prism" "$@"
""")
    driver.chmod(0o755)
    return driver


def sequence(base, work, driver, cc, name):
    case = loop.CASES[name]
    if name == "frontend":
        case = replace(case, edited="src/Driver/FrontendService.pr")
    if name == "driver":
        version = (base / "compiler/src/Stage0.pr").read_text().split('"')[1]
        case = replace(
            case, expected=tuple(s.replace("0.40.0", version) for s in case.expected)
        )
    out = work / name
    out.mkdir()
    for i, edit in enumerate(loop.EDITS):
        for mode in (["cold", "warm"] if i % 2 == 0 else ["warm", "cold"]):
            folder = out / (edit + "-" + mode)
            folder.mkdir()
            warm = mode == "warm"
            home = out / "shared" if warm else folder / "home"
            if not home.exists():
                home.mkdir()
                original = loop.prepare(case, base / "compiler", home / "project")
            source = home / "project" / case.edited
            if not warm or edit != "repeat":
                source.write_text(
                    original.replace(case.before, case.after)
                    if edit == "private"
                    else original
                )
            print(name, edit, mode, flush=True)
            start = monotonic()
            row = loop.trial(
                case, edit, driver, home, folder, warm, cc, reuse_core=warm
            )
            row.update(seconds=monotonic() - start, source=digest(source))
            if not row["ok"]:
                raise RuntimeError(
                    (
                        folder,
                        row["error"],
                        (folder / (row["error"] + ".err")).read_text()[-500:],
                    )
                )
            (folder / "program.ll").rename(folder / "input.ll")
            row["llvm"] = digest(folder / "input.ll")
            log = "".join(p.read_text() for p in folder.glob("*.phases"))
            times = re.findall(r"^seconds (\d+) ([0-9.]+)$", log, re.M)
            if not times:
                raise ValueError("no worker profile")
            row["phases"] = {
                label: sum(float(s) for k, s in times if int(k) == j)
                for j, label in enumerate(NAMES)
            }
            loop.write_json(folder / "row.json", row)
            print(round(row["seconds"], 3), row["receipt"], flush=True)
        pair = [
            json.loads((out / (edit + "-" + mode) / "row.json").read_text())
            for mode in ("cold", "warm")
        ]
        for key in ("source", "stdout", "llvm"):
            if pair[0][key] != pair[1][key]:
                raise ValueError((name, edit, key))


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve()
    work = base / "measured"
    cc = Path(shutil.which("clang"))
    driver = probe(base, work, cc) if not work.exists() else work / "run"
    for name in sys.argv[2:]:
        sequence(base, work, driver, cc, name)
