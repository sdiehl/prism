"""Replay lowered captures in a self-hosted, phase-instrumented backend."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from build import DRIVER, FRONT, RUST, stage
from runtime import CC, RUNTIME

PHASES = ("input", "decode", "lift", "unique", "eligibility", "borrow", "rounds",
          "compare", "insert", "reuse", "balance", "emit", "render", "write")
COUNTERS = ("cells", "allocated_bytes", "live_cells", "rc_inc", "rc_dec",
            "reuse_attempts", "reuse_hits")


def profile_log(text):
    """The first marker follows read_file. RSS is a high-water mark, not a delta."""
    rows = {}
    previous = None
    evidence = None
    for line in text.splitlines():
        if line.startswith("candidates "):
            _, entries, _, loans = line.split()
            evidence = {"eligible_entries": int(entries), "borrowed_parameters": int(loans)}
        if not line.startswith("phase "):
            continue
        _, key, wall, cpu, rss, *counts = line.split()
        if key in rows:
            raise ValueError(f"duplicate phase {key}")
        now = dict(zip(COUNTERS, map(int, counts), strict=True))
        now.update(seconds=float(wall), cpu_s=float(cpu))
        row = {k: v - previous[k] for k, v in now.items()} if previous else {}
        row["live_cells"] = now["live_cells"]
        row["peak_rss_bytes"] = int(rss) * (1 if sys.platform == "darwin" else 1024)
        rows[key] = row
        previous = now
    if tuple(rows) != PHASES or evidence is None or "prism: 0 cells leaked" not in text.splitlines():
        raise RuntimeError(f"incomplete or leaking replay: {text[-1200:]}")
    return {**evidence, "phases": rows}


def build_probe(args, work):
    src = work / "src"
    stage(src)
    main = src / "BackendProfile.pr"
    shutil.copyfile(HERE / main.name, main)
    ir = work / "profile.ll"
    with ir.open("wb") as output:
        subprocess.run([args.driver, "llvm", "--lib", RUST / "lib", main], check=True,
                       env={**os.environ, "PRISM_FRONTEND": str(args.frontend.resolve())},
                       stdout=output, timeout=600)
    exe = work / "profile"
    runtime = RUST / "runtime"
    probe = work / "probe.o"
    subprocess.run([CC, "-O2", "-ffp-contract=off", "-I", runtime, "-c",
                    HERE / "ownership_probe.c", "-o", probe], check=True)
    subprocess.run([CC, "-Wno-override-module", "-O0", ir, probe,
                    RUNTIME / "libprism_rt.a", RUNTIME / "libprism_libm.a",
                    "-lm", "-pthread", "-o", exe], check=True)
    return exe


def replay(args, work, exe, path):
    out = work / "profiled.ll"
    result = subprocess.run([exe, args.mode, path, out], text=True, capture_output=True,
                            timeout=1800, env={**os.environ, "PRISM_CHECK_LEAKS": "1",
                                              "PRISM_RC_STATS": "1"})
    if result.returncode:
        raise RuntimeError(result.stderr[-1200:])
    data = profile_log(result.stderr)
    with (work / "reference.ll").open("wb") as output:
        subprocess.run([args.driver, "--ownership", args.mode, "emit", path],
                       check=True, timeout=1800, stdout=output)
    if out.read_bytes() != (work / "reference.ll").read_bytes():
        raise RuntimeError(f"{path}: instrumented LLVM differs from normal output")
    return {"capture": str(path), "mode": args.mode,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "input_bytes": path.stat().st_size, "llvm_bytes": out.stat().st_size, **data}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path, nargs="+")
    parser.add_argument("--mode", choices=("conservative", "borrow", "reuse"), default="reuse")
    parser.add_argument("--frontend", type=Path, default=FRONT)
    parser.add_argument("--driver", type=Path, default=DRIVER)
    args = parser.parse_args()
    for path in args.captures:
        if not path.is_file():
            parser.error(f"missing capture: {path}")
    with TemporaryDirectory() as folder:
        work = Path(folder)
        exe = build_probe(args, work)
        for path in args.captures:
            print(json.dumps(replay(args, work, exe, path)), flush=True)


if __name__ == "__main__":
    main()
