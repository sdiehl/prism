"""Compare two frontend executables on the same installed library and runtime."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from rebuild import counters

CASES = ROOT / "tests/lowering/cases"
MODES = ("machine", "machine-general")


def exercise(previous, current, image, source, cc):
    rows = {}
    outputs = []
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / source.name).write_bytes(source.read_bytes())
        env = dict(PATH=os.environ["PATH"], LC_ALL="C", HOME=tmp, TMPDIR=tmp, TZ="UTC",
                   PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1", PRISM_CHECK_LEAKS="1")
        ir = root / "out.ll"
        stats = root / "stats"
        for mode in MODES:
            hashes = []
            row = {}
            for label, frontend in (("before", previous), ("after", current)):
                with ir.open("wb") as stdout, stats.open("wb") as stderr:
                    p = subprocess.run([frontend, mode, "--opt", "2", "--lib", image / "lib",
                                        source.name], cwd=root, env=env, stdout=stdout,
                                       stderr=stderr, timeout=120)
                if p.returncode or not ir.stat().st_size:
                    raise ValueError((source, mode, label, p.returncode, stats.read_text()[:500]))
                row[label] = counters(stats)
                hashes.append(hashlib.sha256(ir.read_bytes()).hexdigest())
            if hashes[0] != hashes[1]:
                raise ValueError((source, mode, "LLVM changed", hashes))
            rows[mode] = dict(row, llvm=hashes[0])
            runtime = image / "runtime"
            out = root / "case"
            subprocess.run([cc, "-O0", "-Wno-override-module", ir, runtime / "libprism_rt.a",
                            runtime / "libprism_libm.a", "-lm", "-pthread", "-o", out],
                           cwd=root, check=True, timeout=60)
            run = subprocess.run([out], cwd=root, check=True, capture_output=True, timeout=10)
            outputs.append((run.stdout, run.stderr))
    if outputs[0] != outputs[1]:
        raise ValueError((source, "tier disagreement", outputs))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("previous", "current", "image"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--cc", default=os.environ.get("PRISM_CC", "clang"))
    parser.add_argument("--extra", action="append", type=Path, default=[])
    args = parser.parse_args()
    paths = [CASES / "MapOrder.pr", CASES / "BoxedChoice.pr", *args.extra]
    result = {str(path): exercise(args.previous.resolve(), args.current.resolve(),
                                  args.image.resolve(), path, args.cc) for path in paths}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
