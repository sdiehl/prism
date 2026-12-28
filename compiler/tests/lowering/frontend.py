"""Compare two native frontends on the same unmodified Core fixtures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build import ROOT, RUST


def observe(exe, path):
    with TemporaryDirectory() as empty:
        result = subprocess.run(
            [exe, "core", "--lib", RUST / "lib", path],
            env={"PATH": empty, "PRISM_CHECK_LEAKS": "1"},
            cwd=empty, capture_output=True, timeout=120,
        )
        if result.returncode or not result.stdout or result.stderr != b"prism: 0 cells leaked\n":
            raise RuntimeError(f"{exe.name} exited {result.returncode} {result.stderr[-300:]!r}")
        return result.stdout


def compare(reference, candidate, path):
    try:
        if observe(reference, path) != observe(candidate, path):
            return f"FAIL {path.name} different Core"
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        return f"FAIL {path.name} {error}"
    return f"PASS {path.name}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--reference", type=Path, default=ROOT / "target/prism-in-prism")
    parser.add_argument("-j", type=int, default=2)
    args = parser.parse_args()
    paths = sorted((ROOT / "fixtures/core").glob("*.pr"))
    passed = 0
    with ThreadPoolExecutor(args.j) as pool:
        ref, candidate = args.reference.resolve(), args.candidate.resolve()
        for line in pool.map(lambda path: compare(ref, candidate, path), paths):
            print(line, flush=True)
            passed += line.startswith("PASS")
    print(f"{passed}/{len(paths)} matched")
    if not paths or passed != len(paths):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
