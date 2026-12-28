"""Replay the original capture and compare a verified direct lift, byte for byte."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def run(*args):
    result = subprocess.run(args, capture_output=True, timeout=120)
    if result.returncode:
        raise ValueError(f"{args[0]} exited {result.returncode}: {result.stderr[-500:]!r}")
    return result.stdout


def compare(args, path, level, suffix, tmp):
    flags = ("--opt", str(level), "--lib", args.lib, path)
    old = run(args.before, "native" + suffix, *flags)
    new = run(args.after, "machine-save" + suffix, *flags)
    core, lowered, remainder = old.split(b"\n", 2)
    if remainder or not core or not lowered:
        raise ValueError("invalid reference capture")
    capture = tmp / "old.lowered"
    capture.write_bytes(lowered)
    llvm = run(args.driver, "emit", capture)
    if b"define " not in llvm:
        raise ValueError("empty LLVM")
    actual = new.split(b"\n", 2)
    if len(actual) != 3:
        raise ValueError("missing candidate phase")
    digests = {}
    for key, left, right in zip(("core", "lowered", "llvm"), (core, lowered, llvm), actual):
        if left != right:
            pos = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b),
                       min(len(left), len(right)))
            raise ValueError(f"{key} differs at byte {pos}: {left[pos:pos+60]!r} vs {right[pos:pos+60]!r}")
        digests[key] = sha256(left).hexdigest()
    return digests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("before", "after", "driver", "lib", "report"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--levels", default="0,1,2")
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    errors = 0
    total = 0
    with TemporaryDirectory() as folder, args.report.open("w") as log:
        for path in args.paths:
            for level in map(int, args.levels.split(",")):
                for suffix in ("", "-general"):
                    row = dict(path=str(path), level=level, general=bool(suffix))
                    total += 1
                    try:
                        row.update(compare(args, path, level, suffix, Path(folder)))
                    except (OSError, subprocess.TimeoutExpired, ValueError) as e:
                        row["error"] = str(e)
                        errors += 1
                        print(row, flush=True)
                    print(json.dumps(row, sort_keys=True), file=log, flush=True)
    print(f"{total-errors}/{total} captures and lifted LLVM modules matched")
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
