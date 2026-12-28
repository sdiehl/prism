"""Replay historical triggers and their single-change controls on both toolchains."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

from behavior import ROOT, ROUTES, check, execute, inventory, records


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def legacy(driver, source, case):
    rejecting = "code" in case
    result = subprocess.run([driver, "check" if rejecting else "run", source.name],
                            cwd=source.parent, capture_output=True, timeout=60)
    if rejecting:
        code = re.search(rb"\[(E\d+)\]", result.stderr)
        require(result.returncode == 1 and code and code[1].decode() == case["code"],
                f"reference rejection changed: {result.stderr[:160]}")
    else:
        require((result.returncode, result.stdout, result.stderr) ==
                (0, case["stdout"].encode() + b"=> ()\n", b""), f"reference mismatch: {result}")


def replay(row, cases, ref, host, golden, root):
    (path, case), = [(p, c) for p, c in cases.items() if p.stem == row["case"]]
    text = path.read_text()
    require(text.count(row["replace"]) == 1, "stale mutation")
    original, mutant = root / "Original.pr", root / "Mutant.pr"
    original.write_text(text)
    mutant.write_text(text.replace(row["replace"], row["with"]))
    legacy(ref, original, case)
    if "code" in case:
        require(check(host, original, case) == "pass", "wrong successor diagnostic")
        require(check(host, mutant, {}) == "pass", "successor refused repair")
        subprocess.run([ref, "check", mutant.name], cwd=root, check=True, capture_output=True, timeout=60)
        return ["check"]
    wrong = dict(case, stdout=row["wrong"])
    require(case["stdout"] != wrong["stdout"], "unchanged observation")
    legacy(ref, mutant, wrong)
    flags = ["--opt", "2", "--backend-opt", "0"]
    for route in ROUTES:
        for source, want in ((original, case), (mutant, wrong)):
            reason = execute(golden, host, route, source, want, flags)
            require(reason == "pass", f"{route} {source.name}: {reason}")
        reason = execute(golden, host, route, mutant, case, flags)
        require(reason.startswith("exit 1: stdout"), f"{route} missed mutant: {reason}")
    return ROUTES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("driver", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    host, ref = (p.resolve(strict=True) for p in (opts.driver, opts.reference))
    require(not host.samefile(ref), "need two independent compilers")
    cases = inventory()
    rows = records("toolchain/faults")
    require(len({r["case"] for r in rows}) == len(rows), "duplicate fault")
    report = {}
    with TemporaryDirectory() as temp:
        root = Path(temp)
        golden = root / "golden"
        source = ROOT / "packages/compiler-differential/src/Golden.pr"
        subprocess.run([host, "build", source, "--backend-opt", "0", "-o", golden],
                       check=True, timeout=180)
        for row in rows:
            start = time.monotonic()
            result = {}
            try:
                result["detected"] = replay(row, cases, ref, host, golden, root)
            except (ValueError, subprocess.SubprocessError) as error:
                result["failed"] = str(error)
            result["seconds"] = round(time.monotonic() - start, 2)
            report[row["case"]] = result
            print(row["case"], result, flush=True)
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    opts.output.write_text(json.dumps(report, indent=2) + "\n")
    if any("failed" in result for result in report.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
