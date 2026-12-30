"""Compare bounded test grouping proposals on the public edit workloads only."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import platform
import shutil
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from edit_loop import CASES, EDITS, prepare
from candidate import Check, execute, lock, sha256, write, default_state

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[1] / "packages/compiler-analysis"
sys.path.insert(0, str(CLIENT))
from rehearse import BASE, EDITS as REPLACEMENTS

# Positions identify test modules. A proposal is a partition, never code,
# paths, flags, commands or an oracle chosen by the submitting arm.
MODULES = ("Direct", "Indirect", "Pair")
MAX_EVALS = 12
SECONDS = 1800
MEMORY = 8 * 1024**3
SANDBOX = """(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath (param "WORK")) (literal "/dev/null"))
"""


def legal(labels):
    return (isinstance(labels, list) and len(labels) == len(MODULES)
            and all(type(n) is int and 0 <= n <= 1 + max(labels[:i], default=-1)
                    for i, n in enumerate(labels)))


def enumeration():
    return [list(p) for p in product(range(len(MODULES)), repeat=len(MODULES)) if legal(list(p))]


def groups(labels):
    return [[f"src/{k}.pr" for k, n in zip(MODULES, labels) if n == group]
            for group in range(max(labels) + 1)]


def edits(src):
    case = CASES["leaf"]
    original = prepare(case, None, src)
    (src / "Main.pr").unlink()
    (src / "Middle.pr").write_text("import Leaf (answer)\npub fn next() = answer() + 1\n")
    (src / "Direct.pr").write_text("import Leaf (answer)\ntest fn direct() = println(answer())\n")
    (src / "Indirect.pr").write_text("import Middle (next)\ntest fn indirect() = println(next())\n")
    pair = BASE.split("fn main()")[0] + "test fn pair() = println(wrap(1))\n"
    (src / "Pair.pr").write_text(pair)
    for edit in EDITS:
        changed = edit == "private"
        if edit in ("private", "revert"):
            (src / case.edited).write_text(original.replace(case.before, case.after) if changed else original)
        yield edit, [43, 44, 10] if changed else [42, 43, 10]
    for name, replacement in REPLACEMENTS:
        pair = pair.replace(next(line for line in pair.splitlines() if line.startswith(f"fn {name}(")),
                            replacement)
    (src / "Pair.pr").write_text(pair)
    yield "coordinated", [42, 43, 10]


def check_output(log, files, expected, hit):
    lines = log.splitlines()
    verdict = ["hit" if hit else "miss"]
    if [line.split()[2] for line in lines if line.startswith("test executable ")] != verdict:
        return False
    wanted = []
    for file in files:
        name = Path(file).stem
        wanted.extend([f"ok {file} {name.lower()}", str(expected[MODULES.index(name)])])
    return [line for line in lines if not line.startswith("test executable ")] == [
        *wanted, f"{len(files)} tests passed"]


def trial(driver, cc, dest, proposal, deadline):
    dest.mkdir()
    row = dict(proposal=proposal, verdict="refused", checks=[])
    write(dest / "proposal.json", proposal)
    if not legal(proposal):
        return dict(row, reason="invalid partition")
    with TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        env = dict(PATH=os.environ["PATH"], HOME=str(work), TMPDIR=str(work), PRISM_CC=cc)
        for edit, expected in edits(work / "src"):
            for i, files in enumerate(groups(proposal)):
                remaining = deadline - monotonic()
                if remaining <= 0:
                    return dict(row, reason="time")
                (work / "files").write_text("".join(f"{f}\n" for f in files))
                args = ("/usr/bin/sandbox-exec", "-D", f"WORK={work}", "-p", SANDBOX,
                        str(driver), "test", "--show-output", "--batch-size", str(len(files)),
                        "--files-from", "files", "--reuse-tests", "cache")
                log = dest / f"{edit}-{i}.log"
                check = execute(Check(edit, args), work, env, log, remaining, memory_limit=MEMORY)
                hit = (edit == "repeat" or edit in ("private", "revert") and files == ["src/Pair.pr"]
                       or edit == "coordinated" and "src/Pair.pr" not in files)
                check.update(files=files, expected=expected, expected_hit=hit)
                row["checks"].append(check)
                if check["status"] != "pass" or not check_output(log.read_text(), files, expected, hit):
                    return dict(row, reason=check.get("limit", "observation"))
    return dict(row, verdict="pass", seconds=sum(c["seconds"] for c in row["checks"]),
                cpu_seconds=sum(c["cpu_seconds"] for c in row["checks"]),
                peak_bytes=max(c["group_peak"] for c in row["checks"]))


def search(driver, output, proposals):
    if not isinstance(proposals, list) or not 1 <= len(proposals) <= min(MAX_EVALS, len(enumeration())):
        raise ValueError("supply one to five proposals")
    if not Path("/usr/bin/sandbox-exec").is_file():
        raise RuntimeError("this pilot requires the macOS sandbox")
    cc = shutil.which(os.environ.get("PRISM_CC") or "clang")
    if not cc:
        raise ValueError("missing C compiler")
    output.mkdir()
    pins = [driver, Path(cc), Path(__file__), CLIENT / "rehearse.py",
            HERE / "edit_loop.py", HERE.parent / "scripts/candidate.py"]
    def inputs():
        return {str(p): sha256(p.read_bytes()) for p in pins}
    arms = {"enumeration": enumeration()[:len(proposals)], "proposed": proposals}
    receipt = dict(schema="prism.group-search/1", pins=inputs(), host=platform.platform(),
                   proposals=arms, seconds_per_arm=SECONDS, bytes=MEMORY, results=[], promoted=False)
    path = output / "report.json"
    write(path, receipt)
    spent = dict.fromkeys(arms, 0.)
    stopped = set()
    for i in range(len(proposals)):
        for arm in list(arms)[::(-1 if i % 2 else 1)]:
            if arm in stopped:
                continue
            if inputs() != receipt["pins"]:
                raise RuntimeError("changed input pins")
            begin = monotonic()
            row = trial(driver, cc, output / f"{arm}-{i}", arms[arm][i], begin + SECONDS - spent[arm])
            spent[arm] += monotonic() - begin
            if inputs() != receipt["pins"]:
                raise RuntimeError("changed input pins")
            if spent[arm] >= SECONDS:
                row.update(verdict="refused", reason="time")
            if row.get("reason") in ("time", "memory"):
                stopped.add(arm)
            receipt["results"].append(dict(row, arm=arm, charged_seconds=spent[arm]))
            write(path, receipt)
            print(arm, row["proposal"], row["verdict"], row.get("seconds", row.get("reason")), flush=True)
    valid = [r for r in receipt["results"] if r["verdict"] == "pass"]
    receipt["ranking"] = [dict(arm=r["arm"], proposal=r["proposal"], seconds=r["seconds"])
                          for r in sorted(valid, key=lambda x: x["seconds"])]
    write(path, receipt)
    return len(valid) == 2 * len(proposals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("proposals", type=Path)
    args = parser.parse_args()
    held = lock(Path(default_state()), "test grouping", False)
    if held is None:
        sys.exit(3)
    with held:
        sys.exit(int(not search(args.driver.resolve(strict=True), args.output.resolve(),
                                json.loads(args.proposals.read_text()))))
