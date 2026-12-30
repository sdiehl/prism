"""Replay fixed edits against a release, a clean candidate and a warm candidate.

Run from a frozen copy outside the checkout. See edit_loop.md for the protocol.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import signal
import sys
from time import monotonic

from compiler_scoreboard import TIME, read_time, snapshot
from edit_profile import NAMES
from rebuild import digest, tree_digest


@dataclass(frozen=True)
class Case:
    entry: str
    edited: str
    before: str
    after: str
    args: tuple
    expected: tuple


# Expected results are authored here, never obtained from a compiler run.
CASES = {
    "leaf": Case("Main.pr", "Leaf.pr", "= 42", "= 43", (), ("42\n", "43\n")),
    "driver": Case("src/Compiler.pr", "src/Compiler.pr",
                   'println("prism {compiler_version}")', 'println("edited {compiler_version}")',
                   ("--version",), ("prism 0.40.0\n", "edited 0.40.0\n")),
    # SHA-256 of 21 names and 188 signatures in Runtime/Primitives.pr order.
    # Encode the name rows with the specified prefix and the signatures as
    # value<TAB>name<TAB>scheme, each ending in a newline.
    "frontend": Case("src/Main.pr", "src/Main.pr", r'"name\t{name}\n"', r'"entry\t{name}\n"',
                     ("--primitives",),
                     ("96298e07005dc7f13d2d24ac54690844b85b4983b441a2e91f06875fc4105177",
                      "9522f649aa05b241001cd9abc98c6552bfd674eadc76814ab89d563ce054c227")),
}
EDITS = ("initial", "repeat", "private", "revert")
ROLES = ("baseline", "clean", "warm")


def build_flags(backend):
    return ["--backend", backend, "-O1", "--backend-opt", "0"]


def prepare(case, source, project):
    if case == CASES["leaf"]:
        project.mkdir()
        (project / "Main.pr").write_text("import Leaf (answer)\nfn main() = println(answer())\n")
        (project / "Leaf.pr").write_text("fn private_value() = 42\npub fn answer() = private_value()\n")
    else:
        snapshot(source, project)
    original = (project / case.edited).read_text()
    if original.count(case.before) != 1:
        raise ValueError(f"expected one edit site in {case.edited}")
    return original


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def measure(folder, stage, argv, cwd, env):
    prefix = folder / stage
    timing = prefix.with_suffix(".time")
    command = list(map(str, argv))
    write_json(prefix.with_suffix(".argv"), command)
    with prefix.with_suffix(".out").open("wb") as out, prefix.with_suffix(".err").open("wb") as err:
        start = monotonic()
        with subprocess.Popen([*TIME, "-o", timing, *command], cwd=cwd, env=env,
                              stdout=out, stderr=err, start_new_session=True) as result:
            try:
                result.wait(timeout=1800)
            except (subprocess.TimeoutExpired, KeyboardInterrupt):
                # time is the parent of the tool. Stop the entire timed group.
                os.killpg(result.pid, signal.SIGKILL)
                raise
        wall = monotonic() - start
    return dict(read_time(timing), wall=wall, status=result.returncode)


def check_answer(case, changed, output):
    expected = case.expected[changed]
    if case.args == ("--primitives",):
        return hashlib.sha256(output).hexdigest() == expected
    return output == expected.encode()


def group_costs(text):
    """Rank whole dependency groups, keeping project imports separate from other checks."""
    events = {name: "coverage" if kind == "coverage" else action
              for action, name, kind in re.findall(
                  r"^checked import (hit|miss|bypass) (\S+)(?: \((\w+)\))?", text, re.M)}
    rows = []
    # Configuration can check the same library function before the build.
    # Each import decision belongs only to the final check of that group.
    for line in reversed(text.splitlines()):
        if line.startswith("group "):
            _, count, size, seconds, name = line.split(maxsplit=4)
            rows.append(dict(first=name, instructions=int(count), allocated_bytes=int(size),
                             seconds=float(seconds), decision=events.pop(name, "other")))
    if not rows:
        return {}
    metric = "instructions" if all(row["instructions"] for row in rows) else "allocated_bytes"
    rows.sort(key=lambda row: row[metric], reverse=True)
    result = {"ranked_by": metric}
    for action in ("bypass", "miss", "hit", "coverage", "other"):
        selected = [row for row in rows if row["decision"] == action]
        result[action] = dict(count=len(selected), total=sum(row[metric] for row in selected),
                              largest=selected[:10])
    return result


def phases(path):
    text = path.read_text()
    times = re.findall(r"^seconds (\d+) ([0-9.]+)$", text, re.M)
    if [int(index) for index, _ in times] != list(range(len(NAMES))):
        raise ValueError(f"missing or repeated phase timings in {path}")
    disk = re.search(r"^disk (\d+) (\d+)$", text, re.M)
    seconds = {NAMES[int(i)]: float(t) for i, t in times}
    if path.name == "build.err":
        for phase in ("parse", "check", "elaborate", "optimize", "emit", "render", "link"):
            if not seconds[phase]:
                raise ValueError(f"missing {phase} in {path}")
    counters = re.findall(r"^pass (\d+) (\d+) (\d+) (\d+) \d+ \d+$", text, re.M)
    if [int(index) for index, *_ in counters] != list(range(len(NAMES))):
        raise ValueError(f"missing or repeated allocation counters in {path}")
    counts = re.findall(r"^instructions (\d+) (\d+)$", text, re.M)
    if counts and [int(index) for index, _ in counts] != list(range(len(NAMES))):
        raise ValueError(f"missing or repeated instruction counters in {path}")
    instructions = {NAMES[int(i)]: int(n) for i, n in counts} if counts else None
    return dict(seconds=seconds, instructions=instructions, groups=group_costs(text),
                allocated_bytes={NAMES[int(i)]: int(size) for i, _, _, size in counters},
                disk_read_bytes=int(disk[1]) if disk else None,
                disk_written_bytes=int(disk[2]) if disk else None)


def trial(case, edit, driver, home, folder, cached, cc, *, backend="llvm", reuse_core=False, reuse_groups=False):
    project = home / "project"
    cache = home / "checks"
    env = dict(HOME=str(home), PATH=os.environ["PATH"], TMPDIR=str(home), LC_ALL="C", TZ="UTC",
               PRISM_CHECK_CACHE=str(cache), PRISM_CC=str(folder / "cc"), REAL_CC=str(cc),
               CC_REPORT=str(folder / "clang.csv"))
    wrapper = folder / "cc"
    wrapper.write_text('#!/bin/sh\nexec "$REAL_CC" -fproc-stat-report="$CC_REPORT" "$@"\n')
    wrapper.chmod(0o755)
    binary = folder / "program"
    imports = home / "imports"
    flags = ["--reuse-core", imports] if reuse_core else []
    groups = home / "groups"
    if reuse_groups:
        flags.extend(["--reuse-groups", groups, "--compiler-stats"])
    commands = {
        "check": [driver, "check", "--stats", *([] if cached else ["--no-cache"]), case.entry],
        "build": [driver, "build", *build_flags(backend), *flags, case.entry, "-o", binary],
        "test": [binary, *case.args],
    }
    stages = {}
    row = dict(stages=stages, cache_before=cache_size(cache), ok=False)
    for stage, command in commands.items():
        stages[stage] = measure(folder, stage, command, project, env)
        if stages[stage]["status"]:
            row["error"] = stage
            break
    else:
        output = (folder / "test.out").read_bytes()
        row["stdout"] = hashlib.sha256(output).hexdigest()
        row["ok"] = check_answer(case, edit == "private", output)
        if not row["ok"]:
            row["error"] = "unexpected output"
    row.update(cache_after=cache_size(cache))
    if reuse_core and (folder / "build.err").exists():
        messages = (folder / "build.err").read_text()
        events = re.findall(r"^checked import (\w+)", messages, re.M)
        kinds = re.findall(r"^checked import hit \S+(?: \((\w+)\))?$", messages, re.M)
        row["reuse_kind"] = {kind or "core": kinds.count(kind) for kind in sorted(set(kinds))}
        row["imports"] = {event: events.count(event) for event in sorted(set(events))}
        row["import_bytes"] = cache_size(imports)
        row["import_files"] = sum(1 for p in imports.rglob("*.core") if p.is_file())
        if row["ok"] and edit == "repeat" and not row["imports"].get("hit"):
            raise ValueError("no checked import was reused on repeat")
    if reuse_groups and row["ok"]:
        messages = (folder / "build.err").read_text()
        stats = re.search(r"^function groups (\d+) optimized hits (\d+) ownership hits (\d+) write failures (\d+)$",
                          messages, re.M)
        if not stats:
            raise ValueError("missing function group counts")
        total, optimized, owned, failed = map(int, stats.groups())
        if failed or not 0 <= owned <= optimized <= total or (edit == "repeat" and not owned):
            raise ValueError(f"unexpected reuse: {stats.group()}")
        row["groups"] = dict(total=total, optimized=optimized, owned=owned, bytes=cache_size(groups))
    if binary.exists():
        row.update(binary=digest(binary), executable_bytes=binary.stat().st_size)
    stats = re.findall("^check (.*)$", (folder / "check.err").read_text(), re.M)
    row["receipt"] = stats[-1] if stats else None
    if (folder / "clang.csv").exists():
        seconds = {}
        with (folder / "clang.csv").open() as report:
            for tool, _, micros, *_ in csv.reader(report):
                seconds[tool] = seconds.get(tool, 0) + int(micros) / 1e6
        row["clang_seconds"] = seconds
    if row["ok"]:
        if not row.get("clang_seconds"):
            raise ValueError("missing Clang compilation and link report")
        if not cached and (row["cache_before"] or row["receipt"] != "uncached"):
            raise ValueError("clean check was not isolated")
        if cached and edit == "repeat" and row["receipt"] != "hit":
            raise ValueError("repeated check did not hit")
        if cached and case == CASES["leaf"] and edit in ("private", "revert"):
            if row["receipt"] != "unchanged interfaces Leaf":
                raise ValueError("private edit did not preserve the Leaf interface")
    return row


def cache_size(path):
    return sum(p.stat().st_size for p in path.rglob("*") if p.is_file())


def sequence(args, name, role, cc):
    case = CASES[name]
    root = args.output / name / role
    root.mkdir(parents=True)
    driver = args.baseline if role == "baseline" else args.candidate
    if role == "profile":
        driver = args.profile
    warm = role in ("warm", "profile")
    rows = []
    for edit in EDITS:
        setup = monotonic()
        folder = root / edit
        folder.mkdir()
        home = root / ("shared" if warm else "home-" + edit)
        project = home / "project"
        if not warm or edit == "initial":
            home.mkdir()
            original = prepare(case, args.source, project)
        path = project / case.edited
        start = monotonic()
        if edit != "repeat":
            path.write_text(original.replace(case.before, case.after) if edit == "private" else original)
        print(name, role, edit, flush=True)
        row = dict(edit=edit, source=digest(path), role=role, case=name, setup_seconds=start - setup)
        try:
            row.update(trial(case, edit, driver, home, folder, warm, cc,
                             backend=args.backend, reuse_core=args.reuse_core and warm,
                             reuse_groups=args.reuse_groups and warm))
            if role == "profile" and row["ok"]:
                row["profile"] = {stage: phases(folder / f"{stage}.err") for stage in ("check", "build")}
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            row.update(ok=False, error=str(exc))
        row["seconds"] = monotonic() - start
        write_json(folder / "result.json", row)
        rows.append(row)
        print(name, role, edit, row.get("error", row.get("seconds")), flush=True)
    return rows


def compare(rows, roles=ROLES):
    return (len(rows) == len(roles) and {r["role"] for r in rows} == set(roles)
            and all(r["ok"] for r in rows)
            and len({(r["source"], r["stdout"]) for r in rows}) == 1)


def pins(args, cc):
    inputs = dict(baseline=digest(args.baseline), candidate=digest(args.candidate),
                  source=tree_digest(args.source / "src"), vendor=tree_digest(args.source / "vendor"),
                  manifest=digest(args.source / "prism.pr"), lock=digest(args.source / "prism.lock"),
                  runner=digest(Path(__file__)), clang=digest(cc), flags=build_flags(args.backend), jobs=args.jobs,
                  target=subprocess.check_output([cc, "-dumpmachine"], text=True).strip(),
                  platform=platform.platform(), reuse_core=args.reuse_core, reuse_groups=args.reuse_groups)
    if args.profile:
        inputs["profile"] = digest(args.profile)
    return inputs


def summarize(output, cases, roles, results):
    passed = True
    with (output / "edits.jsonl").open("w") as out:
        for name in cases:
            for edit in EDITS:
                rows = [r for r in results if r["case"] == name and r["edit"] == edit]
                ok = compare(rows, roles)
                if ok and any("imports" in r or "groups" in r for r in rows):
                    candidate = [r["binary"] for r in rows if r["role"] in ("clean", "warm")]
                    ok = len(candidate) == 2 and candidate[0] == candidate[1]
                passed &= ok
                print(json.dumps(dict(case=name, edit=edit, ok=ok, samples=rows)), file=out)
    return passed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("baseline", "candidate", "source", "output"):
        parser.add_argument(key, type=lambda path: Path(path).resolve())
    parser.add_argument("--cases", nargs="+", choices=CASES, default=list(CASES))
    parser.add_argument("--reuse-core", action="store_true",
                        help="reuse checked imports in warm candidate builds and require identical clean bytes")
    parser.add_argument("--reuse-groups", action="store_true",
                        help="reuse optimized and owned functions on warm builds and compare clean bytes")
    parser.add_argument("--backend", choices=["llvm", "native", "native-scan", "native-stack"], default="llvm")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--baseline-sha256", required=True, help="digest of the verified release executable")
    parser.add_argument("--profile", type=lambda path: Path(path).resolve(),
                        help="also run the instrumented compiler in a separate warm workspace")
    args = parser.parse_args()
    if not (args.source / "src/Stage0.pr").is_file() and set(args.cases) != {"leaf"}:
        parser.error("stamp src/Stage0.pr in the frozen source first")
    if args.jobs < 1 or len(set(args.cases)) != len(args.cases):
        parser.error("choose positive --jobs and distinct cases")
    if not shutil.which("clang"):
        parser.error("clang is required")
    cc = Path(shutil.which("clang")).resolve()
    frozen = pins(args, cc)
    if frozen["baseline"] != args.baseline_sha256:
        parser.error("release executable does not match the pinned digest")
    args.output.mkdir(parents=True)
    roles = (*ROLES, "profile") if args.profile else ROLES
    write_json(args.output / "pins.json", frozen)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(sequence, args, name, role, cc) for name in args.cases for role in roles]
        results = [row for task in tasks for row in task.result()]
    if pins(args, cc) != frozen:
        sys.exit("inputs or tools changed during the comparison")
    if not summarize(args.output, args.cases, roles, results):
        sys.exit("edit comparison failed")


if __name__ == "__main__":
    main()
