"""Schedule independent observations through compiler-differential."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

import fixture_contracts

ROOT = Path(__file__).resolve().parents[1]
ROUTES = ("evaluator", "llvm", "native", "native-scan")
SMOKE = set("""same_fringe NullableNames WordPatterns SuffixMismatch WrongWidth UnsignedOverflow SignedUnderflow NegativeWord
    default_lambda instance_capture shared_reuse adapter_open_result_row ShadowFacts ShadowCse nul_byte
    abort_after_resume masked_ask signed_zero masked_resume multishot_thunk_param Console
    main_returns_int main_heap_result cleanup_outer_abort string_edges str_view read_bad_utf8 accum""".split())


def records(group):
    rows = (ROOT / f"tests/{group}.jsonl").read_text().splitlines()
    if not rows:
        raise ValueError(f"empty inventory in {group}")
    return list(map(json.loads, rows))


def inventory(extra=None):
    cases = {}
    for group in ("negative/cases", "programs/check", "programs/cases",
                  "regressions/cases", "runtime/cases"):
        for row in records(group):
            path = ROOT / row["file"]
            if path in cases or not path.is_file():
                raise ValueError(f"duplicate or missing fixture {path}")
            if group == "negative/cases" and not row.get("code"):
                raise ValueError(f"missing diagnostic for {path}")
            if group not in ("negative/cases", "programs/check") and "stdout" not in row:
                raise ValueError(f"missing observation for {path}")
            cases[path] = row
    for folder in {path.parent for path in cases}:
        unlisted = set(folder.glob("*.pr")) - cases.keys()
        if unlisted:
            raise ValueError(f"unclassified fixtures: {sorted(unlisted)}")
    # Nine historical examples have no input_file header. Their explicit
    # paths disambiguate the copies used in the documentation.
    examples = {}
    for row in records("programs/examples"):
        path = ROOT / row["file"]
        if path.name in examples or path in cases or not path.is_file():
            raise ValueError(f"duplicate or missing example {path}")
        if row.get("snapshot", True):
            examples[path.name] = path
        cases[path] = row
    missing = SMOKE - {path.stem for path in cases}
    if missing:
        raise ValueError(f"missing smoke cases: {sorted(missing)}")
    linked = set()
    for snap in (ROOT / "tests/snapshots").glob("*.snap"):
        if not snap.name.startswith("snapshots__interpreter@"):
            raise ValueError(f"unclassified snapshot: {snap}")
        _, header, output = snap.read_text().split("---\n", 2)
        source = next((line.removeprefix("input_file: ") for line in header.splitlines()
                       if line.startswith("input_file: ")), None)
        path = ROOT / source if source else examples.pop(snap.stem.split("@", 1)[1])
        row = cases[path]
        expected = row["stdout"] + "=> " + str(row.get("value", "()")) + "\n"
        if row.get("status") == 1:
            expected = "ERROR: runtime: " + row["stderr"].removeprefix("prism: ")
        if output != expected or path in linked:
            raise ValueError(f"interpreter oracle differs: {snap}")
        linked.add(path)
    if examples or len(linked) != 254:
        raise ValueError(f"expected 254 linked interpreter snapshots, found {len(linked)}")
    if extra is None:
        extra = fixture_contracts.inventory(records("toolchain/templates"))
    uncovered = set((ROOT / "tests/cases").rglob("*.pr")) - cases.keys() - extra.keys()
    if uncovered or cases.keys() & extra.keys():
        raise ValueError(f"unexpected fixture coverage: {sorted(uncovered | (cases.keys() & extra.keys()))}")
    return cases


def check(driver, path, case):
    result = subprocess.run([driver, "check", "--json", path], capture_output=True, timeout=60)
    errors = json.loads(result.stdout)
    if "code" not in case:
        if result.returncode or errors:
            return f"check failed ({result.returncode}): {str(errors)[:300]}"
        with tempfile.TemporaryDirectory() as tmp:
            source = path
            if case.get("library"):
                # Standalone declaration fixtures need an entry point to link.
                source = Path(tmp) / path.name
                source.write_bytes(path.read_bytes() + b"\nfn main() = ()\n")
            artifact = Path(tmp) / "program"
            build = subprocess.run([driver, "build", source, "--backend-opt", "0", "-o", artifact],
                                   capture_output=True, timeout=90)
            if build.returncode or not artifact.is_file():
                return f"check passed but build failed ({build.returncode}): {build.stderr[-600:]!r}"
        return "pass"
    if result.returncode == 1 and errors:
        error = errors[0]
        loc = error["primary"]
        span = [loc["start"], loc["end"]] if loc else None
        if (error["schema"] == "prism.diagnostic/1" and error["code"] == case["code"]
                and span == case["span"] and (not loc or Path(loc["file"]) == path)):
            with tempfile.TemporaryDirectory() as tmp:
                artifact = Path(tmp) / "program"
                build = subprocess.run([driver, "build", path, "-o", artifact],
                                       capture_output=True, timeout=60)
                if build.returncode != 1 or artifact.exists():
                    return "rejected source produced an artifact or wrong build status"
            return "pass"
    return f"wanted {case['code']} at {case['span']}, got {result.returncode} {str(errors)[:300]}"


def execute(tool, driver, route, path, case, flags):
    # Keep destructive file operations inside the runner's private working directory.
    with tempfile.TemporaryDirectory() as scratch:
        err = case.get("stderr", "")
        if path.name in ("fs.pr", "fs_bytes.pr", "read_bad_utf8.pr"):
            source = path.read_text().replace("/tmp/prism_fs_", "prism_fs_")
            bad = "tests/cases/run/bad_utf8.bin"
            source = source.replace(bad, str(ROOT / bad))
            err = err.replace(bad, str(ROOT / bad))
            path = Path(scratch) / path.name
            path.write_text(source)
        channels = (case.get("stdin", ""), case["stdout"], err)
        cmd = [tool, driver, route, path, str(case.get("status", 0)),
               *(s.encode().hex() for s in channels)]
        if route != "evaluator":
            cmd.extend(flags)
        result = subprocess.run(cmd, capture_output=True, timeout=210 if route == "evaluator" else 90)
    if route == "evaluator" and "value" in case and result.returncode == 0:
        # Use the public run section on both split and standalone installations.
        report = subprocess.run([driver, "report", path],
                                capture_output=True, timeout=60)
        suffix = f"result: {json.dumps(case['value'])}\n".encode()
        _, marker, observation = report.stdout.rpartition(b"== run ==\n")
        if report.returncode or not marker or not observation.rstrip().endswith(b"\n" + suffix.rstrip()):
            return f"unexpected return value: {report.stdout[-120:]!r}"
    reason = result.stderr.decode(errors="replace")
    return "pass" if result.returncode == 0 else f"exit {result.returncode}: {reason[:250]}"


def run_jobs(group, jobs, run, workers, fail_fast):
    # Bound outstanding work so a slow earlier case cannot hide a later failure.
    results = [None] * len(jobs)
    remaining = iter(enumerate(jobs))
    with ThreadPoolExecutor(workers) as pool:
        pending = {}
        completed = 0
        while completed < len(jobs):
            while len(pending) < workers:
                item = next(remaining, None)
                if item is None:
                    break
                index, job = item
                pending[pool.submit(run, job)] = index
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                index = pending.pop(future)
                results[index] = future.result()
                if fail_fast and results[index] != "pass":
                    path, route = jobs[index]
                    print(path.relative_to(ROOT), route, results[index], flush=True)
                    raise SystemExit(1)
                completed += 1
                if completed % 50 == 0 or completed == len(jobs):
                    print(f"{group}: {completed}/{len(jobs)} completed", flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = ROOT / "compiler/target/standalone/bin/prism"
    parser.add_argument("--driver", default=os.getenv("PRISM_HOST", str(default)))
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--fail-fast", action="store_true",
                        help="report the first failure and stop scheduling new cases")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--opt", choices=("0", "1", "2"), default="1")
    parser.add_argument("--general", action="store_true")
    parser.add_argument("--group", choices=("check", "execution", "properties", "all"), default="all")
    args = parser.parse_args()
    driver = Path(args.driver).resolve(strict=True)
    extra = fixture_contracts.inventory(records("toolchain/templates"))
    cases = inventory(extra)
    flags = ["--opt", args.opt, "--backend-opt", "0"]
    if args.general:
        flags.append("--general")
    with tempfile.TemporaryDirectory() as tmp:
        def build(name):
            target = Path(tmp) / name
            source = ROOT / f"packages/compiler-differential/src/{name}.pr"
            subprocess.run([driver, "build", source, "--backend-opt", "0", "-o", target],
                           check=True, timeout=180)
            return target

        for group in ("check", "execution", "properties"):
            if args.group not in ("all", group):
                continue
            start = time.monotonic()
            if group == "properties":
                runner = build("Main")
                controls = ROOT / "packages/compiler-differential/tests/routes.sh"
                subprocess.run(["sh", controls, runner], check=True, timeout=90)
                config = [word for route in ROUTES for word in
                          ["--route", route, *([] if route == "evaluator" else flags)]]
                corpus = ROOT / "target/behavior/reduced"
                corpus.mkdir(parents=True, exist_ok=True)
                env = dict(os.environ, DIFF_CORPUS=str(corpus))
                # Rebuild in distinct roots using the same installed compiler.
                for row in records("bootstrap/rebuild"):
                    subprocess.run([runner, "llvm", driver, driver, ROOT / row["file"], "0"],
                                   env=env, check=True, timeout=120)
                for row in records("properties/campaigns"):
                    semantic = row["mode"] in ("shapes", "handlers", "ownership")
                    if semantic or row["mode"] == "generate":
                        campaign = [str(row["full" if args.full else "quick"]), str(row["seed"])]
                    elif row["mode"] == "mutate":
                        if not args.full:
                            continue
                        campaign = [ROOT / row["file"], str(row["budget"])]
                    else:
                        raise ValueError(row)
                    # Semantic campaigns own their oracle and route matrix.
                    options = [] if semantic else config
                    command = [runner, row["mode"], driver, driver, *campaign, *options]
                    result = subprocess.run(command, env=env, capture_output=True, timeout=1200)
                    log = result.stderr.decode(errors="replace")
                    print(log, end="", flush=True)
                    if result.returncode:
                        (corpus.parent / "failure.json").write_text(json.dumps({
                            "campaign": row, "routes": options or row["mode"], "result": log,
                            "replay": "compare replay DRIVER DRIVER target/behavior/reduced",
                        }, indent=2))
                        raise SystemExit(1)
                print(f"properties: {time.monotonic()-start:.1f}s")
                continue
            routes = ROUTES if group == "execution" else ["check"]
            tool = build("Golden") if group == "execution" else None
            if tool:
                for control in records("toolchain/controls"):
                    path = ROOT / control["file"]
                    altered = {**cases[path], **control["change"]}
                    for route in ("evaluator", "llvm"):
                        reason = execute(tool, driver, route, path, altered, flags)
                        if not reason.startswith("exit 1: " + control["difference"]):
                            raise RuntimeError(f"{route} missed {control}: {reason}")
            jobs = [(path, route) for path, case in cases.items()
                    if ("stdout" in case) == (group == "execution")
                    and (args.full or path.stem in SMOKE) for route in routes]
            if group == "check" and args.full:
                routes = [*routes, "fixture"]
                jobs.extend((path, "fixture") for path in extra)
            if not jobs:
                raise ValueError(f"empty {group} selection")

            def run(job):
                path, route = job
                try:
                    if route == "fixture":
                        return fixture_contracts.exercise(driver, path, extra[path])
                    if route == "check":
                        return check(driver, path, cases[path])
                    return execute(tool, driver, route, path, cases[path], flags)
                except (subprocess.TimeoutExpired, ValueError, KeyError) as error:
                    return str(error)[:250]

            results = run_jobs(group, jobs, run, args.jobs, args.fail_fast)
            for route in routes:
                observed = [r for (_, selected), r in zip(jobs, results) if selected == route]
                print(f"{route}: {observed.count('pass')}/{len(observed)} passed", flush=True)
            for (path, route), outcome in zip(jobs, results):
                if outcome != "pass":
                    print(path.relative_to(ROOT), route, outcome)
            passed = results.count("pass")
            print(f"{group}: {passed} passed, {time.monotonic()-start:.1f}s", flush=True)
            if passed != len(jobs):
                raise SystemExit(1)


if __name__ == "__main__":
    main()
