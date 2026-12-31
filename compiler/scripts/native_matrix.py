"""Compare trusted programs across Core levels and both compilers' effect routes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
import re
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from regression import PACKAGE, PRISM, executable_corpus

RUN = PRISM / "tests/cases/run"
FILES = {"fs": "prism_fs_case.txt", "fs_bytes": "prism_fs_bytes_case.bin"}
BAD = Path("tests/cases/run/bad_utf8.bin")
TRACE = Path(__file__).resolve().parents[1] / "tests/differential/traces/ResumeOrder.pr"
EXPECTED_EVENTS = b"enter\nleft\nbranch 2\nright\nbranch 1\ncleanup\n"
ROUTES = ("rust", "cells", "prism", "general")

# v39 truncated each result at 63 bytes in both the runtime and interpreter.
# All six values in float_prec.pr are exactly representable.
def precision_output(limit=None):
    samples = [(1.5, 60), (1.5, 61), (1.5, 62), (1.5, 200), (1048576.5, 58), (3.25, 4)]
    return "".join(f"{value:.{digits}f}"[:limit] + "\n" for value, digits in samples).encode()


# v0.39 runtime/prism_mobility.c always returns Teleport.Unsupported.
# This fixture ignores those results. Its interpreter actually lands the
# closures. Pin both contracts to the exact input and run the interpreter
# at every level alongside the compiled routes.
REFERENCE_ERRATA = {
    "c07e125f8d36067d259f0e3c535dea16b3ee3dd9f49ed8b824129e52bdc18c3b":
        {"expected": b"40\n11\n", "reference": b"", "interp": b"40\n11\n"},
    "c6567c10ed59ae0493de1faf3d45e2fb6e4ec626f01fedc05657feb921d766c0":
        {"expected": precision_output(), "reference": precision_output(63), "interp": precision_output(63)},
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepare(path, cwd):
    data = path.read_bytes()
    if path.stem in FILES:
        local = FILES[path.stem].encode()
        absolute = b"/tmp/" + local
        if data.count(absolute) != 1:
            raise ValueError("review filesystem fixture paths")
        data = data.replace(absolute, local)
    if b'"/tmp/' in data:
        raise ValueError("unisolated fixture")
    if path.stem == "read_bad_utf8":
        (cwd / BAD).parent.mkdir(parents=True)
        shutil.copyfile(PRISM / BAD, cwd / BAD)
    (cwd / "Input.pr").write_bytes(data)


def files(cwd):
    return {str(p.relative_to(cwd)): digest(p.read_bytes())
            for p in cwd.rglob("*") if p.is_file() and not p.is_symlink()}


def invoke(cwd, cmd, env):
    result = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=90)
    if result.returncode:
        detail = result.stderr.decode(errors="replace")
        raise ValueError(f"{cmd} exited {result.returncode}: {detail[-1000:]}")
    return result.stdout


def ir_directory(root, level):
    # Preserve the default pair paths consumed by llvm-audit and rc-audit.
    return root if level == 1 else root / f"O{level}"


def environment(tmp):
    return dict(PATH=os.environ["PATH"], LC_ALL="C", TZ="UTC", HOME=tmp, TMPDIR=tmp,
                PRISM_COMPILER_CACHE="0")


def refusal(result):
    detail = re.sub(r"\x1b\[[0-9;]*m", "", result.stderr.decode(errors="replace"))
    code = re.search(r"\bE[0-9]{4}\b", detail)
    return {"kind": "refusal" if code else "compiler-failure",
            "code": code.group() if code else None, "exit": result.returncode,
            "diagnostic": detail[-4000:]}


def trial(args, path, level, route, imports=()):
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        prepare(path, cwd)
        for name in imports:
            (cwd / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path.parent / name, cwd / name)
        env = environment(tmp)
        if route in ("interp", "lowered"):
            flags = ["run"] if route == "interp" else ["dump", "lowered"]
            before = files(cwd)
            result = subprocess.run([args.reference, *flags, f"-O{level}", "Input.pr"],
                                    cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                    stdout=subprocess.PIPE if route == "interp" else subprocess.DEVNULL,
                                    stderr=subprocess.PIPE, timeout=240 if route == "lowered" else 90)
            if result.returncode:
                return refusal(result)
            if route == "lowered":
                return {"status": 0}
            if not result.stdout.endswith(b"=> ()\n"):
                return {"kind": "inconclusive", "blocked": "expected a Unit entry point"}
            # The CLI writes compile diagnostics and program stderr to one pipe.
            # Strip only the exact diagnostic prefix from an independent check.
            stderr = result.stderr
            if stderr:
                check = subprocess.run([args.reference, "check", f"-O{level}", "Input.pr"],
                                       cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                       capture_output=True, timeout=90)
                if check.returncode or not stderr.startswith(check.stderr):
                    return {"kind": "inconclusive", "blocked": "inconsistent compile diagnostics"}
                stderr = stderr.removeprefix(check.stderr)
            return observation(path, cwd, before, 0, result.stdout.removesuffix(b"=> ()\n").hex(),
                               stderr.hex())
        flags = ["Input.pr", f"-O{level}", "--backend-opt", "0"]
        collect = level in getattr(args, "ir_levels", (1,)) and route in ("rust", "prism")
        if route in ("rust", "cells"):
            env["PRISM_EFFECT_ROUTE"] = "auto" if route == "rust" else "cells"
            cmd = [args.reference]
        else:
            cmd = [args.host, "build"]
            if route in ("native", "scan"):
                cmd.extend(["--backend", "native-stack" if route == "native" else "native"])
            if route == "general":
                cmd.append("--general")
            if collect:
                cmd.append("--save-temps")
        result = subprocess.run([*cmd, *flags, "-o", "program"], cwd=cwd, env=env,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
        if result.returncode:
            return refusal(result)
        if collect:
            ir = (invoke(cwd, [args.reference, "dump", "llvm", *flags], env)
                  if route == "rust" else (cwd / "program.ll").read_bytes())
            if b"define " not in ir:
                raise ValueError("empty LLVM module")
            (ir_directory(args.output, level) / f"{path.stem}.{route}.ll").write_bytes(ir)
        before = files(cwd)
        status, out, err = invoke(cwd, [args.observer], env).decode().splitlines()
        return observation(path, cwd, before, int(status), out, err)


def observation(path, cwd, before, status, out, err):
    after = files(cwd)
    events = (cwd / "events").read_bytes() if path.name == TRACE.name and (cwd / "events").exists() else None
    return dict(events=events.hex() if events is not None else None, status=status,
                stdout=out, stderr=err, files={k: after.get(k) for k in before.keys() | after.keys()
                                               if before.get(k) != after.get(k)})


def observe(args, path, key, imports=()):
    route, level = key.split("-")
    try:
        return trial(args, path, int(level), route, imports)
    except subprocess.TimeoutExpired:
        return {"kind": "timeout"}
    except (ValueError, OSError) as e:
        signal = re.search(r"Signaled\((\d+)\)", str(e))
        if signal and str(args.observer) in str(e):
            return {"kind": "signal", "signal": int(signal[1])}
        return {"kind": "timeout" if "DeadlineExceeded" in str(e) else "inconclusive",
                "blocked": str(e)}


def routes_for(routes, source):
    if source in REFERENCE_ERRATA and "interp" not in routes:
        return (*routes, "interp")
    return routes


def case(args, path, imports=()):
    source = digest(path.read_bytes())
    routes = routes_for(args.routes, source)
    observations = {}
    for level in args.levels:
        for route in routes:
            key = f"{route}-{level}"
            observations[key] = observe(args, path, key, imports)
    failures = classify(observations, source)
    if path == TRACE:
        failures.extend(key for key, value in observations.items()
                        if key not in failures and value.get("events") != EXPECTED_EVENTS.hex())
    data = dict(source=source, observations=observations, failures=failures)
    if imports:
        data["imports"] = {n: digest((path.parent / n).read_bytes()) for n in imports}
    for level in getattr(args, "ir_levels", (1,)):
        directory = ir_directory(args.output, level)
        data["llvm"] = {
            route: digest((directory / f"{path.stem}.{route}.ll").read_bytes())
            for route in ("rust", "prism") if "status" in observations[f"{route}-{level}"]
        }
        (directory / (path.stem + ".json")).write_text(json.dumps(data, sort_keys=True) + "\n")
    print(path.stem, failures or ("known reference difference" if source in REFERENCE_ERRATA else "agree"), flush=True)
    return len(failures)


def checked_pair(directory, name):
    """Never measure stale LLVM after a failed or interrupted collection."""
    row = json.loads((directory / f"{name}.json").read_text())
    if row["failures"] or classify(row["observations"], row.get("source")):
        raise ValueError(f"{name}: failed observation")
    for side in ("rust", "prism"):
        if digest((directory / f"{name}.{side}.ll").read_bytes()) != row.get("llvm", {}).get(side):
            raise ValueError(f"{name}: missing or stale {side} LLVM digest")
    return row


def classify(observations, source=None):
    if source in REFERENCE_ERRATA:
        errata = REFERENCE_ERRATA[source]

        def expected(key):
            route = key.split("-")[0]
            side = {"rust": "reference", "cells": "reference", "interp": "interp"}.get(route, "expected")
            return dict(events=None, status=0, stdout=errata[side].hex(), stderr="", files={})

        return [key for key, value in observations.items() if value != expected(key)]
    baseline = observations["interp-0"] if "interp-0" in observations else observations["rust-1"]
    return [key for key, value in observations.items()
            if "status" not in value or value != baseline]


LIB = """pub fn inc(x : Int) = x + 1
pub effect Step
  step(Int) : Int
"""


def render(names, twice, capture=False):
    # Reusing x is safe because the closure captures the first let before
    # the second is bound. The negative control changes the reference.
    first, arg, second, payload, resume, result = names
    captured = arg if capture else first
    call = f"{resume}({payload} + 1)"
    if twice:
        call += f" + {resume}({payload} + 2)"
    return f"""import Lib (inc, step, Step)
fn main() =
  let {first} = inc(2)
  let add = \\({arg} : Int) -> {captured} + {arg}
  let {second} = add({first} + 1)
  let answer =
    handle step({second}) with
      step({payload}) resume {resume} => {call}
      return {result} => {result}
  println(answer)
"""


def alpha_campaign(args):
    paths = []
    for mode in ("once", "twice"):
        for spelling, names in (("shadow", ("x", "n", "x", "x", "k", "x")),
                                ("fresh", ("first", "delta", "next", "input", "resume_it", "out")),
                                ("capture", ("x", "n", "x", "x", "k", "x"))):
            path = args.output / f"{mode}_{spelling}.pr"
            path.write_text(render(names, mode == "twice", spelling == "capture"))
            paths.append(path)
    (args.output / "Lib.pr").write_text(LIB)
    with ThreadPoolExecutor(args.jobs) as pool:
        failed = sum(pool.map(lambda path: case(args, path, ("Lib.pr",)), paths))
    if failed:
        raise SystemExit(f"{failed} route or level disagreements")
    for mode in ("once", "twice"):
        def baseline(spelling):
            data = json.loads((args.output / f"{mode}_{spelling}.json").read_text())
            return data["observations"]["rust-1"]
        original = baseline("shadow")
        if original != baseline("fresh") or original["stdout"] == baseline("capture")["stdout"]:
            raise SystemExit(f"{mode}: alpha law or capture control failed")
    print(f"2 alpha pairs and 2 capture controls agreed on all {len(args.routes) * len(args.levels)} configurations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--alpha", action="store_true")
    modes.add_argument("--pairs-only", action="store_true",
                       help="collect the two default-route O1 dumps for LLVM and RC audits")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    for key in ("reference", "host", "output"):
        setattr(args, key, getattr(args, key).absolute())
    args.levels = (1,) if args.pairs_only else (1, 0, 2)
    args.routes = ("rust", "prism") if args.pairs_only else ROUTES
    if not args.pairs_only and (platform.system(), platform.machine()) in (
            ("Darwin", "arm64"), ("Linux", "aarch64"), ("Linux", "arm64"), ("Linux", "x86_64")):
        args.routes += ("native", "scan")
    args.output.mkdir(parents=True)
    args.observer = args.output / "observe"
    subprocess.run([args.reference, PACKAGE / "tools/Observe.pr", "-o", args.observer], check=True)
    if args.alpha:
        if args.names:
            parser.error("--alpha generates its own cases")
        return alpha_campaign(args)
    paths = [RUN / f"{name}.pr" for name in (*FILES, "read_bad_utf8")] + executable_corpus() + [TRACE]
    if args.names:
        paths = [p for p in paths if p.stem in args.names]
        if set(args.names) != {p.stem for p in paths}:
            parser.error("unknown case")
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda path: case(args, path), paths))
    failed = sum(results)
    total = sum(len(routes_for(args.routes, digest(p.read_bytes())))
                for p in paths) * len(args.levels)
    print(f"{len(paths)} programs, {total} trials, {failed} unexpected")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
