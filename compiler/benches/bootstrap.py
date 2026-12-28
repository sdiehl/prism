"""Run after just build and just schemes. Each pair uses a fresh directory.

Cold means the first command with empty build outputs, warm the identical
command repeated. No OS cache flush. RSS is the largest process high-water
mark reported by wait4, not the sum across parallel compiler processes.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT.parent / "prism"
TARGET = ROOT / "target"
STAGE1 = TARGET / "prism-in-prism"


def sample(command, cwd, env, output):
    with output.open("wb") as stream:
        start = perf_counter()
        with subprocess.Popen(command, cwd=cwd, env=env, stdout=stream) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            elapsed = perf_counter() - start
            proc.returncode = os.waitstatus_to_exitcode(status)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, command)
    scale = 1024**2 if sys.platform == "darwin" else 1024
    return elapsed, usage.ru_maxrss / scale


def measure(name, count, command, cwd, validate=None):
    samples = {"cold": [], "warm": []}
    for _ in range(count):
        with TemporaryDirectory(dir=TARGET) as tmp:
            work = Path(tmp)
            output = work / "output"
            args, env = command(work)
            for state in samples:
                elapsed, rss = sample(args, cwd, env, output)
                if validate:
                    validate(output)
                samples[state].append((elapsed, rss))
                print(name, state, elapsed, rss, file=sys.stderr, flush=True)
    report(name, samples)


def report(name, samples):
    for state, runs in samples.items():
        print(json.dumps(dict(phase=name, state=state, seconds=median(t for t, _ in runs),
                              peak_mib=max(r for _, r in runs), runs=runs)), flush=True)


def rust(work):
    return (["cargo", "build", "--release", "--locked"],
            dict(os.environ, CARGO_TARGET_DIR=str(work / "cargo")))


def stage1(work):
    compiler = Path(os.environ.get("PRISM", RUST / "target/release/prism")).resolve()
    return ([compiler, "src/Main.pr", "-o", work / "stage1"],
            dict(os.environ, PRISM_STORE_PATH=str(work / "store")))


def incremental(count):
    """Time edits in a disposable checkout and verify each against a clean link."""
    samples = {key: [] for key in ("cold", "warm", "comment", "body", "interface")}
    for _ in range(count):
        with TemporaryDirectory(dir=TARGET) as tmp:
            work = Path(tmp)
            shutil.copytree(ROOT / "src", work / "src")
            args, env = stage1(work)
            infer = work / "src/Infer"
            pattern = infer / "Pattern.pr"
            binary = work / "stage1"
            for state in samples:
                if state == "comment":
                    with pattern.open("a") as out:
                        out.write("\n-- trivia-only edit\n")
                elif state == "body":
                    replace_in([pattern], "expanded pattern", "expanded alternative")
                elif state == "interface":
                    replace_in(infer.glob("*.pr"), "lookup_scheme", "get_scheme")
                result = sample(args, work, env, work / "output")
                samples[state].append(result)
                print("incremental", state, *result, file=sys.stderr, flush=True)
                if state == "cold":
                    expected = binary.read_bytes()
                elif state in ("body", "interface"):
                    fresh = work / state
                    fresh.mkdir()
                    command, clean_env = stage1(fresh)
                    subprocess.run(command, cwd=work, env=clean_env, check=True)
                    expected = (fresh / "stage1").read_bytes()
                if binary.read_bytes() != expected:
                    raise RuntimeError(f"{state}: incremental binary differs from clean build")
    report("incremental", samples)


def replace_in(paths, old, new):
    changed = False
    for path in paths:
        source = path.read_text()
        if old in source:
            path.write_text(source.replace(old, new))
            changed = True
    if not changed:
        raise RuntimeError(f"missing edit target {old!r}")


def frontend(verb, entry):
    def command(work):
        (work / "empty").mkdir()
        shutil.copytree(ROOT / "src", work / "src")
        shutil.copytree(RUST / "lib", work / "lib")
        source = work / "src" / entry
        if entry == "CoreWire.pr":
            shutil.copyfile(ROOT / "tests/differential" / entry, source)
        env = {"PATH": str(work / "empty"), "HOME": str(work)}
        if verb == "rust-check":
            return [TARGET / "scheme-oracle", source, "--check"], env
        return [STAGE1, verb, "--lib", work / "lib", source], env
    return command


def revision(path):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()


def profile(entry, validate):
    """Collect native counters separately so instrumentation cannot affect timings."""
    fields = ("cells allocated", "cell bytes allocated", "rc increments",
              "rc decrements", "eff ops allocated", "drive steps")
    with TemporaryDirectory(dir=TARGET) as tmp:
        work = Path(tmp)
        command, env = frontend("coverage", entry)(work)
        env.update(PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1",
                   PRISM_EFFOP_STATS="1", PRISM_DRIVE_STATS="1")
        output = work / "output"
        with output.open("wb") as stream:
            run = subprocess.run(command, cwd=TARGET, env=env, stdout=stream,
                                 stderr=subprocess.PIPE, text=True, check=True)
        validate(output)
        counters = {}
        for line in run.stderr.splitlines():
            prefix, _, rest = line.partition(" ")
            value, _, field = rest.partition(" ")
            if prefix == "prism:" and field in fields:
                counters[field] = int(value)
        missing = set(fields) - counters.keys()
        if missing:
            raise RuntimeError(f"{entry}: missing runtime counters {sorted(missing)}")
        print(json.dumps(dict(entry=entry, counters=counters)), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--profile", action="store_true",
                        help="collect native counters after each frontend self-check")
    parser.add_argument("phase", choices=["rust", "stage1", "incremental", "frontend", "all"])
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("at least one pair is required")
    TARGET.mkdir(exist_ok=True)
    print(json.dumps(dict(machine=platform.platform(), rust=revision(RUST),
                          frontend=revision(ROOT))), flush=True)
    if args.phase != "rust" and not STAGE1.is_file():
        parser.error("run just build first")
    if args.phase in ("rust", "all"):
        measure("rust", args.runs, rust, RUST)
    if args.phase in ("stage1", "all"):
        def check_binary(output):
            # Each compiler must be runnable. Keep validation outside the timer.
            binary = output.parent / "stage1"
            subprocess.run([binary, "--primitives"], check=True, stdout=subprocess.DEVNULL)

        measure("stage1", args.runs, stage1, ROOT, check_binary)
    if args.phase in ("incremental", "all"):
        incremental(args.runs)
    if args.phase in ("frontend", "all"):
        if not (TARGET / "scheme-oracle").is_file():
            parser.error("run just schemes first")
        for entry in ["Main.pr", "CoreWire.pr"]:
            for verb in ["parse", "coverage", "rust-check"]:
                reference = None

                def validate(output):
                    nonlocal reference
                    text = output.read_text()
                    digest = hashlib.sha256(text.encode()).hexdigest()
                    if reference is None:
                        reference = digest
                        print(json.dumps(dict(entry=entry, command=verb,
                                              result=text.splitlines()[-1], sha256=digest)), flush=True)
                    if reference != digest:
                        raise RuntimeError(f"{entry}: nondeterministic {verb}")

                measure(f"{verb} {entry}", args.runs, frontend(verb, entry), TARGET, validate)
                if verb == "coverage" and args.profile:
                    profile(entry, validate)


if __name__ == "__main__":
    main()
