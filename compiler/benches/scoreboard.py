"""Compare whole builds from the same sources. A comparison never grants handover."""
import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import signal
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from build import COMPILER
from seed import verify

CASES = {"small": "src/Main.pr", "emitter": "src/Emit.pr", "compiler": "src/Main.pr"}
MINIMUM = {"clean": 1/3, "noop": .5, "private": .5, "public": .5, "run": .9}
MAXIMUM = {"rss": 2, "size": 1.25}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def files(root):
    return {str(f.relative_to(root)): digest(f) for f in sorted(root.rglob("*")) if f.is_file()}


def prepare(case, dest):
    base = ROOT / "benches/small" if case == "small" else ROOT
    shutil.copytree(base / "src", dest / "src")
    shutil.copy2(base / "prism.pr", dest)
    if case != "small":
        shutil.copy2(base / "prism.lock", dest)
        shutil.copytree(base / "vendor", dest / "vendor")


def measure(argv, work, env, dest, label, timeout=1200):
    out, err = (dest / (label + suffix) for suffix in (".out", ".err"))
    with out.open("wb") as stdout, err.open("wb") as stderr:
        start = monotonic()
        with subprocess.Popen(argv, env=env, cwd=work, stdout=stdout, stderr=stderr,
                              start_new_session=True) as p:
            timer = Timer(timeout, os.killpg, [p.pid, signal.SIGKILL])
            timer.start()
            try:
                _, status, usage = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
            finally:
                timer.cancel()
        elapsed = monotonic() - start
    if p.returncode:
        raise RuntimeError(f"{label} exited {p.returncode}: {err.read_bytes()[-400:]!r}")
    return dict(seconds=elapsed, cpu=usage.ru_utime + usage.ru_stime,
                rss=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
                exit=p.returncode, stdout=digest(out), stderr=digest(err))


def phase_times(log):
    return {row[1]: float(row[2].removesuffix("ms"))
            for line in log.read_text().splitlines()
            if len(row := line.split("\t")) >= 3 and row[0] == "phase" and row[2].endswith("ms")}


def trial(case, level, backend, image, tool, dest, capture, inputs):
    dest.mkdir()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        prepare(case, work)
        if files(work) != inputs:
            raise RuntimeError("workload changed during the comparison")
        source = CASES[case]
        host = tool == "prism"
        cli = image / "bin/prism" if host else COMPILER
        flags = ["-O", level, "--backend-opt", backend]
        env = dict(HOME=tmp, TMPDIR=tmp, LC_ALL="C", TZ="UTC", PATH=os.environ["PATH"],
                   PRISM_CC=shutil.which(os.environ.get("PRISM_CC", "clang")))
        cold = dict(env, PRISM_COMPILER_CACHE="0")
        build = [cli, *(["build"] if host else ["--time-compile"]), source, *flags, "-o", "app"]
        result = {"clean": measure(build, work, cold, dest, "clean")}
        result["size"] = (work / "app").stat().st_size
        result["rss"] = result["clean"]["rss"]
        if not host:
            result["phases_ms"] = phase_times(dest / "clean.err")
        args = []
        if case == "emitter":
            with (work / "input.json").open("wb") as stream:
                subprocess.run([COMPILER, "dump", "lowered-json", ROOT / "fixtures/core/Factorial.pr",
                                "-O", level], env=cold, cwd=work, check=True, timeout=120, stdout=stream)
            result["input"] = digest(work / "input.json")
            args = ["input.json"]
        elif case == "compiler":
            args = ["check", "--lib", image / "lib", "src/Compiler.pr"]
        result["run"] = measure(["./app", *args], work, env, dest, "run")
        if capture:
            try:
                result["llvm"] = measure([cli, "dump", "llvm", source, "-O", level],
                                         work, cold, dest, "llvm")["stdout"]
            except RuntimeError as exc:
                result["llvm_diagnostic"] = str(exc)
        check = [cli, "check", source]
        measure(check, work, env, dest, "prime")
        result["noop"] = measure(check, work, env, dest, "noop")
        entry = work / source
        original = entry.read_text()
        if original.count("fn main() =") != 1:
            raise ValueError("entry shape changed")
        entry.write_text(original.replace("fn main() =", "fn main() =\n  let probe_local = 1\n ", 1))
        result["private"] = measure(check, work, env, dest, "private")
        with entry.open("a") as out:
            out.write("\npub fn probe_identity(x : Int) : Int = x\n")
        result["public"] = measure(check, work, env, dest, "public")
        return result


def first_function(a, b):
    """Give a useful diagnostic even when a module header differs at byte zero."""
    def bodies(data):
        return {m[1]: m[0] for m in re.finditer(rb"^define [^\n@]*@([^ (]+)\([^\n]*\n.*?^}", data, re.M | re.S)}
    left, right = bodies(a), bodies(b)
    for key in sorted(left.keys() | right.keys()):
        if left.get(key) != right.get(key):
            return {"name": key.decode(errors="replace"), "rust": key in left, "prism": key in right}
    return None


def limits(path=None):
    """Sites may override individual handover ratios without changing the goal."""
    values = {**MINIMUM, **MAXIMUM}
    if path:
        overrides = json.loads(path.read_text())
        if not isinstance(overrides, dict) or overrides.keys() - values.keys():
            raise ValueError("unknown performance budget")
        for k, v in overrides.items():
            if type(v) not in (int, float) or not math.isfinite(v) or v <= 0:
                raise ValueError(f"invalid budget for {k}")
        values.update(overrides)
    return values


def scores(pairs, targets):
    metrics = {}
    for key, target in targets.items():
        row = {}
        for tool in ("rust", "prism"):
            xs = [p[tool][key]["seconds"] if key in MINIMUM else p[tool][key] for p in pairs]
            row[tool] = dict(median=median(xs), low=min(xs), high=max(xs))
        rust, prism = row["rust"]["median"], row["prism"]["median"]
        if min(rust, prism) <= 0:
            raise ValueError(f"invalid measurement for {key}")
        ratio = rust / prism if key in MINIMUM else prism / rust
        row.update(ratio=ratio, target=target, competitive=prism <= rust,
                   within=ratio >= target if key in MINIMUM else ratio <= target)
        metrics[key] = row
    return metrics


def failed(result, enforce=False):
    return bool(result["blocked"] or not result.get("execution") or
                (enforce and any(not m["within"] for m in result["metrics"].values())))


def summary(pairs, folder, targets=None):
    complete = [p for p in pairs if all("error" not in r for r in p.values())]
    if not complete:
        return {"blocked": len(pairs)}
    parity = all(p["rust"].get("input") == p["prism"].get("input") and
                 all(p["rust"]["run"][k] == p["prism"]["run"][k]
                     for k in ("exit", "stdout", "stderr")) for p in complete)
    result = dict(blocked=len(pairs)-len(complete), execution=parity, llvm=None, metrics={})
    first = pairs[0]
    if all("llvm" in r for r in first.values()):
        result["llvm"] = first["rust"]["llvm"] == first["prism"]["llvm"]
        if not result["llvm"]:
            a, b = [(folder / ("0-" + tool) / "llvm.out").read_bytes() for tool in ("rust", "prism")]
            result["first_function"] = first_function(a, b)
            result["first_byte"] = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    result["metrics"] = scores(complete, targets or limits())
    result["misses"] = [k for k, m in result["metrics"].items() if not m["within"]]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, default=ROOT / "target/standalone")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--level", choices=tuple("012"), action="append")
    parser.add_argument("--backend-opt", choices=tuple("0123sz"), default="2")
    parser.add_argument("--case", choices=CASES, action="append")
    parser.add_argument("--profile", type=Path, help="attach a separate frontend_passes report")
    parser.add_argument("-o", type=Path, required=True)
    parser.add_argument("--budgets", type=Path, help="JSON overrides for handover ratios")
    parser.add_argument("--enforce-budgets", action="store_true")
    args = parser.parse_args()
    targets = limits(args.budgets)
    if args.enforce_budgets and args.runs < 5:
        parser.error("budget enforcement needs at least five paired samples")
    if args.runs < 1:
        parser.error("positive run count required")
    verify(COMPILER)
    image = args.image.resolve()
    clang = shutil.which(os.environ.get("PRISM_CC", "clang"))
    if not clang or not (image / "bin/prism").is_file():
        parser.error("need clang and an installed image from just standalone")
    args.o.mkdir(parents=True)
    report = dict(format="prism-scoreboard-v1", host=platform.platform(), runs=args.runs,
                  provisional=args.runs < 5, backend=args.backend_opt, reference=digest(COMPILER),
                  clang=subprocess.check_output([clang, "--version"], text=True),
                  image=files(image), cases={})
    if args.profile:
        profile = json.loads(args.profile.read_text())
        if profile["format"] != "prism-frontend-passes-v1":
            parser.error("unrecognized bootstrap profile")
        report["separate_bootstrap_profile"] = profile
    any_failed = False
    for case in args.case or CASES:
        with TemporaryDirectory() as tmp:
            prepare(case, Path(tmp))
            inputs = files(Path(tmp))
        for level in args.level or "012":
            name = f"{case}-O{level}"
            folder = args.o / name
            folder.mkdir()
            pairs = []
            for i in range(args.runs):
                pair = {}
                for tool in (["rust", "prism"] if i % 2 == 0 else ["prism", "rust"]):
                    print(name, i, tool, flush=True)
                    try:
                        pair[tool] = trial(case, level, args.backend_opt, image, tool,
                                           folder / f"{i}-{tool}", i == 0, inputs)
                    except (RuntimeError, subprocess.CalledProcessError, OSError) as e:
                        print(e, flush=True)
                        pair[tool] = {"error": str(e)}
                pairs.append(pair)
                score = summary(pairs, folder, targets)
                report["cases"][name] = dict(inputs=inputs, pairs=pairs, summary=score)
                (args.o / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            any_failed |= failed(score, args.enforce_budgets)
            print(name, {k: v for k, v in score.items() if k != "metrics"}, flush=True)
            if "metrics" in score:
                print(f"{'metric':<12} {'Rust':>12} {'Prism':>12} {'ratio':>9} {'target':>10}")
                for key, row in score["metrics"].items():
                    unit = "MiB" if key in MAXIMUM else "ms"
                    scale = 1 / 2**20 if key in MAXIMUM else 1000
                    result = [row[tool]["median"] * scale for tool in ("rust", "prism")]
                    relation = "<=" if key in MAXIMUM else ">="
                    print(f"{key + ' ' + unit:<12} {result[0]:12.2f} {result[1]:12.2f} "
                          f"{row['ratio']:8.2f}x {relation} {row['target']:6.2f}x")
    return int(any_failed)


if __name__ == "__main__":
    sys.exit(main())
