"""Run a deterministic workload repeatedly, then join allocation counts by site."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from build import COMPILER, RUST, stage
from runtime import CC, RUNTIME, libraries


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*cmd, **kw):
    return subprocess.run(cmd, check=True, timeout=600, stdout=subprocess.PIPE, **kw).stdout


def build_tool(work, compiler=COMPILER):
    src = work / "src"
    stage(src)
    shutil.copyfile(HERE / "WhyAlloc.pr", src / "WhyAlloc.pr")
    exe = work / "observer"
    run(compiler, "build", src / "WhyAlloc.pr", "-O0", "--backend-opt", "0", "-o", exe)
    return exe


def measure(work, sites, opt, repeats, arguments, runtime=RUNTIME):
    plain = work / "plain"
    instrumented = work / "observed"
    link = [runtime / "libprism_rt.a", runtime / "libprism_libm.a", "-lm", "-pthread"]
    flags = ["-Wno-override-module", "-O" + opt]
    run(CC, *flags, work / "plain.ll", *link, "-o", plain)
    run(CC, *flags, work / "observed.ll", HERE / "allocation_probe.c",
        f"-DSITE_COUNT={len(sites)}", *link, "-o", instrumented)
    env = dict(os.environ, PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1", PRISM_REUSE_STATS="1")

    def execute(exe):
        start = perf_counter_ns()
        p = subprocess.run([exe, *arguments], cwd=work, input=b"", capture_output=True,
                           timeout=300, check=True, env=env)
        return (p.stdout, p.stderr), perf_counter_ns() - start

    expected, _ = execute(plain)
    samples = []
    for _ in range(repeats):
        output, elapsed = execute(plain)
        if output != expected:
            raise RuntimeError("unstable workload output or counters")
        samples.append(elapsed)
    output, instrumented_ns = execute(instrumented)
    if output != expected or b"prism: 0 cells leaked" not in output[1]:
        raise RuntimeError("instrumentation changed observations or leaked")
    counters = re.compile(rb"prism: (\d+) (cells allocated|cells reused|cell bytes allocated|cells leaked)\n")
    readings = counters.findall(output[1])
    stats = {key.decode(): int(value) for value, key in readings}
    if len(readings) != 4 or len(stats) != 4 or stats["cells leaked"] != 0:
        raise RuntimeError("missing or ambiguous runtime counters")
    # Compare user stderr too, excluding only the four runtime counters.
    observed = len(output[0]).to_bytes(8, "big") + output[0] + counters.sub(b"", output[1])
    rows = (work / "sites.tsv").read_text().splitlines()
    events = []
    for site, row in zip(sites, rows, strict=True):
        calls, hits = map(int, row.split())
        fresh = calls - hits
        misses = fresh if site["outcome"] == "reuse_attempt" else 0
        events.append([site["site"], fresh, hits, misses])
    stats["unattributed_fresh"] = stats["cells allocated"] - sum(x[1] for x in events)
    stats["unattributed_hits"] = stats["cells reused"] - sum(x[2] for x in events)
    if min(stats.values()) < 0:
        raise RuntimeError("per-site counts exceed runtime totals")
    return dict(samples_ns=samples, instrumented_ns=instrumented_ns, totals=stats,
                events=events, output=digest(observed), ir=digest((work / 'plain.ll').read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("function")
    parser.add_argument("source", type=Path)
    parser.add_argument("-o", "--out", required=True, type=Path)
    parser.add_argument("--backend", choices=("rust", "prism"), default="rust")
    parser.add_argument("--installed", type=Path, help="take lowered input from this installed Prism driver")
    parser.add_argument("--lowered", type=Path, help="save the exact lowering input to the observer")
    parser.add_argument("--ownership", type=Path, help="save the checked ownership body for external analysis")
    parser.add_argument("--store", type=Path, help="record a corresponding frozen definition from this store")
    parser.add_argument("--tool", type=Path, help="already built WhyAlloc client")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--arg", action="append", default=[])
    parser.add_argument("--opt", choices=("0", "2"), default="0")
    args = parser.parse_args()
    if args.ownership and not args.installed:
        parser.error("--ownership requires --installed")
    if args.store and not args.installed:
        parser.error("--store requires --installed")
    if args.installed and args.backend != "prism":
        parser.error("--installed requires --backend prism")
    if args.runs < 1:
        parser.error("--runs must be positive")
    if not (RUNTIME / "libprism_rt.a").exists():
        libraries()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        tool = args.tool or build_tool(work, args.installed or COMPILER)
        capture = work / "capture.json"
        if args.installed:
            installed = args.installed.absolute()
            post = run(installed, "dump", "lowered", args.source, "-O", "0")
            capture.write_bytes(post)
            command = [tool, "installed", args.function, capture]
            compiler = installed.parent / "compiler"
            if not compiler.is_file():
                compiler = installed
        else:
            compiler = COMPILER
            post = run(COMPILER, "dump", "post-effect-json", args.source, "-O", "0")
            capture.write_bytes(post if args.backend == "prism" else
                                run(COMPILER, "dump", "lowered-json", args.source, "-O", "0"))
            command = [tool, args.backend, args.function, capture]
        if args.lowered:
            args.lowered.write_bytes(capture.read_bytes())
        report = json.loads(run(*command, work / "plain.ll", work / "observed.ll"))
        result = measure(work, report["sites"], args.opt, args.runs, args.arg)
        result.update(format="prism-alloc-profile-v1", subject=report["subject"],
                      function=report["function"], backend=report["backend"], sites=report["sites"],
                      target=platform.platform(), clang=run(CC, "--version").decode().splitlines()[0],
                      compiler=digest(compiler.read_bytes()), observer=digest(tool.read_bytes()),
                      runtime=digest(b"".join((RUNTIME / name).read_bytes()
                                              for name in ("libprism_rt.a", "libprism_libm.a"))),
                      workload=digest(json.dumps(args.arg).encode()), opt=args.opt,
                      input=digest(post), source=digest(args.source.read_bytes()), capture=digest(capture.read_bytes()))
        if args.installed:
            actual = json.loads(run(installed, "why", "alloc", args.function, args.source, "-O", "0", "--json"))
            if actual["subject"] != result["subject"]:
                raise RuntimeError("installed and instrumented ownership subjects differ")
            frontend = installed.parent / "frontend"
            result["frontend"] = digest((frontend if frontend.is_file() else installed).read_bytes())
            if args.ownership:
                # Pin the producer identities as reported by the installed driver.
                # The benchmark's own provenance uses a different digest format.
                facts = (n["fact"] for n in actual["evidence"]["nodes"])
                inputs = {f["kind"]: f["value"] for f in facts if isinstance(f, dict)}
                result["build"] = {k: inputs[k] for k in
                                   ("compiler", "frontend", "host", "flags", "source", "lowered")}
                args.ownership.write_bytes(run(tool, "ownership", args.function, capture))
        if args.store:
            entry = json.loads(run(installed, "store", args.store, args.function, "--json"))
            result["definition"] = entry["address"]
        profile = work / "result.json"
        profile.write_text(json.dumps(result, indent=2) + "\n")
        ranked = run(*command, profile)
        args.out.write_bytes(profile.read_bytes())
        print(ranked.decode().strip())


if __name__ == "__main__":
    main()
