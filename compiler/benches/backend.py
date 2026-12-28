"""Compare the same source through Inkwell and four Prism ownership configurations."""

import argparse
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests/backend"))
import check


def sample(command, repeats):
    def once():
        start = perf_counter_ns()
        out = check.run(*command, data=b"", timeout=300)
        return out, perf_counter_ns() - start

    expected, _ = once()
    samples = []
    for _ in range(repeats):
        out, elapsed = once()
        if out != expected:
            raise RuntimeError(f"unstable output from {command[0]}")
        samples.append(elapsed)
    return expected, round(median(samples) / 1e6, 3)


def counts(exe, expected, *args):
    env = dict(os.environ, PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1",
               PRISM_RC_STATS="1", PRISM_REUSE_STATS="1")
    p = subprocess.run([exe, *args], input=b"", env=env, check=True, capture_output=True, timeout=300)
    if p.stdout != expected:
        raise RuntimeError("instrumentation changed stdout")
    stats = {key.decode(): int(value) for value, key in
             re.findall(rb"^prism: (\d+) (.+)$", p.stderr, re.M)}
    if stats["cells leaked"]:
        raise RuntimeError(f"{exe.name} leaked {stats['cells leaked']} cells")
    return stats


def benchmark(compiler, runtime, src, level, repeats, work):
    def dump(phase):
        return [compiler, "dump", phase, src.resolve(), "-O", level]

    paths = {}
    for phase in ("post-effect-json", "lowered-json"):
        paths[phase] = work / phase
        paths[phase].write_bytes(check.run(*dump(phase), timeout=300))
    reference = None
    results = {}
    for mode in ("inkwell", *check.MODES):
        if mode == "inkwell":
            command = dump("llvm")
        else:
            path = paths["lowered-json" if mode == "lowered" else "post-effect-json"]
            command = [check.EMITTER, mode, path]
        ir, elapsed = sample(command, repeats)
        if mode != "inkwell" and ir != check.self_ir(check.EMITTER, path, mode):
            raise RuntimeError("unstable emitter under leak checking")
        bc = work / f"{mode}.bc"
        exe = work / mode
        check.assemble(ir, bc)
        check.link(runtime, bc, exe)
        observed = check.observe(exe)
        if reference is None:
            reference = observed
        elif reference != observed:
            raise RuntimeError(f"{mode} differs from Inkwell")
        out, runtime_ms = sample([exe], repeats)
        stats = counts(exe, out)
        results[mode] = {
            "source_to_ir_ms" if mode == "inkwell" else "capture_to_ir_ms": elapsed,
            "ir_bytes": len(ir), "run_ms": runtime_ms, **stats,
        }
    if src.resolve() == check.HERE / "Walk.pr" and level == "1":
        base, loan, reuse = (results[m] for m in ("conservative", "borrow", "reuse"))
        if not loan["rc increments on cells"] < base["rc increments on cells"]:
            raise RuntimeError("borrowing did not eliminate retains on the live spine")
        if not reuse["cells reused"] or reuse["cells allocated"] >= loan["cells allocated"]:
            raise RuntimeError("reverse failed to recycle the input spine")
    return results


def self_benchmark(compiler, runtime, repeats, work):
    """Measure both native emitters on identical post-effect bytes."""
    src = check.stage_sources(work)
    path = work / "program.json"
    path.write_bytes(check.capture(compiler, "reuse", src, "0"))
    expected = check.self_ir(check.EMITTER, path, "reuse")
    reference = check.run(compiler, "dump", "llvm", src, "-O", "0", timeout=300)
    rows = {}
    for name, ir in (("inkwell", reference), ("prism", expected)):
        exe = work / name
        bc = work / f"{name}.bc"
        check.assemble(ir, bc)
        check.link(runtime, bc, exe)
        out, elapsed = sample([exe, "reuse", path], repeats)
        if out != expected:
            raise RuntimeError(f"{name} failed to reproduce its input program's IR")
        rows[name] = {"capture_to_ir_ms": elapsed, **counts(exe, expected, "reuse", path)}
    return {"ir_bytes": len(expected), "capture_bytes": path.stat().st_size,
            "repeats": repeats, "results": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, default=[])
    parser.add_argument("--level", choices=("0", "1", "2"))
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--self", action="store_true",
                        help="benchmark the emitter compiled at Prism -O0 and LLVM -O2")
    args = parser.parse_args()
    if args.self and (args.files or args.level is not None):
        parser.error("--self selects its own source and level")
    if args.repeats < 1:
        parser.error("positive repeat count required")
    args.level = args.level or "1"
    compiler, runtime = check.stage_zero()
    check.build_emitter(compiler)
    if args.self:
        with TemporaryDirectory(dir=check.TARGET) as tmp:
            print(json.dumps(self_benchmark(compiler, runtime, args.repeats, Path(tmp))))
        return
    for src in args.files or [check.HERE / "Walk.pr"]:
        with TemporaryDirectory(dir=check.TARGET) as tmp:
            rows = benchmark(compiler, runtime, src, args.level, args.repeats, Path(tmp))
            print(json.dumps({"file": str(src), "level": args.level,
                              "repeats": args.repeats, "results": rows}), flush=True)


if __name__ == "__main__":
    main()
