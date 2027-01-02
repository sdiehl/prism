"""Probe FloatBuf ownership using disposable copies of self-hosted LLVM."""
import argparse
import json
import os
from pathlib import Path
import random
import re
import resource
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "compiler/scripts"))
from rebuild import counters, digest

CC = os.getenv("PRISM_CC", "clang")
FLAGS = [CC, "-O2", "-ffp-contract=off", "-Wno-override-module", "-I", ROOT / "runtime"]
ENV = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
STATS = dict(ENV, PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1", PRISM_CHECK_LEAKS="1")
LARGE = 262144
CASES = {"saxpy": LARGE, "dot": LARGE, "dot_kernel": LARGE, "matrix": 512, "update": 4096,
         "update_kernel": LARGE, "shared": 4096, "shared_kernel": 4096, "transfer": 4096}


def run(*args, data=b"", env=ENV):
    p = subprocess.run(args, input=data, capture_output=True, timeout=120, env=env)
    if p.returncode:
        raise RuntimeError((args, p.returncode, p.stderr[:900]))
    return p


def expected(name, n):
    if name == "matrix":
        return f"{3*n**3}\n"
    if name.startswith("dot"):
        return f"{3*n}\n"
    if name == "saxpy":
        return f"{7*n//2}\n"
    old = f"{n}\n" if name in ("shared", "shared_kernel", "transfer") else ""
    return f"{2*n}\n{old}"


def trial_ir(ir, op):
    if op in ("direct", "consuming"):
        # Only a consumed reference can omit the balancing inc/dec pair.
        pattern = (r"(call i64 @prism_tbuf_set\(i64 (%\w+), [^\n]+\))\n"
                   r"  call void @prism_rc_dec.word\(i64 \2\)")
        ir, count = re.subn(pattern, r"\1", ir)
        if count != 1:
            raise ValueError("expected one adjacent buffer drop")
    return ir.replace("@prism_tbuf_set(", f"@{op}_set(")


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def measure(jobs, samples):
    rng = random.Random(45)
    result = {k: [] for k in jobs}
    order = list(jobs)
    for i in range(samples + 1):
        rng.shuffle(order)
        for name in order:
            command, data, want = jobs[name]
            start = cpu()
            p = run(*command, data=data)
            elapsed = cpu() - start
            if p.stdout != want or p.stderr:
                raise ValueError((name, p.stdout[:80], p.stderr[:100]))
            if i:
                result[name].append(round(elapsed, 3))
    return result


def bench(image, out, samples):
    out.mkdir(parents=True, exist_ok=False)
    driver = image / "bin/prism"
    libraries = [image / "runtime" / f"libprism_{name}.a" for name in ("rt", "libm")]
    jobs, stats = {}, {}

    def compile_ir(name, ir, runtime):
        path = out / name
        source = out / f"{name}.ll"
        source.write_text(ir)
        run(*FLAGS, source, runtime, *libraries, "-lm", "-pthread", "-o", path)
        return path

    def check(name, exe, n, want, timed=True):
        data = f"{n}\n".encode()
        p = run(exe, data=data, env=STATS)
        if p.stdout != want:
            raise ValueError((name, p.stdout, want))
        log = out / f"{name}.log"
        log.write_bytes(p.stderr)
        stats[name] = counters(log)
        if timed:
            jobs[name] = ([exe], data, want)

    store = out / "store.o"
    run(*FLAGS, "-c", HERE / "store.c", "-o", store)
    probes = {}
    for setter in ("prism_tbuf_set_owned", "prism_tbuf_set_bits"):
        probes[setter] = out / f"{setter}.o"
        run(*FLAGS, f"-Dprism_tbuf_set={setter}", "-c", HERE.parent / "buffer_probe.c",
            "-o", probes[setter])
    for name, n in CASES.items():
        binary = out / name
        run(driver, "build", HERE / f"{name}.pr", "-O2", "--save-temps", "-o", binary)
        ir = binary.with_suffix(".ll").read_text()
        want = expected(name, n).encode()
        check(name, binary, n, want)
        for size in (1024, 2048, 4096):
            if name != "matrix" and size != n:
                check(f"{name}-{size}", binary, size, expected(name, size).encode(),
                      size == 4096 and name == "update_kernel")
        if name == "matrix":
            # A/B the existing matmul implementation with only restrict removed.
            src = (ROOT / "runtime/prism_tbuf.c").read_text()
            if src.count("*restrict out") != 1:
                raise ValueError("matrix kernel changed")
            plain = out / "plain.c"
            if any(f"call i64 @{op}(" in ir for op in probes):
                adapter = (ROOT / "compiler/src/Runtime/tbuf_word.c").read_text()
                src = adapter.replace('#include "prism_tbuf.inc"', src)
            restricted = out / "restrict.c"
            restricted.write_text(src)
            plain.write_text(src.replace("*restrict out", "*out"))
            for label, obj in (("restrict", restricted), ("plain", plain)):
                key = f"matrix-{label}"
                check(key, compile_ir(key, ir, obj), n, want)
            continue
        if name.startswith("dot"):
            continue
        setter = next((op for op in probes if f"call i64 @{op}(" in ir), None)
        if setter:
            observed = ir.replace(f"@{setter}(", "@observed_set(")
            probe = compile_ir(f"{name}-probe", observed, probes[setter])
            p = run(probe, data=f"{n}\n".encode(), env=STATS)
            counts = re.search(rb"(\d+) calls (\d+) copies", p.stderr)
            copies = int(name in ("transfer", "shared", "shared_kernel"))
            if (not counts or tuple(map(int, counts.groups())) != (n, copies)
                    or p.stdout != want or b"0 cells leaked" not in p.stderr):
                raise ValueError((name, p.stdout, p.stderr))
            stats[name].update(stores=n, copies=copies, copied_bytes=copies*n*8)
            continue
        probe = compile_ir(f"{name}-probe", trial_ir(ir, "probe"), store)
        p = run(probe, data=f"{n}\n".encode(), env=STATS)
        counts = re.search(rb"stores (\d+) shared (\d+) copies (\d+)", p.stderr)
        if not counts or p.stdout != want or b"0 cells leaked" not in p.stderr:
            raise ValueError((name, p.stderr))
        calls, shared, copies = map(int, counts.groups())
        if calls != n or copies != shared:
            raise ValueError((name, calls, shared, copies))
        stats[name].update(stores=calls, copies=copies, copied_bytes=copies*n*8)
        print(name, stats[name], flush=True)
        if name == "update_kernel":
            small = run(probe, data=b"4096\n")
            if small.stderr != b"stores 4096 shared 0 copies 0\n":
                raise ValueError(small.stderr)
        if name == "transfer":
            if copies != 1:
                raise ValueError("expected exactly one live-alias copy")
            key = "transfer-consuming"
            check(key, compile_ir(key, trial_ir(ir, "consuming"), store), n, want)
        if name not in ("update_kernel", "saxpy"):
            continue
        if shared or ir.count("call i64 @prism_tbuf_set(") != 1:
            raise ValueError("refusing direct store on unqualified input")
        for op in ("dynamic", "borrowed", "consuming", "direct"):
            key = f"{name}-{op}"
            exe = compile_ir(key, ir if op == "dynamic" else trial_ir(ir, op), store)
            check(key, exe, n, want)

    # Whole-loop upper bound. Same buffers and arithmetic, no language-level
    # boxing. Compare every result byte against a non-vectorized build.
    for label, flags in (("scalar", ["-fno-vectorize", "-fno-slp-vectorize"]),
                         ("plain", []), ("restrict", ["-DOUT=restrict"])):
        path = out / label
        run(*FLAGS, *flags, HERE / "loops.c", HERE / "control.c", "-o", path)
        for op in ("saxpy", "dot", "update"):
            reference = run(out / "scalar", op).stdout
            if len(reference) != 8 * 32769:
                raise ValueError("incomplete numeric output")
            jobs[f"raw-{op}-{label}"] = ([path, op], b"", reference)
        for src in (HERE / "loops.c", out / "plain.c" if label == "plain" else ROOT / "runtime/prism_tbuf.c"):
            log = out / f"{label}-{src.stem}"
            p = run(*FLAGS, *flags, "-S", "-emit-llvm", "-Rpass=loop-vectorize",
                    "-Rpass-missed=loop-vectorize", src, "-o", log.with_suffix(".ll"))
            log.with_suffix(".remarks").write_bytes(p.stderr)

    times = measure(jobs, samples)
    report = dict(compiler=digest(image / "bin/compiler"), runtime=digest(libraries[0]),
                  clang=run(CC, "--version").stdout.decode().splitlines()[0],
                  sizes=CASES, counters=stats, cpu_ms=times)
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    for key, values in times.items():
        print(key, median(values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--samples", type=int, default=11)
    args = parser.parse_args()
    bench(args.image.resolve(), args.out.resolve(), args.samples)
