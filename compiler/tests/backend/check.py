"""Build the independent emitter and compare native observations with Inkwell."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(HERE.parent / "lowering"))
import abi
from build import COMPILER, stage_reference
from runtime import libraries
import seed
TARGET = ROOT / "target" / "backend"
EMITTER = TARGET / "emit"
CC = os.getenv("PRISM_CC", "clang")
ASM = os.getenv("LLVM_AS", "llvm-as")
DIS = os.getenv("LLVM_DIS", "llvm-dis")
LEAKS = b"prism: 0 cells leaked\n"


def run(*args, data=None, timeout=60):
    p = subprocess.run(args, input=data, capture_output=True, timeout=timeout)
    if p.returncode:
        reason = p.stderr.decode(errors="replace")[-1800:]
        raise RuntimeError(f"{args[0]} exited {p.returncode}\n{reason}")
    return p.stdout


def stage_zero():
    seed.verify(COMPILER)
    runtime = TARGET / "runtime"
    libraries(runtime)
    return COMPILER, runtime


def stage_sources(src):
    stage_reference(src)
    return src / "Emit.pr"


def build_emitter(compiler):
    TARGET.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=TARGET) as tmp:
        src = Path(tmp)
        source = stage_sources(src)
        probe = src / "CheckBalance.pr"
        shutil.copyfile(HERE / "Balance.pr", probe)
        if b"balanced" not in run(compiler, "run", probe).splitlines():
            raise RuntimeError("ownership balance checks failed")
        # Compare v39's Inkwell output to the installed compiler's emitter.
        # v39 miscompiles the ownership pass of the emitter itself. Keep the
        # reference captures, observations and zero-leak check independent.
        host = Path(os.getenv("PRISM_HOST", ROOT / "target/standalone/bin/prism"))
        run(host, "build", ROOT / "src/Emit.pr", "--backend-opt", "0",
            "-o", src / "emit", timeout=600)
        (src / "emit").replace(EMITTER)


MODES = ("lowered", "conservative", "borrow", "reuse")


def capture(compiler, mode, source, level, layout):
    phase = "lowered-json" if mode == "lowered" else "post-effect-json"
    return abi.adapt(run(compiler, "dump", phase, source, "-O", level, timeout=300), layout)


def corpus(reference):
    output = subprocess.run([
        "cargo", "test", "--locked", "--release", "--test", "native",
        "core_input::runnable_backend_manifest", "--", "--ignored", "--nocapture"
    ], cwd=reference, stdout=subprocess.PIPE, check=True, text=True).stdout
    paths = [reference / path for path in re.findall(r"\bbackend-source (.+)$", output, re.M)]
    count = re.search(r"\bbackend-count (\d+)", output)
    if not paths or not count or len(set(paths)) != len(paths) or len(paths) != int(count[1]):
        raise RuntimeError("missing or duplicate runnable corpus entries")
    return paths


def self_ir(emitter, path, mode):
    p = subprocess.run([emitter, mode, path], capture_output=True, timeout=300,
                       env={**os.environ, "PRISM_CHECK_LEAKS": "1"})
    if p.returncode or p.stderr != LEAKS:
        raise RuntimeError(f"{emitter.name} exited {p.returncode}, stderr {p.stderr[-500:]!r}")
    return p.stdout


def link(runtime, bc, exe, opt="-O2"):
    run(CC, "-Wno-override-module", opt, bc,
        runtime / "libprism_rt.a", runtime / "libprism_libm.a",
        "-lm", "-pthread", "-o", exe, timeout=300)


def rebuild(compiler, runtime, mode, layout):
    """Hold the capture fixed and vary only the executable emitting LLVM."""
    with TemporaryDirectory(dir=TARGET) as tmp:
        work = Path(tmp)
        path = work / "emitter.json"
        source = stage_sources(work)
        path.write_bytes(capture(compiler, mode, source, "0", layout))
        first = self_ir(EMITTER, path, mode)
        assemble(first, work / "first.bc")
        second = work / "second"
        link(runtime, work / "first.bc", second)
        again = self_ir(second, path, mode)
        if first != again:
            raise RuntimeError("the two emitters disagree on their own capture")
        print(f"Backend fixed point: {len(first)} identical bytes of LLVM IR")


def assemble(text, path):
    run(ASM, "-o", path, "-", data=text)
    canonical = run(DIS, path, "-o", "-")
    # Rust can drop dead functions and add private workers. Compare public
    # word entries by symbol and arity after assembly, ignoring SSA spelling.
    entries = {}
    for symbol, args in re.findall(rb"^define .*?i64 @(prismfn_\w+)\(([^)]*)\)", canonical, re.M):
        entries[symbol] = args.count(b"i64")
    if entries.get(b"prismfn_main") != 0:
        raise RuntimeError("missing native entry point")
    return entries


def observe(exe):
    p = subprocess.run([exe], input=b"", capture_output=True, timeout=10,
                       env={**os.environ, "PRISM_CHECK_LEAKS": "1"})
    if p.returncode < 0 or not p.stderr.endswith(LEAKS):
        raise RuntimeError(f"{exe.name} exit {p.returncode}, stderr {p.stderr[-400:]!r}")
    return p.stdout, p.stderr[:-len(LEAKS)], p.returncode


def compare(compiler, runtime, emitter, source, level, tmp, mode, layout):
    if source.name == "RefusalMain.pr":
        for relative in ("Common/Refusal.pr", "Reports/Problem.pr"):
            dest = tmp / relative
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(ROOT / "src" / relative, dest)
        source = Path(shutil.copyfile(source, tmp / source.name))
    path = tmp / "capture.json"
    path.write_bytes(capture(compiler, mode, source, level, layout))
    reference = run(compiler, "dump", "llvm", source, "-O", level)
    emitted = self_ir(emitter, path, mode)
    if emitted != self_ir(emitter, path, mode):
        raise RuntimeError("non-deterministic rendering")
    rust = assemble(reference, tmp / "rust.bc")
    prism = assemble(emitted, tmp / "prism.bc")
    if not rust.items() <= prism.items():
        raise RuntimeError(f"missing or mismatched word entries {rust.items() - prism.items()}")
    archives = [runtime / "libprism_rt.a", runtime / "libprism_libm.a"]
    for opt in ("-O0", "-O2"):
        for name in ("rust", "prism"):
            link(runtime, tmp / f"{name}.bc", tmp / name, opt)
        expected, actual = observe(tmp / "rust"), observe(tmp / "prism")
        if expected != actual:
            raise RuntimeError(f"{opt} expected {expected!r}, got {actual!r}")
    if source == ROOT / "fixtures/core/Factorial.pr":
        run(emitter, "native", mode, path, tmp / "program.o", tmp / "native", *archives, CC)
        if observe(tmp / "native") != (b"720\n", b"", 0):
            raise RuntimeError("native driver failed")
        doc = json.loads(path.read_bytes())
        if mode != "lowered":
            main = next(f for f in doc["core"]["fns"] if f["name"] == "main")
            main["body"] = {"Dup": "Unit"}
            path.write_text(json.dumps(doc))
            bad = subprocess.run([emitter, mode, path], capture_output=True, timeout=10)
            if bad.returncode != 1 or bad.stdout or b"unexpected ownership" not in bad.stderr:
                raise RuntimeError("accepted pre-inserted ownership in post-effect Core")
        doc["format"] = "unknown"
        path.write_text(json.dumps(doc))
        bad = subprocess.run([emitter, mode, path], capture_output=True, timeout=10)
        if bad.returncode != 1 or bad.stdout or b"unsupported lowered format" not in bad.stderr:
            raise RuntimeError("expected a clean version refusal")


def fixtures():
    entries = []
    for folder, floor in (("core", 42), ("link", 16), ("effects", 4)):
        paths = sorted((ROOT / "fixtures" / folder).glob("*.pr"))
        if len(paths) < floor:
            raise RuntimeError(f"missing {folder} fixtures")
        entries.extend(paths)
    return entries + [ROOT / "fixtures/coremodules/Main.pr"]


def compile_one(compiler, runtime, source, level, output, mode, layout):
    if source.resolve() == output.resolve():
        raise ValueError("source and output must differ")
    with TemporaryDirectory(dir=output.absolute().parent) as work:
        tmp = Path(work)
        path = tmp / "capture.json"
        path.write_bytes(capture(compiler, mode, source.resolve(), level, layout))
        run(EMITTER, "native", mode, path, tmp / "program.o", tmp / "native",
            runtime / "libprism_rt.a", runtime / "libprism_libm.a", CC, timeout=180)
        (tmp / "native").replace(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--rebuild", action="store_true", help="check the backend fixed point")
    parser.add_argument("--mode", choices=MODES, default="reuse")
    suite = parser.add_mutually_exclusive_group()
    suite.add_argument("--sentinels", action="store_true")
    suite.add_argument("--corpus", action="store_true", help="include the full Rust runnable corpus")
    parser.add_argument("-o", "--output", type=Path, help="compile one source to a native executable")
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--level", choices=("0", "1", "2", "all"), default="1")
    parser.add_argument("--reference", type=Path, help="Rust checkout for additional corpora")
    args = parser.parse_args()
    if (args.sentinels or args.corpus) and not args.reference:
        parser.error("--reference required for Rust corpora")
    if args.rebuild and (args.files or args.sentinels or args.corpus or args.build_only or args.output):
        parser.error("--rebuild runs only the backend fixed point")
    if args.output and (len(args.files) != 1 or args.level == "all" or args.sentinels or args.corpus or args.build_only):
        parser.error("-o requires one source and one optimization level")
    compiler, runtime = stage_zero()
    build_emitter(compiler)
    layout = abi.check()
    if args.rebuild:
        rebuild(compiler, runtime, args.mode, layout)
        return
    if args.build_only:
        return
    if args.output:
        compile_one(compiler, runtime, args.files[0], args.level, args.output, args.mode, layout)
        return
    files = args.files or fixtures()
    if args.corpus:
        files.extend(corpus(args.reference))
    if args.sentinels:
        manifest = (args.reference / "tests/sentinel_corpus.txt").read_text()
        sentinels = [args.reference / row for row in manifest.splitlines() if row and not row.startswith("#")]
        if not sentinels:
            raise RuntimeError("empty sentinel manifest")
        files.extend(sentinels)
    levels = ("0", "1", "2") if args.level == "all" else (args.level,)
    with TemporaryDirectory(dir=TARGET) as build:
        # Keep one immutable binary throughout a sweep, even during a rebuild.
        emitter = Path(build) / "emit"
        os.link(EMITTER, emitter)

        def check_one(job):
            source, level = job
            label = f"{source.parent.name}/{source.name} -O{level}"
            with TemporaryDirectory(dir=build) as tmp:
                try:
                    compare(compiler, runtime, emitter, source.resolve(), level, Path(tmp), args.mode, layout)
                except (RuntimeError, subprocess.TimeoutExpired) as e:
                    print(f"FAIL {label} {e}", file=sys.stderr, flush=True)
                    return False
            print(f"ok {label}", flush=True)
            return True

        jobs = [(source, level) for source in files for level in levels]
        with ThreadPoolExecutor(max_workers=2) as pool:
            passed = sum(pool.map(check_one, jobs))
    print(f"{passed}/{len(jobs)} matched at both backend levels")
    return int(passed != len(jobs))


if __name__ == "__main__":
    sys.exit(main())
