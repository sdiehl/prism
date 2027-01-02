"""Exercise both code generators against plain and checked C runtimes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "compiler/scripts"))
from runtime import CC, libraries

SAN = ("-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer")
MODES = {"plain": (), "sanitized": SAN, "debug": ("-DPRISM_RT_DEBUG",)}
ENV = dict(os.environ, ASAN_OPTIONS="detect_leaks=0", UBSAN_OPTIONS="halt_on_error=1")


def build(prism, source, work, backend, *extra):
    runtime = work.parent / "plain"
    output = work / "program"
    output.unlink(missing_ok=True)
    env = dict(ENV, PRISM_CC=CC, PRISM_RUNTIME=str(runtime))
    subprocess.run([prism, "build", source, "--backend", backend, "--backend-opt", "0",
                    *extra, "-o", output], cwd=work, check=True, env=env, timeout=120)
    return output


def observe(program):
    run = subprocess.run([program], cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                         env=dict(ENV, PRISM_CHECK_LEAKS="1"), timeout=30)
    if run.returncode < 0 or any(msg in run.stderr for msg in
                                 (b"AddressSanitizer", b"runtime error:", b"UndefinedBehaviorSanitizer")):
        raise RuntimeError(run.stderr.decode(errors="replace"))
    return run.returncode, run.stdout, run.stderr


def host_strings(prism, work, backend):
    sentinel = work / "a"
    source = work / "Nul.pr"
    for call in ('remove_file(p)', 'println(read_file(p))', 'write_file(p, "x")',
                 'append_file(p, "x")', 'println(show(file_exists(p)))', 'println(system(p))',
                 'println(bytes_length(read_bytes(p)))', 'let _result = write_bytes(p, string_to_bytes("x"))\n  ()'):
        prefix = ("echo changed > " + shlex.quote(str(sentinel)) if "system" in call else str(sentinel))
        imports = "import Data.Bytes (..)\n" if "bytes" in call else ""
        source.write_text(imports + f'fn main() =\n  let p = concat("{prefix}", concat(str_of_char(chr(0)), "b"))\n  {call}\n')
        for route in ([], ["--general"]):
            sentinel.write_bytes(b"original")
            status, out, err = observe(build(prism, source, work, backend, *route))
            if (status != 1 or out or err.splitlines()[:1] != [b"prism: interior NUL in path or command"]
                    or sentinel.read_bytes() != b"original"):
                raise RuntimeError((call, route, status, out, err))


def check(prism, work, backend, cases):
    if not cases:
        raise ValueError("empty runtime corpus")
    for mode, flags in MODES.items():
        runtime = work / mode
        libraries(runtime, source=ROOT / "runtime", cc=(CC, *flags))
    arena = work / "arena"
    subprocess.run([CC, *SAN, "-DPRISM_ARENA_REPLAY", "-Iruntime", "tests/fixtures/fuzz_arena.c",
                    "-o", arena], cwd=ROOT, check=True)
    subprocess.run([arena], env=ENV, check=True, timeout=30)
    hostile = work / "nested-regions"
    subprocess.run([CC, *SAN, "-Iruntime", "tests/fixtures/arena_hostile.c",
                    work / "sanitized/libprism_rt.a", work / "sanitized/libprism_libm.a",
                    "-lm", "-pthread", "-o", hostile], cwd=ROOT, check=True)
    subprocess.run([hostile], env=dict(ENV, PRISM_VERIFY_ARENAS="1"), check=True, timeout=30)
    probes = work / "probes"
    probes.mkdir()
    host_strings(prism, probes, backend)
    if backend == "native":
        host_strings(prism, probes, "native-stack")

    # Only the runtime varies. Reuse the same IR or native object, including
    # the compiler's original entry point, for both instrumented links.
    def exercise(pair):
        i, case = pair
        trial = work / str(i)
        trial.mkdir()
        # Isolate fixtures from the repository's package manifest. Execution
        # still runs at the root so relative data-file paths keep working.
        source = trial / case.name
        source.write_bytes(case.read_bytes())
        artifact = trial / ("program.ll" if backend == "llvm" else "program.o")
        print(f"{backend} {i}/{len(cases)} {source.name}", flush=True)
        expected = observe(build(prism, source, trial, backend, "--save-temps"))
        if expected[0] == 0 and b"prism: 0 cells leaked" not in expected[2]:
            raise RuntimeError((source, expected))
        for mode, flags in MODES.items():
            if mode == "plain":
                continue
            runtime = work / mode
            output = trial / mode
            subprocess.run([CC, *flags, "-O0", "-Wno-override-module", artifact,
                            runtime / "libprism_rt.a", runtime / "libprism_libm.a",
                            "-lm", "-pthread", "-o", output], check=True, timeout=90)
            result = observe(output)
            if result != expected:
                raise RuntimeError((source, mode, expected, result))

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(exercise, enumerate(cases, 1)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    parser.add_argument("backend", choices=("llvm", "native"))
    args = parser.parse_args()
    args.prism = args.prism.resolve()
    cases = sorted((ROOT / "tests/cases/run").glob("*.pr"))
    cases.extend(sorted((ROOT / "compiler/fixtures/arena").glob("*.pr")))
    cases.extend(sorted((ROOT / "tests/fixtures/tier_cross").glob("arena_*.pr")))
    with TemporaryDirectory() as tmp:
        check(args.prism, Path(tmp), args.backend, cases)
