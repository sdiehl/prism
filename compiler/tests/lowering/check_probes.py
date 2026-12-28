"""Compare probed and plain lowering with the interpreter and both native routes.

Run python3 tests/lowering/check_probes.py after building the lowering suite.
"""
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from test import CC, COMPILER, RUNTIME, TESTS, dump, reference_output, backend

sys.path.insert(0, str(TESTS.parent / "benches"))
from bootstrap_sites import HERE, instrument, summarize


def check(source, work):
    interp = subprocess.run([COMPILER, "run", source], capture_output=True, timeout=30)
    expected = (interp.stdout.removesuffix(b"=> ()\n"), interp.stderr, interp.returncode)
    if interp.returncode != (1 if source.name == "Divide.pr" else 0):
        raise RuntimeError(f"unexpected interpreter result {expected!r}")
    for route in ("auto", "cells"):
        try:
            result = reference_output(source, work, route)
        except subprocess.CalledProcessError as exc:
            raise RuntimeError(exc.stderr.decode()) from exc
        if result != expected:
            raise RuntimeError(f"interpreter and {route} disagree on {source.name}")
    plain, observed = work / "plain.ll", work / "observed.ll"
    for general in (False, True):
        plain.write_bytes(dump("llvm", source, general))
        sites = instrument(plain, observed)
        for opt in ("-O0", "-O2"):
            exe = work / "program"
            backend.link(RUNTIME, plain, exe, opt)
            env = dict(os.environ, PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1", PRISM_REUSE_STATS="1")
            baseline = subprocess.run([exe], cwd=work, capture_output=True, env=env, timeout=30)
            # A fatal exit can leave the current driver stack live. Require
            # identical balances there, and zero live cells on normal return.
            counters = baseline.stderr[len(expected[1]):]
            balance = re.sub(rb"prism: [0-9]+ (cells allocated|cell bytes allocated|cells reused)\n",
                             b"", counters)
            if (not re.fullmatch(rb"prism: [0-9]+ cells leaked\n", balance)
                    or (not expected[2] and balance != backend.LEAKS)
                    or (baseline.stdout, baseline.stderr.removesuffix(counters),
                        baseline.returncode) != expected):
                raise RuntimeError(f"plain lowering diverged on {source.name}")
            subprocess.run([CC, opt, "-Wno-override-module", observed, HERE / "allocation_probe.c",
                            f"-DSITE_COUNT={len(sites)}", RUNTIME / "libprism_rt.a",
                            RUNTIME / "libprism_libm.a", "-lm", "-pthread", "-o", exe], check=True)
            rows = work / "sites.tsv"
            rows.unlink(missing_ok=True)
            p = subprocess.run([exe], cwd=work, capture_output=True, env=env, timeout=30)
            if (p.stdout, p.stderr, p.returncode) != (baseline.stdout, baseline.stderr, baseline.returncode):
                raise RuntimeError(f"probes changed {source.name} {general} {opt}: {p!r}")
            summarize([s.copy() for s in sites], rows.read_text().splitlines(), counters.decode())
    print(f"PASS {source.name}")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        fault = folder / "Divide.pr"
        fault.write_text('fn main() =\n  println("before")\n  println(1 / 0)\n')
        for path in [fault, *(TESTS / "lowering/cases" / f"{name}.pr"
                             for name in ("BoxedChoice", "PrefixAbort", "ThunkCleanup", "SharedSuffix"))]:
            check(path, folder)
