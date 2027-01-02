"""Independent arbitrary-precision answers for the word ABI."""
from pathlib import Path
import sys

FIXTURES = Path(__file__).resolve().parent / "faults/abi"
VALUES = [sign * (1 << bits) + delta for bits in (62, 63, 64)
          for sign in (-1, 1) for delta in (-1, 0, 1, 65)]
MASK = (1 << 64) - 1


def first_draw(seed):
    # SplitMix64, keeping the same high 62 bits as rand().
    z = (seed + 0x9e3779b97f4a7c15) & MASK
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return (z ^ (z >> 31)) >> 2


def trial(run, binary, mode, n, out="", err="", code=0):
    data = f"{mode}\n{n}\n".encode()
    result = run(binary, stdin=data, expect=code, timeout=5)
    if (result.stdout, result.stderr) != (out.encode(), err.encode()):
        raise AssertionError((binary, mode, n, result, out, err))


def narrowing(run, driver, root):
    runtime = driver.parent.parent / "runtime"
    # Single-file installations embed the runtime. Build the C-only probe
    # against the same pinned sources, and run every Prism probe installed.
    if not (driver.parent / "frontend").exists():
        runtime = root / "runtime"
        run(sys.executable, FIXTURES.parents[2] / "scripts/runtime.py", runtime)
    words = root / "words"
    run("clang", FIXTURES / "Words.c", runtime / "libprism_rt.a",
        runtime / "libprism_libm.a", "-lm", "-pthread", "-o", words)
    trial(run, words, "precision", 1_000_000, "1000000\n")
    trial(run, words, "precision", 1_000_001,
          err="fatal: float precision exceeds 1000000 digits\n", code=1)
    for n in VALUES:
        index = min(max(n, -(1 << 62)), (1 << 62) - 1)
        trial(run, words, "index", n, f"{index}\n")
        for mode, bits, message in (("deadline", 63, "deadline outside signed 64-bit range"),
                                    ("immediate", 62, "expected an immediate word")):
            if -(1 << bits) <= n < 1 << bits:
                trial(run, words, mode, n, f"{n}\n")
            else:
                trial(run, words, mode, n, err=f"fatal: {message}\n", code=1)
        if n % 256 == 65:
            trial(run, words, "bytes", n, "65\n")

    source = root / "Inputs.pr"
    source.write_bytes((FIXTURES / source.name).read_bytes())
    for route in ((), ("--general",), ("--backend", "native-stack"), ("--backend", "native")):
        for level in ("-O0", "-O2"):
            binary = root / ("inputs-" + "-".join((*route, level)))
            run(driver, "build", *route, source, level, "--backend-opt", "0", "-o", binary)
            for n in VALUES:
                byte = n % 256
                signed = (n + (1 << 63)) % (1 << 64) - (1 << 63)
                trial(run, binary, "normal", n,
                      f"{first_draw(n)}\n{byte}\n{byte}\n{byte}\n-1\n{signed}\n{n & MASK}\n")
                trial(run, binary, "array", n, err="fatal: array index out of bounds\n", code=1)
                trial(run, binary, "exit", n, code=byte or 1)
                trial(run, binary, "error", n, err=f"error({n})\n", code=1)
                trial(run, binary, "ticket", n, "2\n")
                if n < 0:
                    trial(run, binary, "precision", n, "1\n")
                else:
                    trial(run, binary, "precision", n,
                          err="fatal: float precision exceeds 1000000 digits\n", code=1)
                # Valid future timestamps are checked only by the adapter above.
                if signed != n:
                    trial(run, binary, "deadline", n,
                          err="fatal: deadline outside signed 64-bit range\n", code=1)
