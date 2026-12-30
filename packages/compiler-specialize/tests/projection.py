"""Recheck generated modules and compare the guest, handwritten and residual code."""
import argparse
import os
from pathlib import Path
import random
import subprocess
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]
# The first expression is an independent implementation, the second pins
# the shape of the generated module, including sharing and fault placement.
CASES = {
    "scale": ("if x < 0 then 0 else 5 * x", "(if x < 0 then 0 else (5 * x))"),
    "dead": ("x", "x"),
    "guard": ("if x < 0 then 1 / 0 else x", "(if x < 0 then (1 / 0) else x)"),
    "signed": ("x - 1", "(x + (-1))"),
    "shadow": ("(x + 1) * x", "(let v0 = x in ((let v1 = (v0 + 1) in v1) * v0))"),
    "repeat": ("(x + 3) * (x + 3)", "(let v0 = (x + 3) in (v0 * v0))"),
}
MAIN = """
fn main() =
  let [raw] = args() else exit(2)
  let Some(x) = parse_int(raw) else exit(2)
  println(show(residual(x)))
"""


def observe(*cmd, timeout=10):
    p = subprocess.run(cmd, capture_output=True, timeout=timeout,
                       env=dict(os.environ, PRISM_CHECK_LEAKS="1"))
    lines = p.stderr.splitlines()
    if p.returncode == 0 and lines == [b"prism: 0 cells leaked"]:
        return p.stdout
    # Fatal guest faults terminate before the normal ownership epilogue.
    if (p.returncode == 1 and not p.stdout and lines[:1] == [b"fatal: division by zero"]
            and len(lines) == 2 and lines[1].endswith(b" cells leaked")):
        return None
    raise RuntimeError((cmd, p))


def qualify(prism, root, full):
    def compile_case(path, *options):
        output = root / path.stem
        subprocess.run([prism, "build", path, *options, "-o", output], check=True, timeout=180)
        return output

    guest = compile_case(PACKAGE / "examples/Guest.pr", "-O2")
    rng = random.Random(42)
    inputs = [-10**30, -1, 0, 1, 42, 10**30] + [rng.randint(-1000, 1000) for _ in range(5)]
    comparisons = 0
    for name, (hand, shape) in CASES.items():
        module = observe(guest, name)
        if not module or module != observe(guest, name):
            raise ValueError(f"{name}: generation failed or was not deterministic")
        signature = "pub fn residual(x : Int) : Int = "
        if not module.startswith((signature + shape + "\n-- ").encode()):
            raise ValueError((name, module))
        source = root / "Generated.pr"
        source.write_bytes(module)
        subprocess.run([prism, "check", source], check=True, timeout=60)
        source.write_bytes(module + MAIN.encode())
        manual = root / "Hand.pr"
        manual.write_text(signature + hand + "\n" + MAIN)
        baseline = compile_case(manual, "-O2")
        expected = {}
        for x in inputs:
            value = {"scale": max(0, x * 5), "dead": x, "guard": x if x >= 0 else None,
                     "repeat": (x + 3)**2, "signed": x - 1, "shadow": (x + 1) * x}[name]
            expected[x] = None if value is None else f"{value}\n".encode()
            if (observe(guest, name, "run", str(x)) != expected[x]
                    or observe(baseline, str(x)) != expected[x]):
                raise ValueError((name, x, "oracle mismatch"))
        for backend in ("llvm", "native"):
            for level in ([0, 1, 2] if full else [2]):
                for route in ([[], ["--general"]] if full else [[]]):
                    binary = compile_case(source, "--backend", backend, f"-O{level}", *route)
                    for x in inputs:
                        result = observe(binary, str(x))
                        if result != expected[x]:
                            raise ValueError((name, backend, level, route, x, expected[x], result))
                        comparisons += 1
    print(f"{comparisons} residual executions matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        qualify(args.prism.resolve(), Path(tmp), args.full)
