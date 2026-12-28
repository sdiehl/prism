"""Recreate the combined import failure and exercise callback rows across both tiers."""
import argparse
import os
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

MAIN = r"""import BenchProbe (sample, paired)
import Concurrent (Clock, sleep, run_clock)
import Control.Layer (Layer)
import Control.Rewrite (rw_then, rw_top_down)

fn ticks() : (List(Int), (List(Int), List(Int))) ! {Clock} =
  let first = sample(3, \() -> sleep(5))
  let sides = paired(2, \() -> sleep(2), \() -> sleep(7))
  (first, sides)

fn visit(x : Int) : Option(Int) ! {IO} =
  println(x)
  Some(x)

fn main() =
  println(show(run_clock(ticks)))
  println(show(rw_then(\(i) -> Some(i + 2), \(j) -> Some(j * 3))(4)))
  let tree = Layer { kids = \(x) -> if x > 0 then [x - 1] else [], rebuild = \(x, _) -> x }
  println(show(rw_top_down(tree, visit)(2)))
"""
EXPECTED = b"([5, 5, 5], ([2, 2], [7, 7]))\nSome(18)\n2\n1\n0\nSome(2)\n"


def prepare(root, std):
    body = (std / "Test/Bench.pr").read_text()
    for before, after in (
        ("last, tabulate,", "last, range,"),
        (r"tabulate(rounds, \(_) -> time_once(action))",
         r"map(\(_) -> time_once(action), range(0, rounds))"),
        (r"tabulate(rounds, \(round) -> duel(round, base, fresh))",
         r"map(\(round) -> duel(round, base, fresh), range(0, rounds))"),
    ):
        if body.count(before) != 1:
            raise ValueError(f"update callback fixture for {before}")
        body = body.replace(before, after)
    (root / "BenchProbe.pr").write_text(body)
    names = [".".join(p.relative_to(std).with_suffix("").parts)
             for p in sorted(std.rglob("*.pr"))]
    names[names.index("Test.Bench")] = "BenchProbe"
    imports, main = MAIN.split("\n\n", 1)
    for name, step in (("forward", 1), ("reverse", -1)):
        (root / f"{name}.pr").write_text("".join(f"import {m}\n" for m in names[::step]))
        (root / f"{name}Run.pr").write_text(
            "\n".join(imports.splitlines()[::step]) + "\n\n" + main)


def verified(log):
    """A successful dump alone does not establish that verification ran."""
    passes = set()
    for line in log.splitlines():
        if line.startswith("verify-opt "):
            fields = dict(item.split("=", 1) for item in line.split()[1:])
            if (fields.get("invalid") != "0" or fields.get("infrastructure") != "0"
                    or int(fields.get("valid", 0)) <= 0):
                return False
            passes.add(fields["pass"])
    return {"Simplify", "Inline", "Cse"} <= passes


def check(image, reference):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        prepare(root, image / "lib/std")
        for order in ("forward", "reverse"):
            for mode in ("machine", "machine-general"):
                ir = root / "out.ll"
                with ir.open("wb") as out:
                    subprocess.run([image / "bin/frontend", mode, "--opt", "2", "--lib",
                                    image / "lib", "--root", root, root / f"{order}Run.pr"],
                                   stdout=out, check=True, timeout=180)
                exe = root / "out"
                subprocess.run(["clang", "-O0", ir, image / "runtime/libprism_rt.a",
                                image / "runtime/libprism_libm.a", "-lm", "-pthread",
                                "-o", exe], check=True, timeout=60)
                run = subprocess.run([exe], capture_output=True, timeout=10, check=True)
                if (run.stdout, run.stderr) != (EXPECTED, b""):
                    raise ValueError((order, mode, run.stdout, run.stderr))
                print(order, mode, "ok", flush=True)
        if reference:
            failures = []
            for order in ("forward", "reverse"):
                p = subprocess.run([reference, "dump", "lowered", "-O2", root / f"{order}.pr",
                                    "--verify-opt"], stdout=subprocess.DEVNULL,
                                   stderr=subprocess.PIPE, text=True, timeout=600,
                                   env=dict(os.environ, PRISM_COMPILER_CACHE="0"))
                print(p.stderr, file=sys.stderr, end="")
                if p.returncode or not verified(p.stderr):
                    failures.append(order)
            if failures:
                raise SystemExit(f"reference failed combined imports: {failures}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    check(args.image.resolve(), args.reference)
