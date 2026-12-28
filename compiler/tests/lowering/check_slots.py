"""Compare callback positions and repeated captures across all execution routes."""
import argparse
import json
from tempfile import TemporaryDirectory
from pathlib import Path

from check_aliases import classify
from frame_cost import sample
from test import calls


def batch():
    definitions, calls, expected = [], [], []
    for slot in range(3):
        def insert(xs, callback):
            return ", ".join([*xs[:slot], callback, *xs[slot:]])

        params = insert(["xs : List(Int)", "acc : Int"], "f : (Int) -> Int")
        step = insert(["tail", "acc + f(x)"], "f")
        args = insert(["xs", "seed"], "copy")
        definitions.append(f"""fn walk{slot}({params}) : Int =
  match xs of
    [] => acc
    x :: tail => walk{slot}({step})

fn run{slot}(xs : List(Int), seed : Int, scale : Int) =
  let bump = \\(x : Int) -> scale * x + seed
  let copy = bump
  let left = walk{slot}({args})
  let right = walk{slot}({args})
  left + right + bump(seed)
""")
        for xs, seed, scale in [([], 1, 2), ([1, 2, 3], 3, 4), ([5, 2, 7], 2, 0)]:
            calls.append(f"  println(run{slot}({xs}, {seed}, {scale}))")
            value = 2 * (seed + sum(scale * x + seed for x in xs)) + scale * seed + seed
            expected.append(str(value))
    return "\n".join([*definitions, "fn main() =", *calls, ""]), ("\n".join(expected) + "\n").encode()


def optimized(args, source, expected, general):
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        (cwd / "Input.pr").write_text(source)
        _, lowered, _ = sample(args.frontend, args.image, cwd, 2, general, expected)
    fs = {f["name"]: f["body"] for f in json.loads(lowered)["core"]["fns"]}
    for slot in range(3):
        first, second, local = calls(fs[f"run{slot}"])
        if (first != second or first == f"walk{slot}" or first == local
                or set(calls(fs[first])) != {first, local}):
            raise RuntimeError(f"expected a shared worker and lifted callback at slot {slot}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("reference", "observer", "frontend", "image"):
        parser.add_argument(arg, type=lambda p: Path(p).resolve())
    args = parser.parse_args()
    args.ir_levels = ()
    source, expected = batch()
    for level in range(3):
        for route in ("fast", "general", "interp", "rust", "cells"):
            if level == 2 and route in ("fast", "general"):
                optimized(args, source, expected, route == "general")
            else:
                reason = classify(args, source, expected, level, route)
                if reason:
                    raise SystemExit(f"O{level} {route}: {reason}")
            print(level, route, "passed", flush=True)
