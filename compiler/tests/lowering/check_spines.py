"""Check list spine reuse against an input-only allocation control."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from frame_cost import run, sample


def probe(frontend, image, size, operation, shared=False):
    source = f"""import Data.List (map, filter, foldl, replicate)

fn transform(xs : List(Int)) = map(\\(x) -> x + 1, xs)
fn retain(xs : List(Int)) = filter(\\(x) -> x > 0, xs)
fn total(xs : List(Int)) = foldl(\\(a, b) -> a + b, 0, xs)

fn main() =
  let xs = replicate({size}, 2)
  println(total({operation}))
"""
    expected = f"{(3 if operation == 'transform(xs)' else 2) * size}\n"
    if shared:
        source += "  println(total(xs))\n"
        expected += f"{2 * size}\n"
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        (cwd / "Input.pr").write_text(source)
        _, _, cost = sample(frontend, image, cwd, 2, False, expected.encode())
        result = run(["./program"], cwd, PRISM_REUSE_STATS="1", PRISM_CHECK_LEAKS="1")
        hits = re.search(rb"prism: (\d+) cells reused", result.stderr)
        if not hits or b"0 cells leaked" not in result.stderr or result.stdout != expected.encode():
            raise ValueError((result.stdout, result.stderr))
        print(operation, "shared" if shared else "unique", cost["cells"], "cells,", int(hits[1]), "reused")
        return cost["cells"], int(hits[1])


def check_render(frontend, image):
    # Repeated concatenation copies bytes. Keep the probe bounded even
    # when the caller requests a million-element list traversal.
    size = 1000
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        (cwd / "Input.pr").write_text(
            "import Data.List (replicate)\n"
            f"fn main() = println(show(replicate({size}, 3)))\n")
        expected = (str([3] * size) + "\n").encode()
        _, _, cost = sample(frontend, image, cwd, 2, False, expected)
        # One input link and at most one pending piece per element,
        # plus the two list terminators.
        if cost["cells"] > 2 * size + 2:
            raise ValueError(f"unexpected rendering frames: {cost['cells']} cells")


def check(frontend, image, size):
    check_render(frontend, image)
    baseline, initial = probe(frontend, image, size, "xs")
    for operation in ("transform(xs)", "retain(xs)"):
        cells, hits = probe(frontend, image, size, operation)
        # A single terminator is allowed. Both the forward pass and the
        # private reversal must consume existing links on a unique input.
        if cells > baseline + 1 or hits < initial + 2 * size:
            raise ValueError(f"missing unique spine reuse in {operation}")
        shared, _ = probe(frontend, image, size, operation, True)
        if shared < baseline + size:
            raise ValueError(f"shared input reused in {operation}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontend", type=Path)
    parser.add_argument("image", type=Path)
    parser.add_argument("--size", type=int, default=1000)
    args = parser.parse_args()
    check(args.frontend.resolve(), args.image.resolve(), args.size)
