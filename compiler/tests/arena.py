"""Check the arena contract across lowering, ownership and runtime execution.

Every compiler fill consumes one fresh bump of exactly its field count.
Suspending scopes stay on the heap. Every region closes once in stack order,
including abandoned actions. Whether promotion ran or was elided, the returned
graph must be independent of the closing region before its storage is freed.
The runtime checks that last condition with PRISM_VERIFY_ARENAS.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
PERF = ROOT / "tests/cases/perf"
TIER = ROOT / "tests/fixtures/tier_cross"
LOCAL = ROOT / "compiler/fixtures/arena"
ENV = dict(os.environ, PRISM_VERIFY_ARENAS="1", PRISM_CHECK_LEAKS="1", PRISM_PROMOTE_STATS="1", PRISM_ALLOC_STATS="1")
# Source, size, output, activations, minimum promoted cells.
CASES = [
    (PERF / "arena_region_fill.pr", 32, "528", 1, 0),
    (PERF / "arena_region_fill.pr", 10000, "50005000", 1, 0),
    (PERF / "arena_promote_linear.pr", 128, "8256", 1, 128),
    (PERF / "arena_promote_shared.pr", 32, "32", 1, 32),
    (PERF / "arena_promote_ordinary.pr", 32, "33", 1, 1),
    (PERF / "arena_region_loop.pr", 8, "16640", 8, 0),
    (PERF / "arena_shared_builder.pr", 0, "10\n1000", 1, 0),
    (ROOT / "examples/fixtures/compiler/arena_closure.pr", 0, "55", 1, 0),
    (ROOT / "tests/cases/run/arena_mixed.pr", 0, "79", 2, 5),
    (TIER / "arena_throw.pr", 0, "7\n9", 2, 0),
    (TIER / "arena_resume.pr", 0, "7", 0, 0),
    (TIER / "arena_scratch.pr", 0, "128\n3", 2, 0),
    (LOCAL / "Buffers.pr", 0, "2\nsaved", 2, 2),
    (LOCAL / "Tuple.pr", 0, "2", 1, 1),
    (LOCAL / "Release.pr", 0, "1", 1, 1),
    (LOCAL / "Nested.pr", 0, "3", 2, 1),
    (LOCAL / "Outside.pr", 0, "1000", 1, 0),
    (LOCAL / "Mixed.pr", 0, "10", 1, 11),
]


def observe(prism, work, source, size, flags):
    program = work / "program"
    entry = work / "Main.pr"
    entry.write_text(source.read_text().replace("__N__", str(size)))
    subprocess.run([prism, *flags, entry, "--backend-opt", "0", "-o", program],
                   cwd=work, check=True, timeout=120, stdout=subprocess.DEVNULL)
    run = subprocess.run([program], cwd=work, env=ENV, capture_output=True,
                         text=True, timeout=30, check=True)
    stats = {key: int(n) for n, key in re.findall(r"^prism: (\d+) (.*)$", run.stderr, re.M)}
    return run.stdout, stats


def check(prism, work, flags, reference=False):
    costs = []
    optimized = flags[flags.index("--opt") + 1] == "2"
    for source, size, expected, regions, promoted in CASES:
        if reference and source.parent == LOCAL:
            continue
        name = source.stem
        out, stats = observe(prism, work, source, size, flags)
        print(*flags, name, size, stats["cells allocated"], stats.get("cells bumped", "-"),
              stats["cells promoted"], stats["promotion walks skipped"], flush=True)
        if (out != expected + "\n" or stats["cells leaked"] or stats["regions entered"] != regions
                or stats["regions exited"] != regions or stats["cells promoted"] < promoted):
            raise RuntimeError((name, out, stats))
        # At O0 the installer still takes an opaque callback. Only its
        # scalar result is known without looking through the call.
        if name in ("Outside", "Mixed") and stats["cells bumped"] != 11:
            raise RuntimeError((name, stats))
        if name == "arena_region_fill" or (name == "Outside" and optimized):
            if (stats["promotion walks skipped"] != 1 or stats["promotion nodes visited"]
                    or stats["promotion edges visited"] or stats["cells promoted"]):
                raise RuntimeError((name, stats))
        # The abandoned scope runs cleanup. The next one returns the integer 9.
        if not reference and name == "arena_throw" and stats["promotion walks skipped"] != 1:
            raise RuntimeError((name, stats))
        if not reference and name in ("Mixed", "Release", "arena_promote_shared"):
            if stats["promotion walks skipped"]:
                raise RuntimeError((name, stats))
        if name == "arena_region_fill":
            costs.append(stats["cells allocated"])
            if stats["cells promoted"] or not reference and stats["cells bumped"] < size:
                raise RuntimeError((name, stats))
        if name == "Buffers" and optimized and stats["scratch buffers"] != 1:
            raise RuntimeError((name, stats))
        if name == "arena_closure" and not reference and stats["cells bumped"] < 10:
            raise RuntimeError((name, stats))
        if name == "arena_promote_shared" and stats["promotion copies shared"] < size:
            raise RuntimeError((name, stats))
        if name.startswith("arena_promote_") and stats["promotion nodes visited"] > 4 * size:
            raise RuntimeError((name, stats))
        # Only scratch's Nil is exclusive. Both calls to build share one heap entry.
        if not reference and name == "arena_shared_builder" and stats["cells bumped"] != 1:
            raise RuntimeError((name, stats))
        if not reference and name in ("arena_resume", "arena_throw"):
            if stats["cells bumped"]:
                raise RuntimeError((name, stats))
    # The general driver can allocate packets per iteration even when every
    # list node is a bump. Check the two costs independently.
    if "--general" not in flags and costs[1] > costs[0] + 4:
        raise RuntimeError(("heap allocation grew with region size", costs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path)
    parser.add_argument("--reference", action="store_true", help="use the archived v39 CLI")
    parser.add_argument("--backend", default="llvm", choices=("llvm", "native", "native-stack"))
    parser.add_argument("--general", action="store_true")
    parser.add_argument("--opt", default="2", choices=("0", "1", "2"))
    opts = parser.parse_args()
    args = [] if opts.reference else ["build", "--backend", opts.backend]
    args.extend(["--opt", opts.opt])
    if opts.general:
        args.append("--general")
    with TemporaryDirectory() as directory:
        check(opts.prism.resolve(), Path(directory), args, opts.reference)
