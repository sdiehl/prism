"""Check pass outputs with the Rust verifier, native backend and execution oracle."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

TESTS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(TESTS.parent / "scripts"), str(TESTS / "differential")]
from build import COMPILER, FRONT, ROOT, RUST, build
import core
import native

BRIDGE = RUST / "target/release/examples/core-native"

STAGES = ("input", "simplify", "specialize", "inline", "beta", "cleanup", "share")
CASES = Path(__file__).parent / "cases"


def examples(folder, suite):
    paths = sorted(CASES.glob("*.pr"))
    # Exercise repeated local contractions between two observable operands.
    deep = folder / "DeepRewrite.pr"
    steps = 256
    deep.write_text("fn mark(n : Int) =\n  println(n)\n  n\n\n"
                    "fn main() =\n  let first = mark(1)\n  let x0 = 0\n"
                    + "".join(f"  let x{i+1} = x{i} + 1\n" for i in range(steps))
                    + f"  println(first + x{steps} + mark(2))\n")
    paths.append(deep)
    names = core.CASES if suite else ["Identity", "Map", "Poly", "Ask", "Cell", "Cleanup"]
    paths.extend(core.fixture(n) for n in names)
    if suite:
        paths.extend(core.effect_modules(folder))
        paths.extend(ROOT / "fixtures/link" / f"{n}.pr" for n in core.LINKED)
        paths.extend(c.path for c in native.order_cases(folder))
    return paths


def bodies(doc):
    return {f["tokens"][0]: f["tokens"] for f in json.loads(doc)["functions"]}


def engagement(path, docs):
    before = bodies(docs["input"])
    after = bodies(docs["share"])
    if path.name == "DeepRewrite.pr":
        simplified = bodies(docs["simplify"])["main"]
        assert before["main"].count("Add") > 200
        assert simplified.count("Add") == 2 and simplified.count("mark") == 2
    if path.parent == CASES:
        main = after["main"]
        if path.stem == "CaseJoin":
            assert "Case" in before["choose"]
            assert not {"Case", "Ctor"}.intersection(bodies(docs["simplify"])["choose"])
        if path.stem == "SwitchJoin":
            first = bodies(docs["simplify"])
            assert before["flip"].count("Case") == 2 and first["flip"].count("Case") == 1
            assert "Mul" in before["main"] and "Mul" not in first["main"]
            assert first["main"].count("observe") == 1
        if path.stem == "ShareBox":
            assert before["twice"].count("Case") == 2
            assert not {"Case", "Ctor"}.intersection(after["twice"])
        if path.stem == "InlineBudget":
            assert bodies(docs["specialize"])["main"].count("gated") == 2
            assert bodies(docs["inline"])["main"].count("gated") == 1
        if path.stem == "Refine":
            assert before["select_path"].count("If") == 3
            assert after["select_path"].count("If") == 1 and "Prim" not in after["select_path"]
        if path.stem == "Commuted":
            original = bodies(docs["cleanup"])["pair"]
            assert original.count("Add") == 3 and after["pair"].count("Add") == 2
            assert original.count("Sub") == after["pair"].count("Sub") == 3
        if path.stem == "DirectLiteral":
            simplified = bodies(docs["simplify"])["main"]
            assert {"Call", "answer", "Add"}.issubset(before["main"])
            assert "Call" not in simplified and "Add" not in simplified and 42 in simplified
        if path.stem == "Literals":
            ops = {"Div", "Rem", "ByteAt", "ByteLen"}
            assert ops.issubset(before["main"])
            simplified = bodies(docs["simplify"])["main"]
            assert ops.isdisjoint(simplified)
            assert -2 in simplified and 187 in simplified and simplified.count(-1) == 2
        if path.stem == "Arithmetic":
            assert "Prim" in before["main"] and "Prim" not in main and "If" not in main
        if path.stem == "Callback":
            assert "Call" in before["main"] and "App" in bodies(docs["inline"])["main"]
            assert not {"Call", "App", "Lam"}.intersection(main)
        if path.stem == "Construct":
            assert "Case" in before["main"] and "Case" not in main
        if path.stem == "Dictionary":
            specialized = bodies(docs["specialize"])
            worker, = [name for name in specialized.keys() - before.keys()
                       if specialized[name][3:5] == ["Thunk", "Function"]
                       and specialized[name][5] > 0]
            assert worker in specialized["main"] and worker in main
        if path.stem == "Sharing":
            assert bodies(docs["cleanup"])["twice"].count("Add") == 2
            assert after["twice"].count("Add") == 1
        if path.stem == "Shadow":
            assert after["step"].count("Add") == 3
        if path.stem == "Boundary":
            assert main.count("Prim") == 2
    if path == core.fixture("Identity"):
        specialized = bodies(docs["specialize"])
        workers = specialized.keys() - before.keys()
        assert len(workers) == 2 and workers <= set(specialized["main"])
        assert "Call" not in after["main"]
    if path == core.fixture("Map"):
        specialized = bodies(docs["specialize"])
        worker, = specialized.keys() - before.keys()
        assert worker in specialized[worker] and worker in specialized["main"]
    if path == core.fixture("Poly"):
        assert bodies(docs["specialize"]).keys() - before.keys()


def observe(exe, folder):
    env = {"HOME": str(folder), "PATH": "", "PRISM_CHECK_LEAKS": "1",
           "PRISM_ALLOC_STATS": "1", "PRISM_RC_STATS": "1"}
    r = subprocess.run([exe], cwd=folder, input=b"", env=env, capture_output=True, timeout=10)
    stats = {}
    for line in r.stderr.splitlines():
        match = re.fullmatch(rb"prism: (\d+) (.+)", line)
        if not match:
            raise RuntimeError(f"unexpected stderr {line!r}")
        stats[match[2]] = int(match[1])
    if r.returncode or stats.get(b"cells leaked") != 0:
        raise RuntimeError(f"exit {r.returncode}, stats {stats}")
    return r.stdout, stats[b"cells allocated"], stats[b"rc increments on cells"]


def instructions(exe, folder, expected):
    result = subprocess.run(["/usr/bin/time", "-l", exe], cwd=folder, input=b"",
                            env={"PATH": "", "HOME": str(folder)}, capture_output=True,
                            timeout=10, check=True)
    count = re.search(rb"(\d+)\s+instructions retired", result.stderr)
    if not count or result.stdout != expected:
        raise RuntimeError("invalid instruction sample")
    return int(count[1])


def exercise(path, every, measure):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        clean = {"PATH": str(work), "HOME": str(work)}
        command = [FRONT, "trace", "--lib", RUST / "lib", path]
        start = monotonic()
        raw = native.invoke("trace", command, work, env=clean)
        elapsed = monotonic() - start
        docs = dict(zip(STAGES, raw.splitlines(), strict=True))
        engagement(path, docs)
        if every and raw != native.invoke("repeat", command, work, env=clean):
            raise RuntimeError("nondeterministic pass output")
        ref = work / "reference"
        native.invoke("Rust", [COMPILER, path, "-o", ref], work)
        expected = native.invoke("Rust run", [ref], work, env=clean, program=True)
        costs = []
        for stage in STAGES if every else ("input", "share"):
            exe = work / stage
            start = monotonic()
            native.invoke(stage, [BRIDGE, exe], work, docs[stage])
            build_ms = round((monotonic() - start) * 1000)
            out, cells, rc = observe(exe, work)
            if out != expected:
                raise RuntimeError(f"{stage} expected {expected!r}, got {out!r}")
            count = instructions(exe, work, expected) if measure and sys.platform == "darwin" else None
            costs.append((cells, rc, build_ms, count))
        if measure:
            for label, cost in zip(STAGES if every else ("input", "share"), costs):
                print(f"{path.name} {label}: {cost[2]}ms bridge, {cost[0]} cells, "
                      f"{cost[1]} retains, {cost[3]} instructions", flush=True)
        return (f"{path.name}  trace {elapsed:.2f}s  "
                f"cells {costs[0][0]} -> {costs[-1][0]}  RC {costs[0][1]} -> {costs[-1][1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="refresh the snapshot first")
    parser.add_argument("--suite", action="store_true", help="include the native fixture suite")
    parser.add_argument("--each", action="store_true", help="check all stages and determinism")
    parser.add_argument("--measure", action="store_true", help="report per-stage costs")
    parser.add_argument("-j", type=int, default=native.WORKERS)
    parser.add_argument("sources", nargs="*", type=Path)
    args = parser.parse_args()
    if args.build:
        build()
    if not FRONT.is_file() or not BRIDGE.is_file():
        parser.error("run just build core-backend first")
    if not __debug__:
        parser.error("assertions must be enabled")

    def check(path):
        try:
            return True, exercise(path, args.each, args.measure)
        except (AssertionError, RuntimeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            return False, f"{path} {exc!r}"

    with TemporaryDirectory() as tmp, ThreadPoolExecutor(args.j) as pool:
        paths = [p.resolve() for p in args.sources] or examples(Path(tmp), args.suite)
        passed = 0
        for ok, line in pool.map(check, paths):
            print("PASS" if ok else "FAIL", line, flush=True)
            passed += ok
        print(f"{passed}/{len(paths)} programs matched")
        if passed != len(paths):
            raise SystemExit(1)


if __name__ == "__main__":
    main()
