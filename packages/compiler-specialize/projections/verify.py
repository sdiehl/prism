"""End-to-end qualification with the generated compiler and residual parsers isolated."""

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PROOFS = REPO / "models" / "Projections"


def build(work, source, out, *flags):
    subprocess.run(
        [prism, "build", source, "-o", out, *flags], check=True, cwd=work, timeout=120
    )


def run(bin, *args, bad=None):
    p = subprocess.run(
        [bin, *args],
        capture_output=True,
        text=True,
        timeout=30,
        env=dict(os.environ, PRISM_CHECK_LEAKS="1"),
    )
    if bad:
        assert p.returncode == 2 and bad in p.stdout, (
            p.returncode,
            p.stdout[:200],
            p.stderr,
        )
    else:
        assert p.returncode == 0 and p.stderr.strip() == "prism: 0 cells leaked", (
            p.returncode,
            p.stdout[:200],
            p.stderr,
        )
    return p.stdout


def accepts(s):
    def good(v):
        return type(v) is int or isinstance(v, list) and all(map(good, v))

    try:
        return good(json.loads(s))
    except ValueError:
        return False


def balanced(s):
    depth = 0
    for c in s:
        depth += 1 if c == "(" else -1
        if depth < 0:
            return False
    return depth == 0


def cases():
    rng = random.Random(420)

    def datum(n):
        if not n or rng.random() < 0.52:
            return rng.randrange(-100, 101)
        return [datum(n - 1) for _ in range(rng.randrange(4))]

    seq = [
        "",
        "0",
        "1",
        "-0",
        "000",
        "+1",
        "1.25",
        "[1,]",
        "[,3]",
        "[[]]",
        " [ -2,\n [4] ] ",
        "9" * 96,
        "[" * 48 + "]" * 48,
        "x",
        "false",
        "null",
        "{}",
        "[true]",
        "1e9",
        "--4",
        "  ",
        "[12 34]",
    ]
    while len(seq) < 240:
        s = json.dumps(datum(4))
        if len(s) > 92:
            continue
        i = rng.randrange(len(s))
        seq.extend([s, s[:i] + rng.choice("[],0-x \n") + s[i + 1 :]])
    return seq


def qualify_parser(tmp):
    report = {}
    oracle = tmp / "oracle"
    build(root, "Oracle.pr", oracle, "-O2")
    # The generating executable cannot import the mixer, the BTA or the tree machine.
    stage = tmp / "stage"
    stage.mkdir()
    for stem in ("Generated", "Tree", "Guest", "Read", "Emit", "Input", "Rules"):
        shutil.copy(root / (stem + ".pr"), stage)
    gen = tmp / "generate"
    build(stage, "Emit.pr", gen, "-O2")
    run(gen, "bad", bad="unknown function")
    run(gen, "source", "x pair", bad="need two")
    run(gen, "source", "x 0 call " * 49 + "x", bad="rule too large")
    box = tmp / "isolated"
    box.mkdir()
    for dep in ("Tree.pr", "Input.pr"):
        shutil.copy(root / dep, box)
    trials = {
        "json": cases(),
        "parens": [
            "".join(s) for k in range(9) for s in itertools.product("()", repeat=k)
        ],
        "mirror": [],
        "source": ["", "a", "aa", "ab", "b", "ba", "aabb", "abab"],
    }
    for name, samples in trials.items():
        # A new, externally supplied two-function grammar for the word "ab".
        args = (
            [name]
            if name != "source"
            else ["source", "tl 1 call -1 97 peek", "tl -1 98 peek"]
        )
        source = run(gen, *args)
        assert source == run(gen, *args)
        assert not any(
            s in source
            for s in ("compile_tree", "evaluate", "Guest", "Rules", "Machine")
        )
        (box / "Main.pr").write_text(source)
        (root / (name + ".pr.txt")).write_text(source)
        expected = None if name == "source" else run(oracle, name, *samples)
        if name == "mirror":
            assert (
                expected.strip()
                == "Tree.P(Tree.P(Tree.N(4), Tree.N(3)), Tree.P(Tree.N(2), Tree.N(1)))"
            )
        for backend, level, general in itertools.product(
            ["llvm", "native"], ["-O0", "-O2"], [False, True]
        ):
            flags = ["--backend", backend, level] + (["--general"] if general else [])
            build(box, "Main.pr", tmp / "target", *flags)
            out = run(tmp / "target", *samples)
            if expected is not None:
                assert out == expected, (name, flags)
            if samples:
                labels = {
                    "json": accepts,
                    "parens": balanced,
                    "source": lambda s: s == "ab",
                }
                got = [s == "Tree.N(0)" for s in out.splitlines()]
                assert len(got) == len(samples)
                for s, ok in zip(samples, got):
                    assert labels[name](s) == ok, (s, name, flags)
        report[name] = max(1, len(samples)) * 8
        print(name, report[name], flush=True)
    # Exercise the leaf sentinel and nested head cases of the direct-match rewrite.
    (box / "Main.pr").write_text(run(gen, "source", "1 2 -1 peek"))
    build(box, "Main.pr", tmp / "sentinel")
    assert run(tmp / "sentinel", "", "a").splitlines() == ["Tree.N(1)", "Tree.N(2)"]
    (box / "Main.pr").write_text(run(gen, "loop"))
    run(oracle, "loop", "x", bad="call limit")
    for backend in ("llvm", "native"):
        build(box, "Main.pr", tmp / "loop", "--backend", backend)
        run(tmp / "loop", "x", bad="call limit")
    return report


def formulas():
    r = random.Random(43)

    def form(depth):
        if depth == 0 or r.random() < 0.23:
            k = r.choice([0, 1, 5])
            return (k, r.randrange(2) if k == 5 else 0, 0)
        op = r.choice((2, 3, 4))
        return (op, form(depth - 1), 0 if op == 2 else form(depth - 1))

    fs = []
    while len(fs) < 64:
        term = form(4)
        if term not in fs:
            fs.append(term)
    return fs


def encode(t):
    if isinstance(t, int):
        return str(t)
    return " ".join(map(encode, t)) + " . ."


def truth(t, x, y):
    k, u, v = t
    if k == 0:
        return x
    if k == 1:
        return y
    if k == 5:
        return u
    if k == 2:
        return 1 - truth(u, x, y)
    if k == 3:
        return truth(u, x, y) and truth(v, x, y)
    if k == 4:
        return truth(u, x, y) or truth(v, x, y)
    raise ValueError(k)


def qualify_logic(tmp, raw):
    stage = tmp / "bool"
    stage.mkdir()
    for stem in ["Tree", "Logic", "Wire"]:
        shutil.copy(root / (stem + ".pr"), stage)
    shutil.copy(root / "BoolCode.pr", stage / "Generated.pr")
    binary = stage / "compiler"
    build(stage, "Logic.pr", binary, "-O2")
    fs = formulas()
    encoded = list(map(encode, fs))
    reference = tmp / "reference"
    build(root, "Direct.pr", reference, "-O2")
    lines = run(reference, raw, *encoded).splitlines()
    assert run(binary, "tree", *encoded).splitlines() == lines[::2]
    pairs = list(itertools.product(range(2), repeat=2))
    tables = [[truth(t, x, y) for x, y in pairs] for t in fs]
    assert [
        [int(s) for s in re.findall(r"Tree.N\(([01])\)", line)] for line in lines[1::2]
    ] == tables
    funcs = run(binary, "emit", *encoded)
    body = "fn main() =\n  let [a,b] = args() else exit(2)\n  let Some(x) = parse_int(a) else exit(2)\n  let Some(y) = parse_int(b) else exit(2)\n"
    body += "".join(f"  println(f_{i}(x,y))\n" for i in range(len(fs)))
    (root / "formulas.pr.txt").write_text(funcs + body)
    (stage / "Results.pr").write_text(funcs + body)
    for backend, level, gen in itertools.product(
        ["llvm", "native"], ["-O0", "-O2"], [False, True]
    ):
        build(
            stage,
            "Results.pr",
            stage / "res",
            "--backend",
            backend,
            level,
            *(["--general"] if gen else []),
        )
        for j, (x, y) in enumerate(pairs):
            assert list(map(int, run(stage / "res", str(x), str(y)).splitlines())) == [
                t[j] for t in tables
            ]
    print("logic", len(fs) * 32, flush=True)
    return len(fs) * 32


def trial(tmp, full_proof):
    third = tmp / "third"
    build(root, "Third.pr", third, "-O2")
    gen_source = run(third)
    assert run(third) == gen_source
    (root / "Gen.pr").write_text(gen_source)
    # Freeze and compile the generator before the interpreter exporter even builds.
    stage = tmp / "cogen"
    stage.mkdir()
    for stem in ["Gen", "Tree", "Wire", "Render", "Generate"]:
        shutil.copy(root / (stem + ".pr"), stage)
    exe = stage / "generator"
    build(stage, "Generate.pr", exe, "-O2", "--backend-opt", "2")
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    before = digest(exe)
    exporter = tmp / "exporter"
    build(root, "Export.pr", exporter, "-O2")
    trees = {
        lang: run(exporter, lang, "tree").strip() for lang in ["parser", "logic", "mix"]
    }
    receipt = run(third, "receipt")
    self_proof = (
        (PROOFS / "Base.lean.in").read_text()
        + receipt
        + (PROOFS / "Proof.lean.in").read_text()
    )
    (root / "SelfApplication.lean").write_text(self_proof)
    for lang, interp, comp in [
        ("parser", "interpreter", "compiler"),
        ("logic", "booleanInterpreter", "booleanCompiler"),
        ("mix", "", ""),
    ]:
        raw = trees[lang]
        assert run(exe, "tree", raw) == run(exporter, lang, "second")
        module = run(exe, "emit", raw)
        assert module == run(exe, "emit", raw)
        (root / (lang + ".tree")).write_text(raw + "\n")
        if lang == "mix":
            assert module == gen_source
            (stage / "Gen.pr").write_text(module)
            exe.rename(stage / "original")
            build(stage, "Generate.pr", exe, "-O2", "--backend-opt", "2")
            assert digest(exe) == before
        else:
            (root / ("Generated.pr" if lang == "parser" else "BoolCode.pr")).write_text(
                module
            )
            receipt += "def " + interp + " : V := " + run(exporter, lang, "receipt")
            receipt += "def " + comp + " : V := " + run(exe, "receipt", raw)
    print("generator fixed point", before, flush=True)
    assert (root / "Generated.pr").read_text() != (root / "BoolCode.pr").read_text()
    full = (
        (PROOFS / "Base.lean.in").read_text()
        + receipt
        + (PROOFS / "Correctness.lean.in").read_text()
    )
    (root / "Projection.lean").write_text(full)
    assert not any(x in full + self_proof for x in ("sorry", "native_decide", "admit"))
    subprocess.run(["lean", "Projection.lean"], cwd=root, check=True, timeout=180)
    if full_proof:
        subprocess.run(
            ["lean", "SelfApplication.lean"], cwd=root, check=True, timeout=1200
        )
    results = {"logic": qualify_logic(tmp, trees["logic"])}
    results.update(qualify_parser(tmp))
    print(sum(results.values()), "observations", flush=True)
    (root / "results.json").write_text(
        json.dumps(dict(sha256=before, trials=results), indent=2) + "\n"
    )


def time_case(exe, language, mode, n, stats=False):
    env = os.environ.copy()
    if stats:
        env.update(PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1")
    proc = subprocess.run(
        [exe, mode, language, str(n)],
        text=True,
        capture_output=True,
        env=env,
        check=True,
        timeout=90,
    )
    if stats:
        assert "0 cells leaked" in proc.stderr
        return [
            int(re.search("prism: ([0-9]+) " + s, proc.stderr)[1])
            for s in ("cells allocated", "cell bytes allocated")
        ]
    return int(proc.stdout) / n


def bench(tmp):
    build(root, "Baseline.pr", tmp / "base", "-O2")
    (root / "Generic.pr").write_text(run(tmp / "base"))
    exe = tmp / "measure"
    build(root, "Measure.pr", exe, "-O2", "--backend-opt", "2")
    rows = {}
    for lang in ["parser", "logic"]:
        source = (root / (lang + ".tree")).read_text().strip()
        data = {}
        modes = ["direct", "generic", "generator"]
        for mode in modes:
            time_case(exe, source, mode, 3)
            a, b = (time_case(exe, source, mode, n, True) for n in (0, 8))
            data[mode] = dict(ns=[], cells_bytes=[(y - x) / 8 for x, y in zip(a, b)])
        for i in range(7):
            for mode in modes[:: (-1) ** i]:
                data[mode]["ns"].append(
                    time_case(
                        exe,
                        source,
                        mode,
                        dict(direct=16, generic=200, generator=2000)[mode],
                    )
                )
        for mode in modes:
            data[mode]["median_ns"] = statistics.median(data[mode]["ns"])
        rows[lang] = data
        print(
            lang,
            data["generic"]["median_ns"] / data["generator"]["median_ns"],
            flush=True,
        )
    (root / "benchmark.json").write_text(json.dumps(rows, indent=2) + "\n")


def main():
    global prism, root
    if not __debug__:
        raise SystemExit("Run without -O to enable the comparison checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path)
    parser.add_argument(
        "--full",
        action="store_true",
        help="also check the initial self-application in Lean",
    )
    parser.add_argument(
        "--benchmark",
        action="store_true",
        help="measure compiler generation after validation",
    )
    parser.add_argument(
        "--out", type=Path, help="retain generated files in a new directory"
    )
    args = parser.parse_args()
    prism = args.prism.resolve(strict=True)
    if args.out and args.out.exists():
        parser.error("--out requires a new directory")
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        for source in HERE.glob("*.pr"):
            shutil.copy(source, root)
        (root / "Compiler").mkdir()
        shutil.copy(
            REPO / "packages/compiler-dataflow/src/Compiler/Dataflow.pr",
            root / "Compiler",
        )
        shutil.copy(REPO / "models/lean-toolchain", root)
        trial(root, args.full)
        if args.benchmark:
            bench(root)
        if args.out:
            shutil.copytree(root, args.out)


if __name__ == "__main__":
    main()
