"""Bound the code emitted for wide tuple matches and check their meaning.

Every program matches a tuple of three-constructor values, whose fields the
guards and results read. A model of ordered clauses in Python predicts each
result and each guard that runs, so a defect shared by all code generators is
still visible.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
HOST = ROOT / "target/standalone/bin/prism"
TAGS = "ABC"
# The patterns bind the first field, and C has none.
PATTERNS = {"A": "A(p{0})", "B": "B(p{0}, _)", "C": "C", "A | B": "A(p{0}) | B(p{0}, _)",
            "_": "w{0}"}
VALUES = {"A": "A({0})", "B": "B({0}, 0)", "C": "C"}
SEEDS = 3
WORKERS = 4
SECONDS = 300
# A family that doubles per column grows by at least 16 over these widths,
# and a quadratic one by about 4.
NARROW, WIDE = 4, 8
GROWTH = 8
# Wide enough for remainders to be shared, narrow enough to run every input.
CHECKED = 4
ROUTES = {
    "interpreter": ["exec", "interpret"],
    "llvm-raw": ["run", "--opt", "0"],
    "llvm": ["run"],
    "llvm-general": ["run", "--general"],
    "native-stack": ["run", "--backend", "native-stack"],
    "native": ["run", "--backend", "native"],
}


def row(width, tests):
    return [tests.get(i, "_") for i in range(width)]


def one_each(n):
    return [row(n, {i: "A"}) for i in range(n)]


def adjacent(n):
    return [row(n, {i: "A", i + 1: "B"}) for i in range(n - 1)]


def every_tag(n):
    return [row(n, {i: tag}) for i in range(n) for tag in TAGS[:2]]


def halves(n):
    half = n // 2
    return [row(n, {i: "A", half + i: "A"}) for i in range(half)]


def choices(n):
    return [row(n, {i: "A | B", (i + 1) % n: "C"}) for i in range(n)]


FAMILIES = {f.__name__: f for f in (one_each, adjacent, every_tag, halves, choices)}


def field(column, tag):
    return 10 * column + TAGS.index(tag)


def binds(test):
    return test in ("A", "B", "A | B")


def model(rows, guarded, values, seed):
    """Return the lines one call prints: the guards that run, then the result."""
    lines = []
    for clause, tests in enumerate(rows):
        if not all(t == "_" or v in t.split(" | ") for t, v in zip(tests, values)):
            continue
        fields = [field(i, v) for i, v in enumerate(values) if binds(tests[i])]
        if guarded:
            key = clause + seed + sum(fields)
            lines.append(f"ask {clause} {key}")
            if key % SEEDS:
                continue
        shown = (str(field(i, v)) if binds(tests[i]) else v for i, v in enumerate(values))
        return [*lines, f"{clause} {' '.join(shown)}"]
    return [*lines, "none"]


def arm(clause, tests, guarded):
    patterns = ", ".join(PATTERNS[t].format(i) for i, t in enumerate(tests))
    shown = " ".join(f"{{p{i}}}" if binds(t) else "C" if t == "C" else f"{{tag(w{i})}}"
                     for i, t in enumerate(tests))
    key = " + ".join([str(clause), "seed", *(f"p{i}" for i, t in enumerate(tests) if binds(t))])
    guard = f" if ask({clause}, {key})" if guarded else ""
    return f'    ({patterns}){guard} => "{clause} {shown}"\n'


def program(rows, guarded, main):
    names = [f"x{i}" for i in range(len(rows[0]))]
    arms = "".join(arm(i, tests, guarded) for i, tests in enumerate(rows))
    return f"""type T = A(Int) | B(Int, Int) | C

fn tag(x : T) : String =
  match x of
    A(_) => "A"
    B(_, _) => "B"
    C => "C"

fn ask(clause : Int, key : Int) : Bool ! {{IO}} =
  println("ask {{clause}} {{key}}")
  key % {SEEDS} == 0

fn choose({", ".join(f"{x} : T" for x in names)}, seed : Int) : String ! {{IO}} =
  match ({", ".join(names)}) of
{arms}    _ => "none"

fn main() =
{main}"""


def sized(rows, guarded):
    call = ", ".join("C" for _ in rows[0])
    return program(rows, guarded, f"  println(choose({call}, 0))\n")


def exhaustive(rows, guarded):
    width, seeds = len(rows[0]), range(SEEDS if guarded else 1)
    main, pad = "", "  "
    for i in range(width):
        values = ", ".join(VALUES[t].format(field(i, t)) for t in TAGS)
        main += f"{pad}for y{i} in sof([{values}]) do\n"
        pad += "  "
    call = ", ".join(f"y{i}" for i in range(width))
    main += "".join(f"{pad}println(choose({call}, {seed}))\n" for seed in seeds)
    lines = [line for values in product(TAGS, repeat=width) for seed in seeds
             for line in model(rows, guarded, values, seed)]
    return program(rows, guarded, main), "\n".join(lines) + "\n"


def launch(host, args, source, home):
    env = dict(os.environ, HOME=str(home))
    done = subprocess.run([host, *args, source], cwd=home, env=env, text=True,
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=SECONDS)
    if done.returncode:
        raise ValueError(f"{source.name}: {' '.join(args)}: {(done.stdout + done.stderr)[-400:]}")
    return done.stdout


def sizes(host, source, home):
    raw = launch(host, ["dump", "--opt", "0", "core", "--json"], source, home)
    core = launch(host, ["dump", "core", "--json"], source, home)
    return len(raw), len(core), len(launch(host, ["dump", "llvm"], source, home))


def growth(host, name, guarded, work):
    """Compare sizes above the smallest width, which leaves out fixed costs."""
    label = f"{name}{'_guarded' if guarded else ''}"
    seen = []
    for width in (2, NARROW, WIDE):
        source = work / f"{label}{width}.pr"
        source.write_text(sized(FAMILIES[name](width), guarded))
        seen.append(sizes(host, source, work))
    ratios = [(c - a) / max(1, b - a) for a, b, c in zip(*seen)]
    print(f"{label:20}" + "".join(f"{r:8.1f}" for r in ratios), *seen)
    kinds = ("raw Core", "Core", "LLVM")
    return [f"{label}: {kind} grew {r:.1f} times between widths {NARROW} and {WIDE}"
            for kind, r in zip(kinds, ratios) if r > GROWTH]


def meaning(host, name, guarded, route, work):
    label = f"{name}{'_guarded' if guarded else ''}"
    text, expected = exhaustive(FAMILIES[name](CHECKED), guarded)
    source = work / f"{label}_{route.replace('-', '_')}.pr"
    source.write_text(text)
    got = launch(host, ROUTES[route], source, work)
    if got == expected:
        return []
    pairs = zip(got.splitlines(), expected.splitlines())
    at = next((i for i, (a, b) in enumerate(pairs) if a != b), "the end")
    return [f"{label}: {route} differs from the clause model at line {at}"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path, nargs="?", default=HOST)
    host = parser.parse_args().host.resolve(strict=True)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(WORKERS) as pool:
        work = Path(tmp)
        cases = list(product(FAMILIES, (False, True)))
        print(f"{'growth':20}{'raw':>8}{'core':>8}{'llvm':>8}")
        jobs = [pool.submit(growth, host, *case, work) for case in cases]
        jobs += [pool.submit(meaning, host, *case, route, work)
                 for case in cases for route in ROUTES]
        problems = [p for job in jobs for p in job.result()]
    for problem in problems:
        print(problem, file=sys.stderr)
    print(f"{len(jobs)} match checks, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
