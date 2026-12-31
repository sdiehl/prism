"""Replay a finite, sealed proposal batch on two frontend workers."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from textwrap import indent
from time import monotonic_ns, sleep

from project import HERE, SUBJECT, digest
from rebuild import tree_digest

PRELUDE = """import Data.List (concat_map, reverse)
type VTy = VInt | VBool
type Expr = EVar(String) | Group
type Sp = Sp { node: Expr }
type Term = Term { expr: Sp, ty: VTy, children: List(Term) }

effect Ask
  ask(Int) : Unit

"""
TEST = """
fn witness() =
  let left = Term(Sp(EVar("x")), VInt, [])
  let right = Term(Sp(EVar("x")), VBool, [])
  let tree = Term(Sp(Group), VBool, [left, right])
  match first_use("x", tree) of
    Some(VInt) => 42
    _ => 0

fn main() =
  println(witness())
"""
ORDER = ("backwards", "original", "first")


def source(base, proposal, depth):
    source = (base / "g1" / SUBJECT).read_text()
    ref = source[
        source.index("pub fn occurrences") : source.index("-- The variables a local")
    ]
    first = (HERE / "first.pr.in").read_text() + "\n"
    if proposal == "original":
        first = ref + """fn first_use(key : String, e : Term) : Option(VTy) =
  match occurrences(key, e) of
    [] => None
    t :: _ => Some(t)
"""
    elif proposal == "backwards":
        first = first.replace("key, e.children", "key, reverse(e.children)")
    elif proposal != "first":
        raise ValueError(proposal)
    body = "println(1)"
    for i in range(depth):
        body = (
            f"handle ask({i}) with\n  ask(n{i}) resume k{i} =>\n"
            f"    let first{i} = n{i}\n    let x{i} =\n"
            + indent(body, "      ")
            + f"\n    k{i}(x{i})\n  return r => r"
        )
    return PRELUDE + first + TEST + indent(body, "  ") + "\n"


def run(base, gen, src, action):
    env = dict(
        PATH=os.environ["PATH"],
        HOME=str(src.parent),
        LC_ALL="C",
        TZ="UTC",
        PRISM_CHECK_LEAKS="1",
        PRISM_ALLOC_STATS="1",
    )
    cmd = [base / gen / "front", action, "--lib", base / "installed/lib", src]
    start = monotonic_ns()
    p = subprocess.run(cmd, cwd=src.parent, env=env, capture_output=True, timeout=90)
    ns = monotonic_ns() - start
    stats = p.stderr.decode()
    if (
        p.returncode
        or "prism: 0 cells leaked" not in stats.splitlines()
        or not p.stdout
    ):
        raise ValueError((cmd, stats[-800:]))
    if overlap := busy_builds():
        raise InterruptedError(overlap)
    diagnostic = [s for s in stats.splitlines() if not s.startswith("prism: ")]
    return dict(
        ns=ns,
        cells=int(re.search(r"(\d+) cells allocated", stats)[1]),
        bytes=int(re.search(r"(\d+) cell bytes allocated", stats)[1]),
        digest=hashlib.sha256(p.stdout).hexdigest(),
        diagnostic=hashlib.sha256("\n".join(diagnostic).encode()).hexdigest(),
        output=p.stdout.decode().strip() if action == "observe" else None,
    )


def create(base, proposal, depth):
    folder = base / "batch" / proposal / str(depth)
    folder.mkdir(exist_ok=True, parents=True)
    path = folder / "Main.pr"
    path.write_text(source(base, proposal, depth))
    return path


def key(pins, src):
    return hashlib.sha256(
        json.dumps([pins, digest(src)], sort_keys=True).encode()
    ).hexdigest()


def trial(base, gen, proposal, depth, pins, prior):
    path = create(base, proposal, depth)
    address = key(pins, path)
    if address in prior:
        return dict(
            proposal=proposal, depth=depth, key=address, verdict="refuted", reuse=True
        )
    observed = run(base, gen, path, "observe")
    good = "output: [42, 1]\nresult: ()"
    bad = "output: [0, 1]\nresult: ()"
    if observed["output"] != (bad if proposal == "backwards" else good):
        raise ValueError((proposal, gen, observed))
    return dict(
        proposal=proposal,
        depth=depth,
        key=address,
        source=digest(path),
        verdict="tested" if observed["output"] == good else "refuted",
        reuse=False,
        **observed,
    )


def search(base, gen, budget, prior):
    start = monotonic_ns()
    pins = [
        digest(base / gen / "front"),
        tree_digest(base / "installed/lib"),
        digest(Path(__file__)),
        digest(base / "budget.json"),
    ]
    rows = []
    for proposal in ORDER[: budget["max_candidates"]]:
        for depth in budget["training"]:
            row = trial(base, gen, proposal, depth, pins, prior)
            rows.append(row)
            if row["verdict"] == "refuted":
                break
    return dict(rows=rows, ns=monotonic_ns() - start)


def busy_builds():
    # A separate compiler build invalidates short wall-time comparisons.
    ps = subprocess.check_output(["ps", "-A", "-o", "pcpu=,args="], text=True)
    busy = []
    for line in ps.splitlines():
        cpu, cmd = line.split(None, 1)
        name = Path(cmd.split()[0]).name
        if float(cpu) >= 10 and (
            " machine --opt " in cmd
            or " machine-save --opt " in cmd
            or re.fullmatch(
                r"clang(-[0-9]+)?|compiler|prism|front(end)?|observed|lean|ld|rustc|zig|cargo",
                name,
            )
        ):
            busy.append(name)
    return busy


def quiet(base, f, *args):
    while True:
        while busy_builds():
            sleep(5)
        start = monotonic_ns()
        try:
            return f(base, *args)
        except InterruptedError as exc:
            with (base / "excluded.jsonl").open("a") as log:
                print(
                    json.dumps(
                        dict(
                            name=f.__name__, ns=monotonic_ns() - start, overlap=str(exc)
                        )
                    ),
                    file=log,
                )


def training(base, budget):
    if set(budget["training"]) & set(budget["held"]):
        raise ValueError("held inputs in search")
    records = []
    saved = set()
    for i in range(budget["rounds"]):
        order = ["g0", "g1", "saved"]
        for mode in order[i:] + order[:i]:
            gen = "g0" if mode == "g0" else "g1"
            sample = quiet(
                base, search, gen, budget, saved if mode == "saved" else set()
            )
            if mode == "g1":
                saved.update(
                    row["key"] for row in sample["rows"] if row["verdict"] == "refuted"
                )
            if sum(row["reuse"] for row in sample["rows"]) != int(mode == "saved"):
                raise ValueError("wrong number of saved findings")
            records.append(dict(mode=mode, **sample))
        samples = {r["mode"]: r["rows"] for r in records[-3:]}
        for a, b in zip(samples["g0"], samples["g1"], strict=True):
            if any(a[k] != b[k] for k in ("source", "digest", "diagnostic", "verdict")):
                raise ValueError((a, b))
    return records


def prove():
    start = monotonic_ns()
    laws = HERE / "Laws.lean"
    proc = subprocess.run(
        ["lean", laws],
        cwd=HERE.parents[2] / "models",
        check=True,
        text=True,
        capture_output=True,
        timeout=60,
    )
    text = proc.stdout.strip()
    axioms = set(re.findall(r"\b[\w.]+", " ".join(re.findall(r"\[([^]]+)\]", text))))
    if (
        axioms - {"propext", "Quot.sound"}
        or "sorry" in text
        or not all(k in text for k in ("tailLet", "firstWitness"))
    ):
        raise ValueError(text)
    return dict(ns=monotonic_ns() - start, digest=digest(laws), audit=text)


if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve()
    budget = json.loads((base / "budget.json").read_text())
    report = dict(budget=budget, search=training(base, budget), proof=prove())
    (base / "training.json").write_text(json.dumps(report, indent=2) + "\n")
