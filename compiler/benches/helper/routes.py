"""Run a generated list program with pinned input, independent answers and leak checks."""

from itertools import product
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DIFF = HERE.parents[1] / "tests/differential"
sys.path.insert(0, str(DIFF))
import reduce_probe

ROUTES = list(product(("llvm", "native"), ("default", "general"), (0, 2)))
TRACES = [(4, 3), (0, 0), (1, 0), (0, 1), (9, 1), (1, 6), (-1, 2)]
BUILD_SECONDS, RUN_SECONDS, REDUCTIONS = 60, 3, 48
BASE = "fn candidate(xs : List(a), ys : List(a)) : List(a) = append(xs, ys)"


def environment(work):
    return dict(
        HOME=str(work),
        TMPDIR=str(work),
        PATH=os.environ["PATH"],
        LC_ALL="C",
        TZ="UTC",
        PRISM_COMPILER_CACHE="0",
    )


def tool(image, work, *args):
    p = subprocess.run(
        [image / "bin/prism", *args],
        cwd=work,
        env=environment(work),
        capture_output=True,
        text=True,
        timeout=BUILD_SECONDS,
    )
    if p.returncode:
        raise ValueError(p.stderr or p.stdout or "compiler refused input")
    return p.stdout


def prepare(image, work, text):
    work.mkdir()
    (work / "Main.pr").write_text(text)
    tool(image, work, "check", "Main.pr")
    core = tool(image, work, "dump", "core", "Main.pr")
    if not core.strip():
        raise ValueError("missing Core")
    rows = tool(
        image, work, "store", "snapshot", work / "store", "Main.pr"
    ).splitlines()
    report = dict(row.split("\t", 1) for row in rows[:9])
    if report["open"] != "0" or not re.fullmatch("[a-f0-9]{64}", report["root"]):
        raise ValueError("incomplete subject graph")
    return report["root"]


def compile_route(image, work, route):
    backend, mode, level = route
    exe = work / f"{backend}-{mode}-{level}"
    flags = ["--general"] if mode == "general" else []
    tool(
        image,
        work,
        "build",
        "Main.pr",
        "--backend",
        backend,
        f"-O{level}",
        "--backend-opt",
        str(level),
        *flags,
        "-o",
        exe,
    )
    return exe


def expected(trace):
    n, m = trace
    if min(n, m) < 0:
        return dict(
            status=0, stdout="inner\nouter\n", stderr="negative length\n", leaks=0
        )
    branches = "".join(f"branch {x}\n{[x]*n+[7]*m}\n" for x in (2, 1))
    return dict(status=0, stdout=branches + "inner\nouter\n3\n", stderr="", leaks=0)


def observe(exe, trace):
    with TemporaryDirectory() as tmp:
        p = subprocess.run(
            [exe],
            cwd=tmp,
            env=dict(environment(tmp), PRISM_CHECK_LEAKS="1"),
            input="%d\n%d\n" % tuple(trace),
            text=True,
            capture_output=True,
            timeout=RUN_SECONDS,
        )
    leaks = re.findall(r"^prism: (\d+) cells leaked\n", p.stderr, re.M)
    return dict(
        status=p.returncode,
        stdout=p.stdout,
        stderr=re.sub(r"^prism: \d+ cells leaked\n", "", p.stderr, flags=re.M),
        leaks=int(leaks[0]) if len(leaks) == 1 else None,
    )


def difference(want, got):
    for key in ("status", "leaks", "stderr", "stdout"):
        if got[key] == want[key]:
            continue
        if key != "stdout":
            return [key, got[key]]
        lines = got[key].splitlines()
        for i, line in enumerate(want[key].splitlines()):
            if i >= len(lines):
                return ["missing line", i]
            if lines[i] != line:
                if i in (1, 3) and line.startswith("[") and lines[i].startswith("["):
                    left, right = map(
                        lambda s: s[1:-1].split(", ") if s != "[]" else [],
                        (line, lines[i]),
                    )
                    if len(right) < len(left) and left[: len(right)] == right:
                        return ["lost suffix", i, left[len(right)]]
                return ["different line", i, line, lines[i]]
        return ["extra output", got[key]]
    return None


def reduce_failure(worker, base, exe, trace, got):
    want = expected(trace)
    reason = difference(want, got)
    if observe(exe, trace) != got or observe(base, trace) != want:
        raise ValueError("unrepeatable disagreement")
    result = dict(original=trace, reason=reason, expected=want, actual=got)
    minimal = trace
    if min(trace) >= 0 and sum(trace):

        def lengths(ids):
            n = sum(i < trace[0] for i in ids)
            return n, len(ids) - n

        def probe(ids):
            pair = lengths(ids)
            try:
                if observe(base, pair) != expected(pair):
                    return "unknown"
                return (
                    "keep"
                    if difference(expected(pair), observe(exe, pair)) == reason
                    else "drop"
                )
            except subprocess.TimeoutExpired:
                return "unknown"

        history = reduce_probe.shrink(worker, sum(trace), REDUCTIONS, probe)
        minimal = lengths(history["indices"])
        result["reduction"] = history
    actual = observe(exe, minimal)
    if (
        observe(base, minimal) != expected(minimal)
        or actual != observe(exe, minimal)
        or difference(expected(minimal), actual) != reason
    ):
        raise ValueError("lost original disagreement")
    return dict(
        result, minimal=minimal, replay_expected=expected(minimal), replay_actual=actual
    )
