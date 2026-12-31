"""Bounded search and independent replay for the compiler's append helper."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import judge
import routes as r

HERE = judge.HERE
sys.path.insert(0, str(HERE.parents[1] / "tests"))
import project_offline as graph

MAX_EXTRA = 4
CONTROL = (judge.HEADER + """
  match xs of
    [] => []
    x :: rest => Cons(x, candidate(rest, ys))
""").encode()
PROPOSALS = HERE.parent / "proposals"
REDUCER = r.DIFF / "ReduceProbe.pr"


def digest(data):
    return sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def program(template, raw):
    # Keep runnable proposals inside the pure first-order list fragment.
    definition = judge.source(raw).split("\n\nfn main()", 1)[0]
    body = definition.split("\n", 1)[-1]
    tokens = re.findall(r"[A-Za-z_]+|::|=>|\S", body)
    allowed = set(
        "xs ys x y rest tail head candidate Cons match of _ :: => ( ) [ ] ,".split()
    )
    if not tokens or set(tokens) - allowed or template.count(r.BASE) != 1:
        raise ValueError("outside the supported list fragment")
    return template.replace(r.BASE, definition)


def premises(g, root, template):
    image = g / "recovered"
    manifest = graph.load(g / "bundle", root)
    graph.compare(manifest["library"], graph.files(image / "lib"), "installed library")
    if manifest["library"]["std/Data/List.pr"] != judge.LIST:
        raise ValueError("unpinned reference")
    trusted = [
        Path(__file__),
        Path(r.__file__),
        Path(judge.__file__),
        HERE / "Proof.lean",
        judge.TOOLCHAIN,
        REDUCER,
        r.DIFF / "reduce_probe.py",
        Path(graph.__file__),
    ]
    return dict(
        lean=judge.require(judge.lean(judge.TOOLCHAIN.parent, "--version")),
        build=root,
        frontend=manifest["generations"]["Main.pr"]["root"],
        tools={
            name: graph.digest(image / name)
            for name in (
                "bin/prism",
                "bin/compiler",
                "bin/frontend",
                "runtime/libprism_rt.a",
                "runtime/libprism_libm.a",
                "build.json",
            )
        },
        checker={p.name: graph.digest(p) for p in trusted},
        workload=digest(template.encode()),
        traces=r.TRACES,
        routes=r.ROUTES,
        expected=[r.expected(t) for t in r.TRACES],
        budgets=dict(
            build=r.BUILD_SECONDS,
            run=r.RUN_SECONDS,
            reduce=r.REDUCTIONS,
            extra=MAX_EXTRA,
        ),
    )


def evidence_inputs(common, base, raw, subject=None):
    return dict(
        common=common, reference_root=base, subject_root=subject, source=digest(raw)
    )


def eligible(receipt, pin, current):
    # The expected receipt digest comes from the reviewer, never the proposal.
    return (
        digest(canonical(receipt)) == pin
        and canonical(receipt["inputs"]) == canonical(current)
        and bool(current["subject_root"])
        and receipt["verdict"] == "proved"
        and receipt["proof"]["verdict"] == "proved"
        and receipt["proof"]["lean"] == current["common"]["lean"]
        and receipt["proof"]["source"] == current["source"]
        and canonical(receipt["tests"]) == canonical(passing())
    )


def passing():
    return [
        dict(route=route, verdict="tested", observations=r.TRACES) for route in r.ROUTES
    ]


def baseline(image, work, template):
    root = r.prepare(image, work, template)
    programs = {}
    for route in r.ROUTES:
        exe = r.compile_route(image, work, route)
        for trace in r.TRACES:
            if r.observe(exe, trace) != r.expected(trace):
                raise RuntimeError(f"reference failed {route} on {trace}")
        programs[route] = exe
    return root, programs


def trial(image, work, template, common, base, programs, worker, raw):
    inputs = evidence_inputs(common, base, raw)
    result = dict(inputs=inputs, tests=[])
    if len(raw) > judge.LIMIT:
        return dict(result, verdict="out of budget", reason="proposal byte limit")
    try:
        inputs["subject_root"] = r.prepare(image, work, program(template, raw))
        for route in r.ROUTES:
            exe = r.compile_route(image, work, route)
            for trace in r.TRACES:
                actual = r.observe(exe, trace)
                if actual != r.expected(trace):
                    witness = r.reduce_failure(
                        worker, programs[route], exe, trace, actual
                    )
                    return dict(result, verdict="refuted", route=route, witness=witness)
            result["tests"].append(
                dict(route=route, verdict="tested", observations=r.TRACES)
            )
        result["proof"] = judge.judge(image, raw)
        return dict(result, verdict=result["proof"]["verdict"])
    except (TimeoutError, subprocess.TimeoutExpired):
        return dict(result, verdict="out of budget", reason="process timeout")
    except (ValueError, subprocess.CalledProcessError) as error:
        return dict(result, verdict="unsupported", reason=str(error)[:1000])


def save(out, raw, receipt):
    pin = digest(canonical(receipt))
    case = out / pin
    case.mkdir()
    (case / "proposal.pr").write_bytes(raw)
    (case / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return pin


def search(g, work, template, common, out, extra):
    image = g / "recovered"
    out.mkdir()
    worker = work / "reduce"
    r.tool(image, work, "build", REDUCER, "--backend-opt", "0", "-o", worker)
    base, programs = baseline(image, work / "base", template)
    summary = {}
    proposals = [("discard-suffix", CONTROL)]
    for path in [PROPOSALS / "empty-right.pr", PROPOSALS / "left-first.pr", *extra]:
        with path.open("rb") as stream:
            proposals.append((path.name, stream.read(judge.LIMIT + 1)))
    seen = set()
    for i, (name, raw) in enumerate(proposals):
        if raw in seen:
            continue
        seen.add(raw)
        receipt = trial(
            image, work / str(i), template, common, base, programs, worker, raw
        )
        pin = save(out, raw, receipt)
        status = receipt["verdict"]
        print(name, status, pin, flush=True)
        summary[pin] = dict(name=name, verdict=status)
        if i == 0 and (
            status != "refuted" or tuple(receipt["witness"]["minimal"]) != (0, 1)
        ):
            raise RuntimeError("negative control did not shrink to one element")
        if i in (1, 2) and status != "proved":
            raise RuntimeError("expected equivalence proof")
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


def replay(image, work, template, common, case, pin):
    receipt = json.loads((case / "receipt.json").read_bytes())
    if digest(canonical(receipt)) != pin:
        raise ValueError("receipt digest changed")
    raw = (case / "proposal.pr").read_bytes()
    base = r.prepare(image, work / "base", template)
    subject = r.prepare(image, work / "subject", program(template, raw))
    current = evidence_inputs(common, base, raw, subject)
    if canonical(current) != canonical(receipt["inputs"]):
        raise ValueError("stale evidence")
    if eligible(receipt, pin, current):
        print("proof and route evidence current for review")
        return
    if "witness" not in receipt:
        raise ValueError("no proof or replayable disagreement")
    witness = receipt["witness"]
    trace = witness["minimal"]
    for name, key in [("base", "replay_expected"), ("subject", "replay_actual")]:
        exe = r.compile_route(image, work / name, receipt["route"])
        if r.observe(exe, trace) != witness[key]:
            raise ValueError("disagreement changed")
    print("refutation reproduced", trace)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("graph", type=Path)
    p.add_argument("root")
    p.add_argument("output", type=Path)
    p.add_argument("--proposal", action="append", type=Path, default=[])
    p.add_argument("--review", metavar="TRUSTED_DIGEST")
    a = p.parse_args()
    if len(a.proposal) > MAX_EXTRA or (
        a.review and (a.proposal or not re.fullmatch("[0-9a-f]{64}", a.review))
    ):
        p.error("invalid review digest or proposal count")
    g = a.graph.resolve()
    template = (HERE / "Trace.pr").read_text()
    common = premises(g, a.root, template)
    with TemporaryDirectory() as tmp:
        if a.review:
            replay(
                g / "recovered",
                Path(tmp),
                template,
                common,
                a.output / a.review,
                a.review,
            )
        else:
            search(g, Path(tmp), template, common, a.output, a.proposal)
