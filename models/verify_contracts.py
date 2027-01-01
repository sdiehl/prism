"""Check the same postconditions as open Lean propositions and SMT queries."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from proof_report import canonical, digest, kernel_dependencies, publish

MODELS = Path(__file__).resolve().parent
PACKAGE = MODELS.parent / "packages/compiler-lean"
NAMES = ("checksum", "latest", "occupied")
LIMIT_MS = 10_000


def run(*args, cwd):
    try:
        return subprocess.check_output(
            args, cwd=cwd, text=True, timeout=120, env=dict(os.environ, LEAN_PATH=str(cwd))
        )
    except subprocess.CalledProcessError as error:
        # Lean writes proof diagnostics to stdout, which check_output captures.
        if error.stdout:
            print(error.stdout, end="", file=sys.stderr)
        raise


def extract(prism, work, source, names):
    packet = json.loads(
        run(prism, "extract", "lean", source, names, "--contracts", "--json", cwd=work)
    )
    module = work / (source.stem + ".lean")
    module.write_text(packet["module"])
    report = json.loads(packet["module"].splitlines()[0].removeprefix("-- "))
    if (
        report != packet["report"]
        or report["contractStatus"] != "open"
        or report["leanChecked"]
        or report["axiomReplacements"]
    ):
        raise ValueError("generation reported proof evidence")
    if any(q["status"] != "open" for q in packet["contracts"]):
        raise ValueError("expected open contracts")
    run(
        "lean",
        "-DwarningAsError=true",
        "-o",
        module.with_suffix(".olean"),
        module,
        cwd=work,
    )
    return packet


def proofs(work, name):
    path = work / (name + ".lean")
    shutil.copyfile(PACKAGE / "tests" / path.name, path)
    return run(
        "lean",
        "-DwarningAsError=true",
        "-o",
        path.with_suffix(".olean"),
        path,
        cwd=work,
    )


def solve(script):
    import cvc5
    import z3

    z = z3.SolverFor("QF_LIA")
    z.set(timeout=LIMIT_MS)
    z.from_string(script)
    a = str(z.check())
    if a == "unknown" and z.reason_unknown() != "timeout":
        raise ValueError(z.reason_unknown())

    c = cvc5.Solver()
    c.setOption("tlimit-per", str(LIMIT_MS))
    parser = cvc5.InputParser(c)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, script, "contract")
    answers = []
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        answers.append(cmd.invoke(c, parser.getSymbolManager()))
    b = "".join(answers).strip()
    if b == "unknown (TIMEOUT)":
        b = "unknown"
    return {"z3": a, "cvc5": b}


def compare(controls, queries):
    from importlib.metadata import version

    versions = {}
    for line in (MODELS / "contract-solvers.txt").read_text().splitlines():
        package, pin = line.split("==")
        versions[package] = version(package)
        if versions[package] != pin:
            raise ValueError(f"expected {package} {pin}")
    for query, expected in zip(
        controls + queries,
        ["unsat", "unsat", "unsat", "sat", "unsat"] + ["unknown"] * 3,
        strict=True,
    ):
        verdicts = solve(query["smt"])
        print(query["label"], verdicts, flush=True)
        if set(verdicts.values()) != {expected}:
            raise ValueError("solver result changed, review the paired evidence")
        query["proofOracle"] = dict(
            versions=versions, limitMs=LIMIT_MS, verdicts=verdicts
        )


def qualify(prism, work, solvers):
    shutil.copyfile(MODELS / "lean-toolchain", work / "lean-toolchain")
    controls = PACKAGE / "tests/Clauses.pr"
    small = extract(prism, work, controls, "increase,negate_if,wrong,zero")
    proofs(work, "ClauseLaws")
    refused = subprocess.run(
        [prism, "extract", "lean", controls, "increase,nonlinear", "--contracts"],
        cwd=work,
        text=True,
        capture_output=True,
        timeout=60,
    )
    if (
        not refused.returncode
        or refused.stdout
        or "unsupported contract operator *" not in refused.stderr
    ):
        raise ValueError("unsupported root must refuse the entire extraction")

    source = PACKAGE / "examples/Schedule.pr"
    packet = extract(prism, work, source, ",".join(NAMES))
    output = proofs(work, "ScheduleLaws")
    print(output, end="")
    deps = kernel_dependencies(output, [f"{name}_correct" for name in NAMES])
    # A theorem with a familiar name but a weaker type must fail the gate.
    checks = ["import ScheduleLaws"]
    for name, query in zip(NAMES, packet["contracts"], strict=True):
        theorem = f"{name}_correct"
        if query["goal"] != f"PrismContracts.«{name}».ensures1":
            raise ValueError(query["goal"])
        checks.append(f"example : PrismContracts.{name}.ensures1 := {theorem}")
        query["status"] = "proved"
        query["proofChecked"] = dict(theorem=theorem, axioms=deps[theorem])
    (work / "Check.lean").write_text("\n".join(checks) + "\n")
    run("lean", "-DwarningAsError=true", "Check.lean", cwd=work)
    if solvers:
        compare(small["contracts"], packet["contracts"])
    return dict(
        schema="prism.contract-proofs/1",
        lean=run("lean", "--version", cwd=work).strip(),
        sourceSha256=digest(source.read_bytes()),
        proofsSha256=digest((work / "ScheduleLaws.lean").read_bytes()),
        generation=packet["report"],
        results=packet["contracts"],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path)
    parser.add_argument(
        "--solvers",
        action="store_true",
        help="also run pinned SMT controls and timeouts",
    )
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = qualify(args.prism.resolve(), Path(tmp), args.solvers)
    if args.report:
        publish(args.report, canonical(data))
    print("Three schedule contracts checked by Lean")
