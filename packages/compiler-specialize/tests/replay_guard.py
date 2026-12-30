"""Replay the saved fits search independently of the watch process and its oracle."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

import watch_search as search


def require(ok, why):
    if not ok:
        raise ValueError(why)


def checked_rows(report, compiler):
    require(report["reference"] == search.sha(compiler), "wrong reference compiler")
    require(report["harness"] == search.sha(Path(search.__file__)), "search changed")
    variants = dict(search.variants())
    require(variants["small"] == search.SOURCE.read_text(), "winning implementation changed")
    rows = report["rows"]
    require([r["name"] for r in rows] == [*variants, "retry", "revert"], "incomplete search")
    for row in rows:
        name = row["name"]
        key = {"retry": "absolute", "revert": "original"}.get(name, name)
        digest = hashlib.sha256(variants[key].encode()).hexdigest()
        require(row["digest"] == digest, f"changed candidate {name}")
    return variants, rows


def proof():
    # Check the statement as well as the proof. Do not import a cached olean.
    models = search.ROOT / "models"
    model = (models / "Specialize.lean").read_text()
    assertion = """
set_option exponentiation.threshold 512 in
example (n : Int) :
    (let a := if n < 0 then -n else n
     a ≤ 4611686018427387903 ∨ a < 2 ^ 512) ↔
    -(2 ^ 512) < n ∧ n < 2 ^ 512 := Specialize.magnitude_guard n
#print axioms Specialize.magnitude_guard
"""
    result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=models,
                            text=True, input=model + assertion, capture_output=True, timeout=120)
    expected = "'Specialize.magnitude_guard' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(result.returncode == 0 and result.stdout.strip() == expected, result.stdout + result.stderr)
    return dict(model=hashlib.sha256(model.encode()).hexdigest(), axioms=result.stdout.strip())


def replay(compiler, report, tmp):
    variants, rows = checked_rows(report, compiler)
    start = monotonic()
    evidence = proof()
    evidence["proof_seconds"] = monotonic() - start
    # Probe the exported predicate directly. The original harness goes through
    # specialize and renders a complete residual. Include the asymmetry at 2^62.
    limit = 1 << 512
    inputs = sorted({0, -1, 1, *(s * ((1 << k) + d) for s in (-1, 1)
                                 for k in (62, 511, 512, 513) for d in (-1, 0, 1))},
                    key=lambda n: (abs(n), n))
    env = dict(PATH=os.environ["PATH"], HOME=str(tmp), NO_COLOR="1",
               PRISM_CC=os.environ.get("PRISM_CC", "clang"))
    module = tmp / "Compiler/Specialize.pr"
    module.parent.mkdir()
    probe = tmp / "Probe.pr"
    probe.write_text("import Compiler.Specialize (fits)\nfn main() =\n" +
                     "".join(f"  println(fits({n}))\n" for n in inputs))
    outcomes = {}
    start = monotonic()
    for row, (name, text) in zip(rows[:-2], variants.items(), strict=True):
        module.write_text(text)
        exe = tmp / name
        build = subprocess.run([compiler, "build", probe, "--backend", "native",
                                "-O2", "-o", exe], cwd=tmp, env=env, text=True,
                               capture_output=True, timeout=120)
        if name == "ill-typed":
            require(build.returncode == 1 and "E1022" in build.stderr and
                    row["decision"] == "rejected", build.stderr)
            outcomes[name] = "E1022"
            continue
        require(build.returncode == 0, build.stderr)
        result = subprocess.run([exe], cwd=tmp, env=env, text=True, check=True,
                                timeout=15, capture_output=True)
        got = result.stdout.splitlines()
        require(not result.stderr and len(got) == len(inputs) and set(got) <= {"true", "false"}, name)
        wrong = [n for n, answer in zip(inputs, got) if (answer == "true") != (-limit < n < limit)]
        require(row["accepted"] is (not wrong), f"verdict changed for {name}")
        require(bool(wrong) == (name in {"unchecked", "inclusive"}), name)
        if wrong:
            require(abs(wrong[0]) == limit, name)
            outcomes[name] = dict(input=str(wrong[0]), expected=False, observed=True)
        else:
            outcomes[name] = "accepted"
    return dict(**evidence, check_seconds=monotonic()-start, reference=report["reference"],
                harness=report["harness"], winner=search.sha(search.SOURCE),
                inputs=len(inputs), outcomes=outcomes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    search.SOURCE = args.report.with_name("Winner.pr")
    with TemporaryDirectory() as root:
        print(json.dumps(replay(args.compiler.resolve(), json.loads(args.report.read_text()),
                                Path(root)), indent=2))
