#!/usr/bin/env python3
"""Compare exported typed Core in Lean with the installed compiler's two LLVM routes."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
MANIFEST = FIXTURES / "core-hashes.tsv"
GENERATOR = HERE.parent / "packages/compiler-differential/src/LeanCases.pr"
WRAPPER = "\n\nfn main() = println(oracle_value())\n"
TIMEOUT = 180
MISMATCH = 10  # Only this exit status may be shrunk by LeanCases.
ROUTES = {"default": [], "general": ["--general"]}


def run(cmd, *, cwd=None, data=None, timeout=TIMEOUT):
    result = subprocess.run(cmd, cwd=cwd, input=data, capture_output=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{cmd} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def observe(prism, oracle, source):
    with TemporaryDirectory() as tmp:
        Path(tmp, "Main.pr").write_bytes(source)
        # At O1 even the signed division witness is already a constant.
        core = run([prism, "dump", "core", "--json", "--opt", "0", "Main.pr"], cwd=tmp)
        lean = run([oracle, "eval", "-", "oracle_value"], data=core)
        if not lean.strip():
            raise RuntimeError("empty oracle output")
        values = {}
        for route, flags in ROUTES.items():
            value = run([prism, "run", "--opt", "2", *flags, "Main.pr"], cwd=tmp)
            if not value.strip():
                raise RuntimeError(f"empty {route} output")
            values[route] = value
        return core, lean, values


def disagreement(lean, values):
    return ",".join(route for route, value in values.items() if value != lean)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_boundary(prism, oracle, core):
    """Guard against accidentally testing precomputed answers or accepting broken streams."""
    doc = json.loads(core)
    tokens = next(f["tokens"] for f in doc["functions"] if f["tokens"][0] == "oracle_value")
    operators = [b for a, b in zip(tokens, tokens[1:]) if a == "Prim"]
    if operators != ["Div", "Rem", "Div", "Rem"]:
        raise RuntimeError("signed arithmetic no longer reaches the oracle")

    def refuse(document, reason):
        result = subprocess.run([oracle, "eval", "-", "oracle_value"],
                                input=json.dumps(document).encode(), capture_output=True,
                                timeout=TIMEOUT)
        if result.returncode != 1 or reason not in result.stderr:
            raise RuntimeError(f"expected {reason!r}, got {result}")

    refuse(dict(doc, schema="unknown"), b"unknown Core schema")
    tokens.append("extra")
    refuse(doc, b"trailing Core tokens")
    tokens.pop()
    # A failed division inside a bind leaves a pending continuation.
    divisor = next(i for i, t in enumerate(tokens) if t == 2 and tokens[i-2:i] == ["Int", "Int"])
    tokens[divisor] = 0
    refuse(doc, b"stuck machine")

    # Export a live loop without executing it on the unbounded native routes.
    with TemporaryDirectory() as tmp:
        Path(tmp, "Main.pr").write_text("fn oracle_value() : Int = oracle_value()" + WRAPPER)
        loop = run([prism, "dump", "core", "--json", "--opt", "0", "Main.pr"], cwd=tmp)
        refuse(json.loads(loop), b"fuel exhausted")


def fixtures(prism, oracle, pool, refresh):
    files = sorted(FIXTURES.glob("*.pr"))
    if not files:
        raise RuntimeError("no Lean fixtures")
    if (FIXTURES / "signed.pr") not in files:
        raise RuntimeError("missing signed arithmetic witness")

    def check(path):
        source = path.read_bytes()
        try:
            core, lean, values = observe(prism, oracle, source)
        except Exception as exc:
            raise RuntimeError(f"{path.name}: {exc}") from exc
        if disagreement(lean, values):
            raise RuntimeError(f"{path.name}: Lean {lean!r}, native {values!r}")
        if path.stem == "signed":
            check_boundary(prism, oracle, core)
        return f"{path.stem}\t{sha(source)}\t{sha(core)}\t{json.dumps(lean.decode())}\n"

    rows = list(pool.map(check, files))
    content = "# fixture\tsource-sha256\ttyped-core-sha256\tstdout-json\n" + "".join(rows)
    if refresh:
        MANIFEST.write_text(content)
    elif MANIFEST.read_text() != content:
        expected = set(MANIFEST.read_text().splitlines())
        diff = expected.symmetric_difference(content.splitlines())
        names = sorted({line.split("\t")[0] for line in diff})
        raise RuntimeError(f"fixture drift {names}: review before running models/gen_fixtures.sh")
    print(f"Lean fixtures: {len(rows)} matched both routes", flush=True)


def trial(body):
    # A rejected or stuck candidate is never a smaller value disagreement.
    _, lean, values = observe(os.environ["PRISM"], os.environ["ORACLE"], (body + WRAPPER).encode())
    failure = disagreement(lean, values)
    return MISMATCH if failure and failure == os.environ["LEAN_ROUTES"] else 0


def generated(prism, oracle, pool, count, work):
    generator = work / "cases"
    run([prism, "build", GENERATOR, "--backend-opt", "0", "-o", generator])
    samples = [json.loads(line) for line in run([generator, str(count)]).splitlines()]
    if len(samples) != count or len({seed for _, seed, _ in samples}) != count:
        raise RuntimeError("empty, incomplete or repeated seed stream")
    if len({body for _, _, body in samples}) < min(count, 256):
        raise RuntimeError("generator repeated programs in the required corpus")
    families = {family for family, _, _ in samples}
    if count >= 4 and families != {"pure", "full", "partial"}:
        raise RuntimeError(f"unexpected coverage: {families}")

    def check(sample):
        family, seed, body = sample
        try:
            _, lean, values = observe(prism, oracle, (body + WRAPPER).encode())
        except Exception as exc:
            raise RuntimeError(f"{family} seed {seed}: {exc}\n{body}") from exc
        return disagreement(lean, values), lean, values

    for i, (failure, lean, values) in enumerate(pool.map(check, samples), 1):
        if failure:
            family, seed, body = samples[i - 1]
            print(f"{family} seed {seed}: Lean {lean!r}, native {values!r}\n{body}", file=sys.stderr)
            env = dict(os.environ, PRISM=str(prism), ORACLE=str(oracle), LEAN_ROUTES=failure)
            result = subprocess.run([generator, sys.executable, HERE / "compare.py", body],
                                    env=env, capture_output=True, check=True, timeout=600)
            reduced = result.stdout.decode() + WRAPPER
            _, model, outputs = observe(prism, oracle, reduced.encode())
            if disagreement(model, outputs) != failure:
                raise RuntimeError("reduced mismatch did not reproduce")
            raise RuntimeError(f"replayed {failure} disagreement from seed {seed}:\n{reduced}")
        if i % 32 == 0 or i == count:
            print(f"Lean generated: {i}/{count} matched both routes", flush=True)


def safety_proofs(rows):
    """Ask Lean to prove the verifier's verdict, including each negative control."""
    ops = "Add Sub Mul Div Rem Eq Ne Lt Le Gt Ge".split()
    values = {"int": "(.int 1)", "bool": "(.bool true)"}
    types = {"int": "integer", "bool": "boolean"}
    pending = set(product(ops, values, values, types))
    proofs = ["import Safety", "open Prism Prism.Safety"]
    for line in rows:
        op, left, right, result, verdict = line.split()
        key = op, left, right, result
        if key not in pending or verdict not in ("accept", "reject"):
            raise ValueError(f"unexpected verifier row: {line}")
        pending.remove(key)
        term = f"(.prim .{op.lower()} {values[left]} {values[right]})"
        goal = f"Typed (fun _ => none) {term} (.returns {types[result]})"
        if verdict == "reject":
            proofs.append(f"example : ¬ {goal} := by\n"
                          "  intro h\n  cases h with\n"
                          "  | prim bh => simpa [delta, boolean, integer] using bh.result")
        else:
            proofs.append(f"example : {goal} := by\n"
                          "  apply Typed.prim\n  first\n"
                          "  | apply Binary.arith; simp; done\n"
                          "  | apply Binary.division <;> simp <;> done\n"
                          "  | apply Binary.compare; simp; done")
    if pending:
        raise ValueError(f"missing verifier judgments: {sorted(pending)}")
    return "\n".join(proofs) + "\n"


def check_verifier(prism, work):
    src = work / "src"
    shutil.copytree(HERE.parent / "compiler/src", src)
    probe = shutil.copyfile(HERE / "SafetyProbe.pr", src / "SafetyProbe.pr")
    rows = run([prism, "run", probe], cwd=work).decode().splitlines()
    proof = work / "Verifier.lean"
    proof.write_text(safety_proofs(rows))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof],
                   cwd=HERE, check=True, timeout=TIMEOUT)
    print(f"Lean checked {len(rows)} Core verifier judgments", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prism", default=os.getenv("PRISM", "prism"))
    parser.add_argument("--oracle", default=os.getenv("ORACLE", HERE / ".lake/build/bin/oracle"))
    parser.add_argument("--cases", type=int, default=256)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--refresh", action="store_true", help="regenerate the fixture manifest only")
    parser.add_argument("--trial", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.trial is not None:
        return trial(args.trial)
    if args.cases <= 0 or args.jobs <= 0:
        parser.error("cases and jobs must be positive")
    prism = shutil.which(args.prism)
    if not prism or not os.access(args.oracle, os.X_OK):
        parser.error("installed Prism and a built Lean oracle are required")
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        tools = (Path(prism).resolve(), Path(args.oracle).resolve(), pool)
        fixtures(*tools, args.refresh)
        if not args.refresh:
            check_verifier(tools[0], Path(tmp))
            generated(*tools, args.cases, Path(tmp))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, subprocess.SubprocessError, ValueError) as problem:
        sys.exit(f"Lean comparison failed: {problem}")
