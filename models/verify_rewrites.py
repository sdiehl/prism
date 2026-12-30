"""Regenerate production definitions and check both views of the same Core dumps."""

import argparse
import os
import platform
from pathlib import Path
import shutil
import subprocess
import tempfile

from proof_report import canonical, digest, kernel_dependencies, publish
from fold_core import MODELS, OPS, Reader, definitions, dump

GUEST = dict(Add="plus", Sub="minus", Mul="times", Div="divide", Rem="remainder")
CASES = ("plus", "minus", "times", "quotient", "remainder", "left", "right", "dynamic")
SRC = MODELS.parent / "compiler/src"


def core(node):
    match node:
        case ("bind", rhs, i, body):
            return f'(.bind {core(rhs)} "{i}" {core(body)})'
        case ("ret", v):
            return f"(.ret {core(v)})"
        case ("var", i):
            return f'(.var "{i}")'
        case ("Int", n):
            return f"(.int ({n}))"
        case ("if", c, a, b):
            return f"(.ite {core(c)} {core(a)} {core(b)})"
        case (op, a, b) if op in OPS:
            return f"(.prim .{op.lower()} {core(a)} {core(b)})"
    raise ValueError(node)


def project(node):
    """Only remove two single-use, ordered ANF operands or a single-use test."""
    match node:
        case ("ret", ("var", 0)):
            return ("input",)
        case ("ret", ("Int", n)):
            return ("num", n)
        case ("bind", a, i, ("bind", b, j, (op, ("var", x), ("var", y)))) if (
            i == x and j == y
        ):
            return (op, project(a), project(b))
        case ("bind", test, i, ("if", ("var", j), a, b)) if i == j:
            op, x, y = project(test)
            if op == "Lt":
                return ("ifLess", x, y, project(a), project(b))
    raise ValueError(node)


def guest(tree):
    op, *args = tree
    if op == "num":
        return f"(.num ({args[0]}))"
    if op == "input":
        return ".input"
    head = ".ifLess" if op == "ifLess" else ".binary ." + GUEST[op]
    return "(" + head + " " + " ".join(map(guest, args)) + ")"


def receipt(tree):
    """Suggest a value, E4 trace and CEK prefix length. Lean checks each."""
    op, *args = tree
    if op == "num":
        n = args[0]
        return n, f"(.literal ({n}))", 1
    if op == "input":
        return None, ".dynamic", 1
    x, a, lsteps = receipt(args[0])
    y, b, rsteps = receipt(args[1])
    # Two bind pushes, two pops and the primitive itself.
    steps = lsteps + rsteps + 5
    if op == "ifLess":
        take = x < y
        n, arm, more = receipt(args[2 if take else 3])
        return n, f"(.select {a} {b} {str(take).lower()} {arm})", steps + 3 + more
    if op in ("Div", "Rem"):
        q = abs(x) // abs(y) * (-1 if (x < 0) != (y < 0) else 1)
        n = q if op == "Div" else x - q * y
    else:
        n = {"Add": x + y, "Sub": x - y, "Mul": x * y}[op]
    return n, f"(.fold .{GUEST[op]} {a} {b} ({n}))", steps


def certificates(before, after, reject=False, *, records=None):
    out = ["import FoldProof", "import Specialize", "open Prism"]
    for name in CASES:
        key = "probe_" + name
        args = ("Int",) if name == "dynamic" else ()
        src = Reader(before[key]).read(args)
        dst = Reader(after[key]).read(args)
        tree = project(src)
        _, trace, fuel = receipt(tree)
        residual = project(dst)
        if residual[0] != ("input" if args else "num"):
            raise ValueError((key, dst))
        check = (
            f"Specialize.check (fun _ => none) {guest(tree)} {guest(residual)} {trace}"
        )
        env = '(("0", .int x) :: tail)' if args else "tail"
        binders = "(x : Int)" if args else ""
        if reject and name in ("plus", "left"):
            out.append(f"example : {check} = false := by decide +kernel")
            continue
        guest_name, cek_name = f"guest_{key}", f"cek_{key}"
        proof = [
            f"theorem {guest_name} (x : Int) (ρ : Specialize.Env) :",
            f"    Specialize.eval x (Specialize.fill (fun _ => none) ρ) {guest(tree)} =",
            f"    Specialize.eval x ρ {guest(residual)} :=",
            f"  Specialize.check_sound (t := {trace}) (by decide +kernel) x ρ",
            f"theorem {cek_name} (Γ : Core) (tail : Env) (stk : Stack) {binders} :",
            f"    observes Γ (.eval {core(src)} {env}, stk) =",
            f"    observes Γ (.eval {core(dst)} {env}, stk) :=",
            f"  Production.replay Γ {env} stk _ _ {fuel} rfl",
            f"#print axioms {guest_name}",
            f"#print axioms {cek_name}",
        ]
        out.extend(proof)
        if records is not None:
            records[key] = dict(
                sourceTokens=before[key],
                residualTokens=after[key],
                trace=trace,
                cekSteps=fuel,
                lean="\n".join(proof),
                theorems=[guest_name, cek_name],
            )
    return "\n".join(out) + "\n"


def check(work, text):
    path = work / "Check.lean"
    path.write_text(text)
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", path],
        cwd=MODELS,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="")
    result.check_returncode()
    return result.stdout


def extract(prism, work, src, exports=None):
    for module in ("Optimize/Constants.pr", "Infer/IntegerRange.pr"):
        (work / module).parent.mkdir(exist_ok=True)
        shutil.copyfile(src / module, work / module)
    main = work / "Main.pr"
    main.write_text(
        'import Optimize.Constants (fold_int)\nfn main() = println(fold_int("Add", 7, 4))\n'
    )
    return definitions(dump(prism, main, 0, exports=exports))


def experiment(prism, work, source, before, baseline):
    """Build isolated frontends so the altered helper drives actual simplification."""
    import sys

    sys.path.insert(0, str(SRC.parent / "scripts"))
    from build import stage

    tree = work / "project"
    stage(tree)
    helper = tree / "Optimize/Constants.pr"
    original = helper.read_text()
    if original.count("immediate(x + y)") != 1:
        raise ValueError("review the addition mutation")
    for mode, expr in (
        ("baseline", "x + y"),
        ("commuted", "y + x"),
        ("broken", "x - y"),
    ):
        helper.write_text(original.replace("immediate(x + y)", f"immediate({expr})"))
        worker = work / (mode + "-worker")
        subprocess.run(
            [
                prism,
                "build",
                "Main.pr",
                "--backend",
                "llvm",
                "--backend-opt",
                "0",
                "--opt",
                "1",
                "-o",
                worker,
            ],
            cwd=tree,
            check=True,
        )
        compare_variant(prism, work, source, before, baseline, mode, tree, worker)


def compare_variant(prism, work, source, before, baseline, mode, tree, worker):
    generated = extract(prism, work, tree)
    env = dict(os.environ, PRISM_FRONTEND=str(worker))
    actual = dump(prism, source, 1, env)
    evidence = certificates(before, actual, reject=mode == "broken")
    if mode != "broken" and evidence != baseline:
        raise ValueError("expected identical CEK prefixes and guest certificates")
    check(work, evidence)
    if mode == "baseline":
        if generated != (MODELS / "ExtractedFold.lean").read_text():
            raise ValueError("staged definitions differ")
        print("baseline passed both routes")
        return

    proof = (
        (MODELS / "FoldProof.lean")
        .read_text()
        .replace("import ExtractedFold", generated)
    )
    path = work / "Variant.lean"
    path.write_text(proof)
    result = subprocess.run(
        ["lake", "env", "lean", path], cwd=MODELS, capture_output=True, text=True
    )
    if result.returncode != 1 or "fold (tag BinOp.add)" not in result.stdout:
        raise ValueError(
            "expected an addition proof failure\n" + result.stdout + result.stderr
        )
    if mode == "commuted":
        anchor = "  all_goals try exact immediate_spec _"
        repair = "  case add => exact (congrArg immediate (Int.add_comm y x)).trans (immediate_spec _)"
        check(work, proof.replace(anchor, repair + "\n" + anchor))
        print("commuted passed with one proof line and unchanged certificates")
    else:
        # Check a counterexample as well as the failure of the old tactic script.
        check(
            work,
            generated + """
open Production
example : fold "Add" 7 4 = some (.int 3) := rfl
example : fold "Add" 7 4 ≠ some (.int 11) := by
  change some (Literal.int 3) ≠ some (Literal.int 11)
  simp
""",
        )
        print("broken rejected by direct proof and both affected E4 certificates")


def inputs(prism):
    # Include the executable actually used by split installations. A unified
    # binary already contains the frontend and pinned library.
    files = {
        name: MODELS / name
        for name in (
            "verify_rewrites.py",
            "proof_report.py",
            "fold_core.py",
            "Rewrites.pr",
            "lean-toolchain",
            "ModelSimp.lean",
            "Prism.lean",
            "CEK.lean",
            "Observations.lean",
            "Specialize.lean",
            "ExtractedFold.lean",
            "FoldProof.lean",
        )
    }
    for module in ("Optimize/Constants.pr", "Infer/IntegerRange.pr"):
        files[module] = SRC / module
    files["prism"] = prism
    for name in ("compiler", "frontend", "../lib/compiler.lock"):
        path = prism.parent / name
        if path.is_file():
            files[path.name] = path
    return {name: digest(path.read_bytes()) for name, path in files.items()}


def report(records, exports, output, tools, sources):
    shared = [
        "Production.decisions",
        "Production.sound",
        "Production.replay",
        "Specialize.check_sound",
    ]
    names = [name for row in records.values() for name in row["theorems"]]
    axioms = kernel_dependencies(output, shared + names)
    context = dict(
        tools=tools,
        filesSha256=sources,
        exports={
            key: dict(schema=doc["schema"], sha256=digest(canonical(doc)))
            for key, doc in exports.items()
        },
        trusted=[
            "Prism typed Core exporter at levels 0 and 1",
            "fold_core reader and operator mapping",
            "translation to CEK and projection to the integer guest",
            "Prism primitive semantics agree with modeled integers and faults",
            "Lean kernel and bundled library",
        ],
        helperTheorems={k: axioms[k] for k in shared},
        primitiveAxioms=[],
        axiomReplacements=[],
    )
    context_id = digest(canonical(context))
    for row in records.values():
        row.update(
            contextSha256=context_id,
            evidence="kernel-checked-transformation",
            axioms={k: axioms[k] for k in row["theorems"]},
            wholePassProved=False,
            solverDischarge=False,
            executionTested=False,
        )
        row["sha256"] = digest(canonical(row))
    return canonical(
        dict(schema="prism.core-rewrites/1", context=context, results=records)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=Path)
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--refresh", action="store_true")
    outputs.add_argument(
        "--report", type=Path, help="write checked Core results to JSON"
    )
    outputs.add_argument(
        "--recheck", type=Path, help="regenerate and compare a saved report"
    )
    parser.add_argument(
        "--experiment",
        action="store_true",
        help="rebuild baseline, refactored and wrong frontends with a split image",
    )
    args = parser.parse_args()
    prism = args.prism.resolve()
    if os.getenv("PRISM_FRONTEND") or os.getenv("PRISM_HOME"):
        parser.error(
            "use a self-contained installation without frontend or home overrides"
        )
    tools = dict(
        python=platform.python_version(),
        prism=subprocess.check_output([prism, "--version"], text=True).strip(),
        lean=subprocess.check_output(
            ["lake", "env", "lean", "--version"], cwd=MODELS, text=True
        ).strip(),
    )
    print(tools, flush=True)
    records, exports = {}, {}
    sources = inputs(prism)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generated = extract(prism, work, SRC, exports)
        target = MODELS / "ExtractedFold.lean"
        if args.refresh:
            target.write_text(generated)
            sources = inputs(prism)
        if target.read_text() != generated:
            raise SystemExit("fold extraction changed, review --refresh output")
        subprocess.run(
            ["lake", "build", "--wfail", "FoldProof", "Specialize"],
            cwd=MODELS,
            check=True,
        )
        source = work / "Rewrites.pr"
        shutil.copyfile(MODELS / source.name, source)
        before = dump(prism, source, 0, exports=exports)
        after = dump(prism, source, 1, exports=exports)
        baseline = certificates(before, after, records=records)
        output = check(
            work,
            baseline + """
#print axioms Production.decisions
#print axioms Production.sound
#print axioms Production.replay
#print axioms Specialize.check_sound
""",
        )
        if args.experiment:
            experiment(prism, work, source, before, baseline)
        if inputs(prism) != sources:
            raise SystemExit("proof inputs changed during verification")
        data = report(records, exports, output, tools, sources)
        if args.recheck and args.recheck.read_bytes() != data:
            raise SystemExit("Core rewrite report disagrees with fresh kernel checks")
        if args.report:
            publish(args.report, data)
        print(f"report sha256 {digest(data)}")
        print(f"{len(CASES)} production rewrites checked by CEK and E4")


if __name__ == "__main__":
    main()
