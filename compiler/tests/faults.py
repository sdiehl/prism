"""Check frontend refusals and observable results in a relocated image."""
import os
import platform
from pathlib import Path
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

CASES = Path(__file__).with_name("faults")
REJECTIONS = {"Duplicate": "E5008", "Incomplete": "E5011", "Escape": "E6061", "EscapeInit": "E6061", "Missing": "E3012"}
# Both the cheap checker and the elaborating path must refuse at the source.
CHECKER = {
    "PartialOnce": "E6028",
    "RepeatField": "E1010",
    "EscapePattern": "E6061",
    "ScopeReturn": "E6061",
    "ScopeHelper": "E6061",
    "ScopeStored": "E6061",
    "ScopeThrown": "E6061",
    "ScopeWhere": "E6061",
    "ScopePattern": "E6061",
    "ScopeScalar": "E6061",
    "ScopeFacts": "E6061",
    "ScopePosition": "E6052",
    "UnhandledMain": "E5004",
    "FakeClock": "E5004",
    "NamedTwice": "E6055",
    "NullableInferred": "E1019",
    "NullableNested": "E1019",
    "NullableOpen": "E1019",
    "NullableField": "E1019",
    "OnceCapture": "E6059",
    "OnceUnrestricted": "E6059",
    "OnceTwice": "E6059",
    "ResidualRow": "E1998",
    "PathConflict": "E1010",
    "GroupDefault": "E1022",
    "GroupReverse": "E1022",
    "GrowingPlate": "E6070",
    "ImportedStack": "E6084",
    "PipeStack": "E6080",
    "PreludeStack": "E6084",
    "IndirectStack": "E6084",
    "AliasedCallback": "E6086",
    "ImportedCallback": "E6086",
    "QualifiedCallback": "E6086",
    "MethodStack": "E6084",
    "OperatorStack": "E6084",
    "PromotedLiteral": "E6076",
    "ShadowSeed": "E6076",
    "AllocatingEq": "E6076",
    "InstanceMatch": "E4001",
    "NakedBreak": "E5004",
    "NakedContinue": "E5004",
    "FieldTypo": "E4004",
    "OmittedField": "E4009",
    "RepeatedField": "E6000",
    "LambdaType": "E1001",
}
ANSWERS = {
    "Scopes": b"42\n6\n7\n9\n5\n12\n[1, 2]\n11\n",
    "Hygiene": b"2\n[1, 2, 3]\n",
    "WideTail": b"225000000\n",
    "TotalOnce": b"6\n",
    "WireWidth": b"true\ntrue\ntrue\n",
    "ConstructorNames": b"null\nthis\nboth\n",
    "NullTag": b"null\n",
    "TornTrace": (b"[" + b", ".join([b'"rejected"'] * 10)
                  + "]\nI3:-42S3:λ:B1:1O0:S0:\nrejected\nS5:firstS11:hel\nfirst\n".encode()),
    "OnceForward": b"42\n",
    "TupleClosure": b"2\n",
    "ManualTraverse": b"3\n4\n6\n",
    "StoredCleanup": b"cleanup\ncleanup\n5\n",
    "ConditionalRow": b"7\n14\nmissing\nsecond\n",
    "GuardedFs": b"true\ntrue\nfalse\nfalse\n",
    "ParseAction": b'Ok([0, 1])\nErr("parse")\n',
    "SharedWalk": b"[0, 1, 0, 2, 3]\n6\n6\n11\n",
    "StoredResidual": b"42\n42\n",
    "ByteBounds": b"-1\n-1\n97\n",
    "Alternatives": b"5\n",
    "BoundedEquality": b"true\ntrue\nfalse\ntrue\n",
    "BareNone": b"Some(0)\n",
    "ConcreteOption": b"x\n",
    "DirectOperation": b"ok\n",
    "LocalChr": b"42\n",
    "LocalList": b"42\n",
    "LocalPrint": b"101\n",
    "LocalCallback": b"6\n",
    "TopClosure": b"2\nhi\n1\n2\n3\n",
    "LoopClosure": b"1\n2\n",
    "Finally": b"released\n6\ncaught\nreleased\n-1\n",
    "ResumeCleanup": b"cleanup\ncleanup\n5\n",
    "Mask": b"23\n",
    "Promoted": b"true\n" * 4,
    "Rounding": b"-3\n-4\n-3\n",
    "ShadowOperation": b"45\n",
    "StoredCallback": b"true\n",
    "StateLoop": b"0\n7\n12\n9\n",
    "Shadow": b"42\n7\n",
}


def checker_probes(run, driver, root):
    for name in ("Slow", "Demand", "Safe"):
        (root / f"{name}.pr").write_bytes((CASES / f"{name}.pr.in").read_bytes())
    for name, code in CHECKER.items():
        source = root / f"{name}.pr"
        source.write_bytes((CASES / f"{name}.pr.in").read_bytes())
        for args in (("check",), ("dump", "core")):
            result = run(driver, *args, source)
            if (result.returncode != 1 or f"[{code}]".encode() not in result.stderr
                    or f"{source.name}:".encode() not in result.stderr):
                raise RuntimeError((source.name, code, args, result.returncode, result.stderr[:500]))
        # Only the resource promise is invalid. Keep the recursive instance
        # well typed without it, without executing the deep recursion.
        if name in ("MethodStack", "OperatorStack"):
            source.write_text(source.read_text().replace(" @ bounded_stack", ""))
            for args in (("check",), ("build", "-o", root / "ordinary")):
                accepted = run(driver, *args, source)
                if accepted.returncode:
                    raise RuntimeError((source.name, "ordinary dispatch", accepted.stderr[:500]))

    loop = root / "BadLoop.pr"
    loop.write_text("fn main() =\n  for x in [1, 2] do\n    println(x)\n")
    result = run(driver, "check", loop)
    if result.returncode != 1 or b"BadLoop.pr:2:12" not in result.stderr or b"E1017" not in result.stderr:
        raise RuntimeError(("generated loop call", result))

    logic = root / "LogicSort.pr"
    logic.write_text("logic fn bad(x : U64) : U64 = x\n"
                     "fn good(x : Int) : Int ensures |r| r == x = x\n"
                     "fn main() = println(good(1))\n")
    result = run(driver, "verify", logic)
    if (result.returncode != 1 or b"LogicSort.pr:1:" not in result.stderr
            or b"LogicSort.bad" not in result.stderr or b"E8000" not in result.stderr):
        raise RuntimeError(("unlocated logic refusal", result))
    for option in ([], ["--contracts"]):
        result = run(driver, "extract", "lean", logic, "good", *option)
        if result.returncode or b"def " not in result.stdout or (option and b"ensures1" not in result.stdout):
            raise RuntimeError(("unrelated extraction", option, result))

    world = root / "World.pr"
    for program, wrapped in [
        ("fn f(args : Int) = args\nfn main() = println(f(42))", False),
        ("fn f(items : Int) = items\nfn main() = println(f(42))", False),
        ("fn main() = println(args())", True),
    ]:
        world.write_text(program + "\n")
        result = run(driver, "dump", "core", world)
        if result.returncode or (b"run_io(" in result.stdout) != wrapped:
            raise RuntimeError(("world selection", program, result))

    valid = root / "SafeCallback.pr"
    valid.write_bytes((CASES / "SafeCallback.pr.in").read_bytes())
    for args in (("check",), ("build", "-o", root / "alias")):
        result = run(driver, *args, valid)
        if result.returncode:
            raise RuntimeError(("certified callback alias", result))

    # Imported certificates, disjoint paths, partial patterns and loop-local
    # control effects remain valid when used together.
    control = root / "CheckerControl.pr"
    control.write_bytes((CASES / "CheckerControl.pr.in").read_bytes())
    checked = run(driver, "check", control)
    result = run(driver, "run", control)
    if checked.returncode or result.returncode or result.stdout != b"3\n":
        raise RuntimeError(("valid checker control", checked, result))

    # A finite carrier chain must retain the child beyond the old 64-shape limit.
    depth = 67
    wrappers = [f"type W{i} = W{i}(W{i+1})" for i in range(depth - 1)]
    constructors = "".join(f"W{i}(" for i in range(depth))
    source = root / "DeepPlate.pr"
    source.write_text("\n".join([
        "type Tree = Leaf | Node(W0) deriving (Plate)", *wrappers,
        f"type W{depth-1} = W{depth-1}(Tree)", "fn main() =",
        "  let t = Node(" + constructors + "Leaf" + ")" * (depth + 1),
        "  match children(t) of", "    [Leaf] => println(1)", "    _ => println(0)", "",
    ]))
    result = run(driver, "run", source)
    if result.returncode or result.stdout != b"1\n":
        raise RuntimeError(("lost recursive child", result))


def worker(driver, root, mode, source):
    frontend = driver.with_name("frontend")
    if frontend.is_file():
        return [frontend, mode, "--lib", driver.parent.parent / "lib", source]
    frontend = root / "bin/frontend"
    if not frontend.exists():
        frontend.parent.mkdir(exist_ok=True)
        frontend.symlink_to(driver)
    return [frontend, mode, source]


def certificate_campaign(run, driver, root):
    source = root / "Certificates.pr"
    source.write_bytes((CASES / source.name).read_bytes())
    suite = root / "certificates"
    build = run(driver, "build", source, "--backend", "native", "-o", suite)
    if build.returncode:
        raise RuntimeError(("certificate generator", build.stderr))
    result = run(suite, driver, timeout=600)
    if result.returncode:
        raise RuntimeError(("certificate campaign", result.stderr))
    print(result.stdout.decode().strip())


def check_answer(run, driver, file, expected, oracle=False, *, status=0, native=False):
    tmp = file.parent
    checked = run(driver, "check", file)
    if checked.returncode:
        raise RuntimeError((file.name, "check", checked.stderr))
    if oracle:
        report = run(*worker(driver, tmp, "observe", file))
        lines = b", ".join(expected.splitlines())
        if report.returncode or report.stdout != b"output: [" + lines + b"]\nresult: ()\n":
            raise RuntimeError((file.name, report))
    for level in ("-O0", "-O2"):
        routes = [[], ["--general"]]
        if native:
            routes.extend([["--backend", "native-stack"], ["--backend", "native"]])
        elif (oracle or file.stem == "Rounding") and platform.system() == "Darwin" and platform.machine() == "arm64":
            routes.append(["--backend", "native"])
        for flags in routes:
            binary = Path(tmp) / "program"
            built = run(driver, "build", *flags, file, level, "--backend-opt", "0", "-o", binary)
            if built.returncode:
                raise RuntimeError((file.name, level, flags, built))
            result = run(binary)
            if result.returncode != status or result.stderr or result.stdout != expected:
                raise RuntimeError((file.name, level, flags, result))


def operation_shadowing(run, driver, root):
    # Deliberate L0201 collisions. Ordinary must still call the prelude.
    for name in ("OperationPrelude", "Ordinary"):
        (root / f"{name}.pr").write_bytes((CASES / f"{name}.pr.in").read_bytes())
    source = root / "OperationPrelude.pr"
    expected = b"6\n7\n"
    check_answer(run, driver, source, expected, oracle=True, native=True)
    result = run(driver, "run", source)
    if result.returncode or result.stdout != expected:
        raise RuntimeError((source.name, result))


def closure_campaign(run, driver, root, seed=42):
    source = root / "Closures.pr"
    source.write_bytes((CASES / source.name).read_bytes())
    suite = root / "closures"
    built = run(driver, "build", source, "--backend", "native", "-o", suite)
    if built.returncode:
        raise RuntimeError(("closure generator", built.stderr))
    result = run(suite, driver, str(seed), timeout=300)
    if result.returncode:
        raise RuntimeError(("closure campaign", seed, result.stderr))
    # The generator checks every pair on each draw and leaves the last draw for execution.
    n = int(result.stdout.splitlines()[-1])
    single, double = f"{n}\n".encode(), f"{2*n}\n".encode()
    for name, expected in [("Tuple", double), ("Record", double), ("Update", double),
                           ("Guard", single), ("Lambda", single), ("Before", double),
                           ("PurePrefix", single),
                           ("Visit", double), ("Allowed", single + double), ("Direct", single),
                           ("FieldOrder", b"1\n2\n3\n4\n7\n")]:
        file = root / f"{name}.pr"
        check_answer(run, driver, file, expected, oracle=True, native=True)
    print(f"Closure campaign passed at seed {seed}", flush=True)


def integer_abi(run, driver, root):
    # These need a trusted answer. Legacy native code also used address bits.
    # SplitMix64 first draws for low words 0, 7, -7 and 2**63.
    draws = (b"4073552104164651883\n1797772400223093621\n"
             b"1947672806076484188\n1299200705590623478\n")
    for name, expected, status in (("PromotedSeed", draws, 0), ("PromotedExit", b"", 37)):
        file = root / f"{name}.pr"
        file.write_bytes((CASES / "abi" / file.name).read_bytes())
        check_answer(run, driver, file, expected, status=status, native=True)

    source = root / "AllocationControl.pr"
    source.write_bytes((CASES / "abi" / source.name).read_bytes())
    binary = root / "count"
    for backend in ("llvm", "native"):
        built = run(driver, "build", source, "-O0", "--backend", backend, "-o", binary)
        if built.returncode:
            raise RuntimeError((source.name, backend, built))
        # A recycled cell can hide an allocation from the cell count. Compare
        # the complete report, including cumulative bytes, at two loop depths.
        reports = []
        for count in (b"1\n", b"100\n"):
            result = run(binary, stdin=count, stats=True)
            if (result.returncode or result.stdout != count
                    or b"cell bytes allocated" not in result.stderr
                    or b"prism: 0 cells leaked" not in result.stderr):
                raise RuntimeError((source.name, backend, result))
            reports.append(result.stderr)
        if reports[0] != reports[1]:
            raise RuntimeError((source.name, backend, reports))


def host_io(run, driver, tmp):
    source = tmp / "HostIO.pr"
    source.write_bytes((CASES / source.name).read_bytes())
    exe = tmp / "host-io"
    built = run(driver, "build", source, "-o", exe)
    if built.returncode:
        raise RuntimeError(built)
    result = run(exe, stdin=b"deadline", timeout=10)
    if result.returncode or result.stdout != b"deadline\n":
        raise RuntimeError(result)
    # No reader exists when the program starts, even for a buffered write.
    reader, writer = os.pipe()
    os.close(reader)
    with os.fdopen(writer, "wb") as output:
        failed = subprocess.run([exe], cwd=tmp, input=b"pipe", stdout=output,
                                stderr=subprocess.PIPE, timeout=10)
        if not failed.returncode:
            raise RuntimeError("lost stdout reported success")
    time.sleep(1.2)
    if (tmp / "late").exists():
        raise RuntimeError("deadline left a grandchild running")


def nested_checks(run, driver, tmp):
    for name, body in (("Alternatives", "()"), ("Resumptions", "()"), ("LetResume", "println(1)")):
        for i in range(16):
            if name == "Alternatives":
                body = f"match true of {{ true | false => {body} }}"
            elif name == "LetResume":
                # IO in the innermost initializer widens every enclosing row.
                nested = body.replace("\n", "\n      ")
                body = (f"handle ask() with\n  ask() resume k{i} =>\n"
                        f"    let x{i} =\n      {nested}\n    k{i}(x{i})\n  return r => r")
            else:
                body = (f"handle ask() with {{ ask() resume k{i} => "
                        f"k{i}({body}), return r => r }}")
        source = tmp / f"{name}.pr"
        block = body.replace("\n", "\n  ")
        source.write_text(f"effect Ask\n  ask() : Unit\nfn main() =\n  {block}\n")
        if name == "LetResume":
            # Measure the frontend itself. Re-elaborating each initializer
            # twice cost over 300M cells at depth 16, versus about 21M.
            result = run(*worker(driver, tmp, "core", source), stats=True)
            cells = [int(line.split()[1]) for line in result.stderr.splitlines()
                     if line.endswith(b" cells allocated")]
            if len(cells) != 1 or cells[0] > 80_000_000:
                raise RuntimeError((name, result.stderr))
        else:
            result = run(driver, "dump", "core", source)
        if result.returncode or len(result.stdout) > 32768:
            raise RuntimeError((name, result.stderr, len(result.stdout)))


def exercise(image):
    driver = image.resolve() / "bin/prism"
    with TemporaryDirectory() as tmp:
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
        env.update(HOME=tmp, TMPDIR=tmp, PWD=tmp)

        def run(*command, stdin=None, stats=False, timeout=90):
            child = dict(env, PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1") if stats else env
            return subprocess.run(command, cwd=tmp, capture_output=True, timeout=timeout,
                                  env=child, input=stdin)

        host_io(run, driver, Path(tmp))
        nested_checks(run, driver, Path(tmp))
        certificate_campaign(run, driver, Path(tmp))
        closure_campaign(run, driver, Path(tmp))
        checker_probes(run, driver, Path(tmp))
        operation_shadowing(run, driver, Path(tmp))
        integer_abi(run, driver, Path(tmp))
        for name, code in REJECTIONS.items():
            file = Path(tmp) / f"{name}.pr"
            file.write_bytes((CASES / f"{name}.pr.in").read_bytes())
            result = run(driver, "check", file)
            if result.returncode != 1 or code.encode() not in result.stderr:
                raise RuntimeError((file.name, code, result))
        nested = Path(tmp) / "Nested.pr"
        nested.write_text("fn main() = if true then () else main()\n")
        problem = run(*worker(driver, Path(tmp), "core", nested))
        if problem.returncode != 1 or b"Nested.pr:1:34" not in problem.stderr:
            raise RuntimeError(problem)
        for name, expected in ANSWERS.items():
            file = Path(tmp) / f"{name}.pr"
            input_path = CASES / file.name
            if not input_path.exists():
                input_path = CASES / "replay" / (file.name + ".in")
            file.write_bytes(input_path.read_bytes())
            if name == "TopClosure":
                result = run(driver, "run", file)
                if result.returncode or result.stdout != expected:
                    raise RuntimeError((name, result))
            oracle = name in (
                "Scopes", "Hygiene", "TotalOnce", "ConstructorNames", "NullTag",
                "ByteBounds", "TupleClosure", "ManualTraverse", "StoredResidual",
                "LocalCallback", "ShadowOperation", "LoopClosure", "Mask", "Promoted",
                "Finally", "ResumeCleanup", "StoredCleanup", "ConditionalRow",
            )
            check_answer(run, driver, file, expected, oracle, native=name in (
                "Hygiene", "TotalOnce", "ConstructorNames", "NullTag", "TornTrace", "WideTail", "WireWidth",
                "TopClosure", "BoundedEquality", "StoredCleanup", "ConditionalRow", "GuardedFs", "SharedWalk",
            ))
    print("Frontend refusals and both native routes passed")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]))
