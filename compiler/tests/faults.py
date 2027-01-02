"""Check frontend refusals and observable results in a relocated image."""
import argparse
from functools import partial
import os
import platform
from pathlib import Path
import subprocess
import time
from tempfile import TemporaryDirectory

from narrowing import narrowing
from harness import (CAMPAIGN, CHECK, REBUILD, RUN, add_selection, clean_env,
                     replace_once, run as invoke, scenarios)

CASES = Path(__file__).resolve().with_name("faults")


def refusals():
    rows = {}
    for line in (CASES / "refusals.tsv").read_text().splitlines():
        name, code, mode = line.split("\t")
        if name in rows or mode not in ("both", "check") or not (CASES / f"{name}.pr.in").is_file():
            raise ValueError(f"invalid refusal fixture: {line}")
        rows[name] = (code, mode)
    helpers = {"Safe", "Demand", "Slow", "SafeCallback", "CheckerControl", "Ordinary", "OperationPrelude"}
    missing = {p.name.removesuffix(".pr.in") for p in CASES.glob("*.pr.in")} - helpers - rows.keys()
    if missing:
        raise ValueError(f"unclassified refusal fixtures: {sorted(missing)}")
    return rows


REFUSALS = refusals()
# Historical comparisons consume the same expected codes.
CHECKER = {name: code for name, (code, mode) in REFUSALS.items() if mode == "both"}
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
    "NestedClosure": b"1\n2\n7\n8\n",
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


def fixture(root, name):
    source = root / f"{name}.pr"
    source.write_bytes((CASES / f"{name}.pr.in").read_bytes())
    return source


def refusal(run, driver, root, probe, name):
    for dependency in ("Slow", "Demand", "Safe"):
        fixture(root, dependency)
    code, mode = REFUSALS[name]
    source = fixture(root, name)
    run(probe, driver, source.name, code, mode, timeout=CAMPAIGN)
    if name in ("MethodStack", "OperatorStack"):
        # Remove only the promise. Never execute the deep recursion.
        source.write_text(replace_once(source.read_text(), " @ bounded_stack", ""))
        run(driver, "check", source)
        run(driver, "build", "-o", root / "ordinary", source)


def loop_location(run, driver, root):
    loop = root / "BadLoop.pr"
    loop.write_text("fn main() =\n  for x in [1, 2] do\n    println(x)\n")
    result = run(driver, "check", loop, expect=1)
    if result.returncode != 1 or b"BadLoop.pr:2:12" not in result.stderr or b"E1017" not in result.stderr:
        raise RuntimeError(("generated loop call", result))


def logic_location(run, driver, root):
    logic = root / "LogicSort.pr"
    logic.write_text("logic fn bad(x : U64) : U64 = x\n"
                     "fn good(x : Int) : Int ensures |r| r == x = x\n"
                     "fn main() = println(good(1))\n")
    result = run(driver, "verify", logic, expect=1)
    if (result.returncode != 1 or b"LogicSort.pr:1:" not in result.stderr
            or b"LogicSort.bad" not in result.stderr or b"E8000" not in result.stderr):
        raise RuntimeError(("unlocated logic refusal", result))
    for option in ([], ["--contracts"]):
        result = run(driver, "extract", "lean", logic, "good", *option)
        if result.returncode or b"def " not in result.stdout or (option and b"ensures1" not in result.stdout):
            raise RuntimeError(("unrelated extraction", option, result))


def world_selection(run, driver, root):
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


def checker_controls(run, driver, root):
    fixture(root, "Safe")
    fixture(root, "Demand")
    valid = fixture(root, "SafeCallback")
    for args in (("check",), ("build", "-o", root / "alias")):
        result = run(driver, *args, valid)
        if result.returncode:
            raise RuntimeError(("certified callback alias", result))

    # Imported certificates, disjoint paths, partial patterns and loop-local
    # control effects remain valid when used together.
    control = fixture(root, "CheckerControl")
    checked = run(driver, "check", control)
    result = run(driver, "run", control)
    if checked.returncode or result.returncode or result.stdout != b"3\n":
        raise RuntimeError(("valid checker control", checked, result))


def deep_plate(run, driver, root):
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
    result = run(suite, driver, timeout=REBUILD)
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
            result = run(binary, expect=status) if status else run(binary)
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
    result = run(suite, driver, str(seed), timeout=CAMPAIGN)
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


def invalid_char(run, driver, root):
    source = CASES / "abi/InvalidChar.pr"
    constant = root / "InvalidScalar.pr"
    constant.write_text("fn main() = println(ord(chr(2 ^ 64 + 65)))\n")
    observed = run(*worker(driver, root, "observe", constant))
    if observed.stdout != b"output: []\nstopped: chr: invalid Unicode scalar value\n":
        raise AssertionError(observed)
    binary = root / "invalid-char"
    for flags in ([], ["--general"], ["--backend", "native-stack"], ["--backend", "native"]):
        run(driver, "build", source, "-O2", *flags, "-o", binary)
        # 0 and 1 select promoted integers with the same low word as 'A'.
        for n in (0, 1, -1, 0xD800, 0xDFFF, 0x110000):
            result = run(binary, stdin=f"{n}\n".encode(), expect=1)
            if result.stdout or result.stderr != b"fatal: chr: invalid Unicode scalar value\n":
                raise AssertionError((flags, n, result))


def integer_abi(run, driver, root):
    # These need a trusted answer. Legacy native code also used address bits.
    # SplitMix64 first draws for low words 0, 7, -7 and 2**63.
    draws = (b"4073552104164651883\n1797772400223093621\n"
             b"1947672806076484188\n1299200705590623478\n")
    chars = b"0\n55295\n57344\n1114111\nA\ntrue\n"
    for name, expected, status in (("Narrowing", b"32\n", 0), ("PromotedSeed", draws, 0), ("PromotedExit", b"", 37),
                                   ("WrappedExit", b"", 1), ("ScalarRange", chars, 0),
                                   ("NetworkRange", b"6\n" * 5, 0)):
        file = root / f"{name}.pr"
        file.write_bytes((CASES / "abi" / file.name).read_bytes())
        check_answer(run, driver, file, expected, oracle=name == "ScalarRange", status=status, native=True)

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
    watch = tmp / "watch"
    os.mkfifo(watch)
    with os.fdopen(os.open(watch, os.O_RDONLY | os.O_NONBLOCK), "rb", buffering=0) as pipe:
        result = run(exe, stdin=b"deadline", timeout=RUN)
        if pipe.read(6) != b"ready\n":
            raise AssertionError("grandchild did not start before the deadline")
        # EOF requires all inherited writers to close. No data yet (None)
        # means a descendant still holds the descriptor.
        deadline = time.monotonic() + RUN
        while pipe.read(1) is None:
            if time.monotonic() >= deadline or (tmp / "late").exists():
                raise AssertionError("grandchild survived its deadline")
            time.sleep(0.02)
    if result.returncode or result.stdout != b"deadline\n":
        raise RuntimeError(result)
    # No reader exists when the program starts, even for a buffered write.
    reader, writer = os.pipe()
    os.close(reader)
    with os.fdopen(writer, "wb") as output:
        failed = subprocess.run([exe], cwd=tmp, input=b"pipe", stdout=output,
                                stderr=subprocess.PIPE, timeout=RUN)
        if not failed.returncode:
            raise RuntimeError("lost stdout reported success")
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


def recursive_main(run, driver, root):
    nested = root / "Nested.pr"
    nested.write_text("fn main() = if true then () else main()\n")
    problem = run(*worker(driver, root, "core", nested), expect=1)
    if b"Nested.pr:1:34" not in problem.stderr:
        raise RuntimeError(problem)


def answer(run, driver, root, name):
    expected = ANSWERS[name]
    file = root / f"{name}.pr"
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


def isolated(driver, case, root):
    env = clean_env(HOME=str(root), TMPDIR=str(root), PWD=str(root))

    def run(*command, stdin=None, stats=False, timeout=CHECK, expect=0):
        child = dict(env, PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1") if stats else env
        return invoke(command, cwd=root, env=child, timeout=timeout, input=stdin, expect=expect)

    case(run, driver, root)


def exercise(image, selected=(), *, list_only=False):
    driver = image.resolve() / "bin/prism"
    with TemporaryDirectory() as tmp:
        probe = Path(tmp) / "refusal"
        checks = (host_io, nested_checks, certificate_campaign, closure_campaign,
                  loop_location, logic_location, world_selection, checker_controls,
                  deep_plate, operation_shadowing, integer_abi, narrowing, invalid_char, recursive_main)
        cases = {fn.__name__: fn for fn in checks}
        cases.update({name: partial(refusal, probe=probe, name=name) for name in REFUSALS})
        cases.update({name: partial(answer, name=name) for name in ANSWERS})
        if not list_only and (not selected or REFUSALS.keys() & set(selected)):
            invoke([driver, "build", CASES / "Refusal.pr", "--backend-opt", "0", "-o", probe],
                   cwd=tmp, env=clean_env(HOME=tmp, TMPDIR=tmp))
        scenarios({name: partial(isolated, driver, fn) for name, fn in cases.items()},
                  selected, list_only=list_only)
    if not list_only and not selected:
        print("Frontend refusals and both native routes passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    add_selection(parser)
    args = parser.parse_args()
    exercise(args.image, args.cases, list_only=args.list)
