"""Check frontend refusals and observable results in a relocated image."""
import os
import platform
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

CASES = Path(__file__).with_name("faults")
REJECTIONS = {"Duplicate": "E5008", "Incomplete": "E5011", "Escape": "E6061", "EscapeInit": "E6061", "Missing": "E3012"}
# Both the cheap checker and the elaborating path must refuse at the source.
CHECKER = {
    "PathConflict": "E1010",
    "GroupDefault": "E1022",
    "GroupReverse": "E1022",
    "GrowingPlate": "E6070",
    "ImportedStack": "E6084",
    "InstanceMatch": "E4001",
    "NakedBreak": "E5004",
    "NakedContinue": "E5004",
    "FieldTypo": "E4004",
    "OmittedField": "E4009",
    "RepeatedField": "E6000",
    "LambdaType": "E1001",
}
ANSWERS = {
    "Alternatives": b"5\n",
    "BareNone": b"Some(0)\n",
    "ConcreteOption": b"x\n",
    "DirectOperation": b"ok\n",
    "LocalChr": b"42\n",
    "LocalList": b"42\n",
    "LocalPrint": b"101\n",
    "LocalCallback": b"6\n",
    "LoopClosure": b"1\n2\n",
    "Finally": b"released\n6\ncaught\nreleased\n-1\n",
    "ResumeCleanup": b"cleanup\ncleanup\n5\n",
    "Mask": b"23\n",
    "Promoted": b"true\n" * 4,
    "Rounding": b"-3\n-4\n-3\n",
    "ShadowOperation": b"45\n",
    "Shadow": b"42\n7\n",
}


def checker_probes(run, driver, root):
    (root / "Slow.pr").write_bytes((CASES / "Slow.pr.in").read_bytes())
    for name, code in CHECKER.items():
        source = root / f"{name}.pr"
        source.write_bytes((CASES / f"{name}.pr.in").read_bytes())
        for args in (("check",), ("dump", "core")):
            result = run(driver, *args, source)
            if (result.returncode != 1 or f"[{code}]".encode() not in result.stderr
                    or f"{source.name}:".encode() not in result.stderr):
                raise RuntimeError((source.name, code, args, result.returncode, result.stderr[:500]))

    # Imported certificates, disjoint paths, partial patterns and loop-local
    # control effects remain valid when used together.
    for name in ("Safe", "CheckerControl"):
        (root / f"{name}.pr").write_bytes((CASES / f"{name}.pr.in").read_bytes())
    control = root / "CheckerControl.pr"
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


def check_answer(run, driver, file, expected, oracle):
    frontend = driver.with_name("frontend")
    lib = driver.parent.parent / "lib"
    tmp = file.parent
    if oracle:
        report = run(frontend, "observe", "--lib", lib, file)
        lines = b", ".join(expected.splitlines())
        if report.returncode or report.stdout != b"output: [" + lines + b"]\nresult: ()\n":
            raise RuntimeError((file.name, report))
    for level in ("-O0", "-O2"):
        routes = [[], ["--general"]]
        if (oracle or file.stem == "Rounding") and platform.system() == "Darwin" and platform.machine() == "arm64":
            routes.append(["--backend", "native"])
        for flags in routes:
            binary = Path(tmp) / "program"
            built = run(driver, "build", *flags, file, level, "--backend-opt", "0", "-o", binary)
            if built.returncode:
                raise RuntimeError((file.name, level, flags, built))
            result = run(binary)
            if result.returncode or result.stderr or result.stdout != expected:
                raise RuntimeError((file.name, level, flags, result))


def exercise(image):
    driver = image.resolve() / "bin/prism"
    with TemporaryDirectory() as tmp:
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
        env.update(HOME=tmp, TMPDIR=tmp)

        def run(*command):
            return subprocess.run(command, cwd=tmp, capture_output=True, timeout=90, env=env)

        checker_probes(run, driver, Path(tmp))
        for name, code in REJECTIONS.items():
            file = Path(tmp) / f"{name}.pr"
            file.write_bytes((CASES / f"{name}.pr.in").read_bytes())
            result = run(driver, "check", file)
            if result.returncode != 1 or code.encode() not in result.stderr:
                raise RuntimeError((file.name, code, result))
        nested = Path(tmp) / "Nested.pr"
        nested.write_text("fn main() = if true then () else main()\n")
        frontend = image.resolve() / "bin/frontend"
        lib = image.resolve() / "lib"
        problem = run(frontend, "core", "--lib", lib, nested)
        if problem.returncode != 1 or b"Nested.pr:1:34" not in problem.stderr:
            raise RuntimeError(problem)
        for name, expected in ANSWERS.items():
            file = Path(tmp) / f"{name}.pr"
            input_path = CASES / file.name
            if not input_path.exists():
                input_path = CASES / "replay" / (file.name + ".in")
            file.write_bytes(input_path.read_bytes())
            oracle = name in ("LocalCallback", "ShadowOperation", "LoopClosure", "Mask", "Promoted", "Finally", "ResumeCleanup")
            check_answer(run, driver, file, expected, oracle)
    print("Frontend refusals and both native routes passed")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]))
