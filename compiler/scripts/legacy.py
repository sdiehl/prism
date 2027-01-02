"""Run the pinned v39 compiler against the current compiler sources."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from build import ROOT, FRONT, stage_reference
import seed
import legacy_solver
import legacy_fixtures


def stage_project(project):
    # v39 silently ignores a manifest it cannot evaluate. Its Project.license
    # takes a string. Keep the real lock and every package identity intact.
    manifest = (ROOT / "prism.pr").read_text()
    if manifest.count("license = MIT") != 1:
        raise ValueError("unexpected compiler license, check the v39 projection")
    (project / "prism.pr").write_text(manifest.replace("license = MIT", 'license = "MIT"'))
    shutil.copyfile(ROOT / "prism.lock", project / "prism.lock")
    shutil.copytree(ROOT / "vendor", project / "vendor")
    stage_reference(project / "src")


def stage_test_entries(src):
    # v39 opens every module as a root during test discovery. Five private
    # helpers then collide with prelude class methods. Keep all roots and
    # tests, changing only these private declarations and direct calls.
    for module, name, expected in (
        ("Machine/Debug", "children", 3),
        ("Compiler/Lean/Plan", "children", 9),
        ("Execution/Session", "rebuild", 2),
        ("Lower/Loop", "bind", 8),
        ("Lower/Loop", "pure", 5),
    ):
        path = src / (module + ".pr")
        text = path.read_text()
        renamed = "legacy_" + name
        pattern = re.compile(r"\b" + name + r"(?=\()")
        uses = [line for line in text.splitlines() if pattern.search(line)]
        if (renamed in text or text.count("\nfn " + name + "(") != 1
                or any('"' in line or "--" in line or "." + name + "(" in line for line in uses)
                or len(pattern.findall(text)) != expected):
            raise ValueError(f"check v39 test projection for {module}.{name}")
        path.write_text(pattern.sub(renamed, text))

    # The v39 specializer assigns the Refusal row of the enclosing
    # operation to the pure concat_map worker when its result is nested.
    plan = src / "Compiler/Lean/Plan.pr"
    text = plan.read_text()
    for binding, call, line in (
        ("requests", "concat_map(signatures, fs)", "  let ops = reverse(foldl(add_request"),
        ("referenced", "concat_map(references, fs)", "  let ds = reverse("),
    ):
        text = legacy_solver.replace(text, call, binding)
        text = legacy_solver.replace(text, line, f"  let {binding} = {call}\n{line}")
    plan.write_text(text)


def stage_tests(compiler, project):
    stage_test_entries(project / "src")
    shutil.copytree(ROOT / "tests", project / "tests")
    shutil.copytree(ROOT / "fixtures", project / "fixtures")
    legacy_fixtures.classify(compiler, project)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler")
    parser.add_argument("suite", choices=("build", "duplicates", "tests"))
    args = parser.parse_args()
    compiler = Path(shutil.which(args.compiler) or args.compiler).resolve(strict=True)
    seed.verify(compiler)
    with TemporaryDirectory() as folder:
        project = Path(folder)
        stage_project(project)

        def run(*cmd):
            subprocess.run(cmd, cwd=project, check=True)

        if args.suite == "build":
            legacy_solver.stage(project / "src")
            FRONT.parent.mkdir(exist_ok=True)
            run(compiler, "src/Main.pr", "-o", FRONT)
        elif args.suite == "duplicates":
            run(sys.executable, ROOT / "tests/differential/dupes.py", compiler)
        else:
            stage_tests(compiler, project)
            for case in ("Declarations", "TypedLowering", "ExecutionOracle", "OptimizerMetamorphic"):
                run(compiler, "test", f"tests/verification/{case}.pr")
            run(compiler, "test", "--fail-if-no-tests")


if __name__ == "__main__":
    main()
