"""Exercise the relocated distribution with only native tools on PATH."""
import argparse
import json
import os
import re
import shutil
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

from harness import BUILD, CAMPAIGN, CHECK, REBUILD, RUN, add_selection, run, scenarios

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = """import Project (..)

fn config() : Project =
  { project("app", "0.1.0")
  | authors = ["A <a@example.com>"]
  , maintainers = ["a@example.com"]
  , license = MIT
  , dependencies = [%s]
  }
"""
SHAPE = 'path_dependency("shape", "../%s")'
PIN = "prism-core-hash-v2"
PACKAGE = """[package]
name = "%s"
version = "0.1.0"
authors = ["A <a@example.com>"]
maintainers = ["a@example.com"]
license = "MIT"

[bin]
entry = "%s"

[dependencies]
"""
FIXTURE = Path("tests/lowering/cases/BoxedChoice.pr")
LEVELS = ("0", "1", "2")
BOOTSTRAP_OK = b"fixture repeatability passed"
# Lowering the entire compiler takes several minutes on hosted runners.
FULL_LOWERING = 900


def canonical_locals(text):
    # Loading a file replaces main, changing fresh IDs. Preserve repeated uses.
    ids = {}
    return re.sub(rb"\bv\d+\b", lambda m: b"v%d" % ids.setdefault(m[0], len(ids)), text)


def equal(actual, expected):
    if actual != expected:
        raise AssertionError(f"expected {repr(expected)[:800]}, got {repr(actual)[:800]}")


def contains(output, fragment):
    if fragment not in output:
        raise AssertionError(f"missing {fragment!r} in {output[:800]!r}")


class Distribution:
    """A moved installation with only the native toolchain on PATH."""

    def __init__(self, image, work):
        self.work = work
        self.prefix = work / "moved distribution"
        shutil.copytree(image, self.prefix)
        self.tools = work / "tools"
        self.tools.mkdir()
        for name in ("clang", "ld", "as", "xcrun", "dsymutil"):
            path = shutil.which(name)
            if path:
                (self.tools / name).symlink_to(path)
        # Deliberately exclude all host variables, even non-PRISM settings.
        self.env = {"HOME": str(work), "TMPDIR": str(work), "LC_ALL": "C",
                    "PATH": os.pathsep.join([str(self.prefix / "bin"), str(self.tools)])}
        self.project = work / "small project"
        self.src = self.project / "src"
        self.src.mkdir(parents=True)
        self.output = self.project / "a program"

    def invoke(self, *args, cwd=None, extra=None, expect=0, timeout=BUILD, input=None):
        return run(["prism", *args], cwd=cwd or self.project,
                   env=self.env | (extra or {}), expect=expect, timeout=timeout, input=input)

    def cli(self, *args, **kwargs):
        return self.invoke(*args, **kwargs).stdout

    def refused(self, *args, **kwargs):
        result = self.invoke(*args, expect=range(1, 256), **kwargs)
        if not result.stderr:
            raise AssertionError(f"{args} failed without a diagnostic")
        if args[0] != "bootstrap":
            equal(result.stdout, b"")
        return result.stderr

    def execute(self, program, *args, timeout=RUN):
        return run([program, *args], cwd=self.project, env=self.env, timeout=timeout).stdout

    def frontend(self, mode, source, *args):
        return self.execute(self.prefix / "bin/frontend", mode, *args, "--lib",
                            self.prefix / "lib", source, timeout=CHECK)

    def small_project(self):
        (self.src / "Main.pr").write_text("import M (answer)\nfn main() = print(answer())\n")
        member = self.src / "M.pr"
        member.write_text("pub fn answer() = 42\n")
        return member

    def script(self, name, body):
        tool = self.tools / name
        tool.write_text("#!/bin/sh\n" + body)
        tool.chmod(0o755)
        return str(tool)


def help_and_version(d):
    contains(d.cli("--help"), b"build")
    contains(d.cli("patch", "--help"), b"create-native")
    contains(d.cli("patch", "create-native", "--help"), b"REPLACEMENT")
    contains(d.cli("store", "query", "--help"), b"KIND")
    d.refused("patch", "create-native", "Missing.pr", "f")
    version = d.cli("--version")
    if not version.startswith(b"prism "):
        raise AssertionError(version)


def native_build(d):
    member = d.small_project()
    equal(d.cli("check"), b"")
    core = d.cli("dump", "core", "--json")
    lowered = d.cli("dump", "lowered")
    equal(d.frontend("native", "src/Main.pr"), core + lowered)
    if not json.loads(core) or not json.loads(lowered):
        raise AssertionError("empty core or lowered dump")
    contains(d.cli("dump", "llvm", "--general"), b"@prismfn_main")
    for level, answer in (("0", 42), ("2", 43)):
        member.write_text(f"pub fn answer() = {answer}\n")
        d.cli("build", "-o", d.output, "-O", level)
        equal(d.execute(d.output).strip(), str(answer).encode())
    d.refused("build", "-o", "src/Main.pr")
    d.refused("dump", "unknown")
    d.refused("build", extra={"PRISM_CC": "absent-compiler"})
    d.refused("check", extra={"PRISM_FRONTEND": "absent-frontend"})
    member.write_text("pub fn answer() = 1 + true\n")
    d.refused("check")
    d.refused("build")
    equal(sorted(p.name for p in d.project.iterdir()), ["a program", "src"])


def invalid_options(d):
    d.small_project()
    for command in (["build"], ["test"], ["bootstrap", "--smoke"]):
        for option in ("-O", "--backend-opt"):
            contains(d.refused(*command, option, "9"), option.encode())
    contains(d.refused("dump", "core", "-O", "9"), b"-O")


def optimization_sample(d):
    return shutil.copy2(ROOT / "fixtures/core/Optimization.pr", d.work)


def optimization_dumps(d):
    sample = optimization_sample(d)
    saved = d.work / "sample"
    cores = set()
    displays = set()
    for level in LEVELS:
        opt = f"-O{level}"
        d.cli("build", sample, opt, "--backend-opt", "0", "--save-temps", "-o", saved)
        for phase, suffix in (("core", ".core"), ("lowered", ".lowered"), ("llvm", ".ll")):
            options = ["--json"] if phase == "core" else []
            dumped = d.cli("dump", phase, sample, "-O", level, *options)
            if phase != "llvm":
                dumped = dumped.removesuffix(b"\n")
            equal(saved.with_suffix(suffix).read_bytes(), dumped)
        wire = saved.with_suffix(".core").read_bytes()
        cores.add(wire)
        readable = d.cli("dump", "core", sample, opt)
        displays.add(canonical_locals(readable))
        names = [fn["tokens"][0] for fn in json.loads(wire)["functions"]]
        equal(re.findall(r"^fn ([^(]+)\(", readable.decode(), re.M), names)
        contains(names, "main")
        contains(readable, b"print(")
        equal(d.frontend("readable-core", sample, "--opt", level), readable)
        equal(d.execute(saved), b"42\n")
    equal((len(cores), len(displays)), (len(LEVELS), len(LEVELS)))


def unwind_tables(d):
    sample = optimization_sample(d)
    out = d.output
    contains(d.refused("build", sample, "--backend", "native", "--unwind-tables"),
             b"--unwind-tables requires the LLVM backend")
    for options in ([], ["--general", "--reuse-core", d.work / "core"],
                    ["--reuse-groups", d.work / "groups"]):
        for tables in (False, True):
            flags = ["--unwind-tables"] if tables else []
            d.cli("build", sample, "--save-temps", *options, *flags, "-o", out)
            lines = out.with_suffix(".ll").read_bytes().splitlines()
            definitions = [line for line in lines if line.startswith(b"define ")]
            declarations = [line for line in lines if line.startswith(b"declare ")]
            if not definitions or not declarations:
                raise AssertionError("missing LLVM functions")
            for line in definitions + declarations:
                contains(line, b" nounwind")
            for line in definitions:
                equal(b" uwtable" in line, tables)
                equal(b'"frame-pointer"="non-leaf"' in line, tables)
            equal(d.execute(out), b"42\n")


def repl_core(d):
    sample = optimization_sample(d)
    loaded = d.cli("repl", input=f":load {sample}\n:core\n:q\n".encode())
    _, ok, session = loaded.partition(b"\nok\n")
    session = session.strip()
    if not ok or not session or b"fn main(" in session:
        raise AssertionError(loaded)
    raw = d.cli("dump", "core", sample, "-O0")
    before_main, header, _ = raw.partition(b"\n\nfn main() =")
    if not header:
        raise AssertionError(raw)
    equal(canonical_locals(session), canonical_locals(before_main))


def no_tests(d):
    d.small_project().write_text("pub fn answer() = 1 + true\n")
    equal(d.cli("test"), b"")
    contains(d.refused("test", "--fail-if-no-tests"), b"E7204")
    d.refused("test", "--timeout-ms", "0")


def test_package(d):
    d.small_project()
    suite = d.project / "tests" / "nested dir" / "Cases.pr"
    suite.parent.mkdir(parents=True)
    suite.write_text("""import M (answer)
import Test (expect_equal)
-- test fn ignored() = fail()
fn main() = exit(1)
test fn private_check() = expect_equal(42, answer())
""")
    return suite


def process_deadline(d):
    suite = test_package(d)
    contains(d.cli("test"), b"1 tests passed")
    with suite.open("a") as f:
        f.write("""fn spin(n) = if n == 0 then () else spin(n + 1)
test fn wrong() = expect_equal(1, 2)
test fn early_exit() = exit(0)
test fn timeout() = spin(1)
test fn survivor() = ()
""")
    # Exercise the independent process deadline even on a fast native worker.
    failed = d.invoke("test", "tests", "--timeout-ms", "200", "--max-steps", "10000000000", expect=1)
    contains(failed.stdout, b"survivor")
    contains(failed.stderr, b"DeadlineExceeded")
    contains(failed.stderr, b"3 failures across 5 tests")
    equal(list(d.project.glob(".prism-tests.*")), [])


def malformed_tests(d):
    malformed = d.project / "Malformed.pr"
    for case, reason in (
        ('bad(x : Int) = expect(1 > 2, "x")', b"test function `bad` must take no parameters"),
        ("main() = ()", b"test function `main` may not be named `main`"),
        ("bad() = expect(1 > 2)", b"E1022"),
        ("bad() = 1 > 2", b"E1022"),
        ("bad() : Int = 3", b"E1022"),
    ):
        malformed.write_text(f"import Test (expect)\ntest fn {case}\n")
        refused = d.invoke("test", malformed.name, expect=1)
        contains(refused.stderr, reason)
        contains(refused.stderr, b"0 tests")
        if b"ok " in refused.stdout:
            raise AssertionError((case, refused.stdout))


def install_fixture(project):
    (project / FIXTURE).parent.mkdir(parents=True)
    shutil.copy2(ROOT / FIXTURE, project / FIXTURE)


def backend_flags(d):
    test_package(d)
    audit = d.script("record flags", """echo "$@" >>"${0%/*}/flags"
exec clang "$@"
""")
    extra = {"PRISM_CC": audit}
    for level in LEVELS:
        contains(d.cli("test", "-O", level, "--backend-opt", "1", extra=extra), b"1 tests passed")
    install_fixture(d.project)
    for level in LEVELS:
        flags = ["-O", level, "--backend-opt", "1"]
        d.cli("build", FIXTURE, *flags, "--general", "-o", d.output, extra=extra)
        equal(d.execute(d.output), b"[2, 1]\n")
        contains(d.cli("bootstrap", "--smoke", *flags, extra=extra), BOOTSTRAP_OK)
    # One test, one general build and two bootstrap stages per level.
    equal((d.tools / "flags").read_text().count("-O1 "), 4 * len(LEVELS))


def bootstrap_smoke(d):
    install_fixture(d.project)
    repeated = d.cli("bootstrap", "--smoke")
    equal(repeated.count(b"identical "), 4)
    contains(repeated, BOOTSTRAP_OK)
    contains(d.refused("bootstrap", "--smoke", extra={"PRISM_CC": "absent-compiler"}), b"absent-compiler")
    # Make only the saved lowered artifact differ after code generation.
    mismatch = d.script("different compiler", """case "$PWD" in
  */stage3) printf x >>choice.lowered ;;
esac
exec clang "$@"
""")
    failed = d.refused("bootstrap", "--smoke", extra={"PRISM_CC": mismatch})
    contains(failed, b"first difference at lowered Core")


def local_package(d):
    packages = d.work / "packages"
    for name, source in (("app/src/main.pr", "import Area (area)\nfn main() = print(area(3, 4))\n"),
                         ("area/src/Area.pr", "pub fn area(w, h) = w * h\n"),
                         ("volume/src/Area.pr", "pub fn area(w, h) = w * h * 2\n")):
        (packages / name).parent.mkdir(parents=True)
        (packages / name).write_text(source)
    for name in ("area", "volume"):
        (packages / name / "prism.toml").write_text(PACKAGE % (name, "src/Area.pr"))
    return packages / "app"


def local_dependencies(d):
    app = local_package(d)
    for name, answer in (("area", b"12"), ("volume", b"24")):
        (app / "prism.pr").write_text(MANIFEST % SHAPE % name)
        d.cli("build", app, "-o", d.output)
        equal(d.execute(d.output).strip(), answer)
    (app / "prism.toml").write_text(PACKAGE % ("app", "src/absent.pr"))
    equal(d.cli("check", app / "src/main.pr"), b"")
    (app / "prism.pr").write_text(MANIFEST % SHAPE % "absent")
    contains(d.refused("build", app, "-o", d.output), b"dependency `shape`")
    (app.parent / "area/prism.toml").write_text(PACKAGE % ("area", "src/Area.pr") + 'app = "../app"\n')
    (app / "prism.pr").write_text(MANIFEST % SHAPE % "area")
    contains(d.refused("check", app), b"dependency cycle")


def compiler_pair(d):
    # One manifest evaluation per compiler pair, with no reuse across stages.
    app = local_package(d)
    pair = app.parent / "pair"
    (pair / "src").mkdir(parents=True)
    for tool in ("Main", "Compiler"):
        shutil.copy2(app / "src/main.pr", pair / f"src/{tool}.pr")
    observer = d.script("observe", 'echo "$1" >> calls\nexec "$PRISM_HOME/bin/frontend" "$@"\n')
    for name, answer in (("area", b"12"), ("volume", b"24")):
        (pair / "prism.pr").write_text(MANIFEST % SHAPE % name)
        (pair / "calls").write_text("")
        d.cli("--bootstrap-tools", cwd=pair, extra={"PRISM_FRONTEND": observer})
        equal((pair / "calls").read_text().splitlines(), ["config", "machine-save", "machine-save"])
        for tool in ("frontend", "compiler"):
            equal(d.execute(pair / tool).strip(), answer)


def frozen_package(d, package):
    contains(d.cli("test", cwd=package), b"1 tests passed")
    install_fixture(package)
    contains(d.cli("bootstrap", "--smoke", cwd=package), BOOTSTRAP_OK)
    [snapshot] = (package / "target").glob("prism-bootstrap.*")
    return snapshot / "stage3"


def freeze_local(d):
    app = local_package(d)
    (app / "prism.pr").write_text(MANIFEST % SHAPE % "volume")
    (app / "tests").mkdir()
    (app / "tests/Shape.pr").write_text("import Area (area)\nimport Test (expect_equal)\n"
                                        "test fn dependency() = expect_equal(24, area(3, 4))\n")
    frozen = frozen_package(d, app)
    if not (frozen / "app/prism.pr").exists() or not (frozen / "volume/src/Area.pr").exists():
        raise AssertionError(f"missing local dependency or manifest in {frozen}")


def pinned_dependency(d):
    pinned = d.work / "alone" / "pinned"
    bundle = next((ROOT / "fixtures/vendor").glob("*.bundle"))
    held = pinned / "vendor" / bundle.name
    for name, source in (("src/main.pr", "import Solid (volume)\nfn main() = print(volume(2, 3, 4))\n"),
                         ("tests/Solid.pr", "import Solid (volume)\nimport Test (expect_equal)\n"
                                            "test fn pin() = expect_equal(24, volume(2, 3, 4))\n"),
                         ("prism.pr", MANIFEST % f'pinned_dependency("solid", "{PIN}:{bundle.stem}")'),
                         ("prism.lock", f"prism-lock\tv2\nsolid\t{PIN}\t{bundle.stem}\thash {bundle.stem}\n")):
        (pinned / name).parent.mkdir(parents=True, exist_ok=True)
        (pinned / name).write_text(source)
    held.parent.mkdir()
    shutil.copy2(bundle, held)
    d.cli("build", pinned, "-o", d.output)
    equal(d.execute(d.output).strip(), b"24")
    frozen = frozen_package(d, pinned)
    if not (frozen / "prism.lock").exists() or not (frozen / "vendor" / bundle.name).exists():
        raise AssertionError(f"missing lock or bundle in {frozen}")
    with held.open("a") as f:
        f.write("pub fn more() = 1\n")
    contains(d.refused("check", pinned), b"hashes to")
    held.unlink()
    contains(d.refused("check", pinned), b"no bundle for it")
    shutil.copy2(bundle, held)
    (pinned / "prism.lock").unlink()
    contains(d.refused("check", pinned), b"not pinned in prism.lock")


def compiler_sources(d):
    # Use the bundled LLVM package without copying it into the project.
    shutil.copytree(ROOT / "src", d.project / "compiler", ignore=shutil.ignore_patterns("Stage0.pr", "Data", "Syntax"))
    equal(d.cli("check", "compiler/Compiler.pr", timeout=CAMPAIGN), b"")


def lower_compiler(d):
    compiler_sources(d)
    contains(d.cli("dump", "llvm", "compiler/Compiler.pr", timeout=FULL_LOWERING), b"@prismfn_main")


def rebuild_compiler(d):
    compiler_sources(d)
    successor = d.work / "next"
    shutil.copytree(d.prefix, successor)
    for entry, name in (("Compiler", "compiler"), ("Main", "frontend")):
        d.cli("build", f"compiler/{entry}.pr", "--backend-opt", "0", "-o", successor / "bin" / name, timeout=REBUILD)
    d.env["PATH"] = os.pathsep.join([str(successor / "bin"), str(d.tools)])
    shutil.copy2(ROOT / "fixtures/core/Choice.pr", d.project)
    d.cli("build", "Choice.pr", "-o", d.output)
    equal(d.execute(d.output).strip(), b"42")


CASES = (
    help_and_version, native_build, invalid_options, optimization_dumps, unwind_tables, repl_core,
    no_tests, process_deadline, malformed_tests, backend_flags, bootstrap_smoke,
    local_dependencies, compiler_pair, freeze_local, pinned_dependency,
)


def check(image, work, rebuild, selected=(), *, list_only=False):
    """Keep programmatic callers' isolated distributions under their scratch root."""
    def exercise(case, root):
        if work is None:
            case(Distribution(image, root))
        else:
            with TemporaryDirectory(dir=work) as tmp:
                case(Distribution(image, Path(tmp).resolve()))

    compiler_case = rebuild_compiler if rebuild else lower_compiler
    cases = {case.__name__: partial(exercise, case) for case in (*CASES, compiler_case)}
    scenarios(cases, selected, list_only=list_only)
    if not list_only:
        print("standalone checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--rebuild", action="store_true", help="rebuild both tools and run a multishot program")
    add_selection(parser)
    args = parser.parse_args()
    check(args.prefix, None, args.rebuild, args.cases, list_only=args.list)
