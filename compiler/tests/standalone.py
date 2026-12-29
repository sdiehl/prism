"""Exercise the relocated distribution with only native tools on PATH."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = """import Project (..)

fn config() : Project =
  { project("app", "0.1.0")
  | authors = ["A <a@example.com>"]
  , maintainers = ["a@example.com"]
  , license = "MIT"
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


def canonical_locals(text):
    # Loading a file replaces main, changing fresh IDs. Preserve repeated uses.
    ids = {}
    return re.sub(rb"\bv\d+\b", lambda m: b"v%d" % ids.setdefault(m[0], len(ids)), text)


def check(image, work, rebuild):
    prefix = work / "moved distribution"
    shutil.copytree(image, prefix)
    tools = work / "tools"
    tools.mkdir()
    for name in ("clang", "ld", "as", "xcrun", "dsymutil"):
        path = shutil.which(name)
        if path:
            (tools / name).symlink_to(path)
    env = {"HOME": str(work), "TMPDIR": str(work), "LC_ALL": "C",
           "PATH": os.pathsep.join([str(prefix / "bin"), str(tools)])}
    project = work / "small project"
    src = project / "src"
    src.mkdir(parents=True)

    def cli(*args, success=True, extra=None, cwd=project, timeout=240):
        result = subprocess.run(["prism", *args], cwd=cwd, env={**env, **(extra or {})},
                                capture_output=True, timeout=timeout)
        if (result.returncode == 0) != success:
            raise RuntimeError(f"{args}: {result.returncode} {result.stderr[-800:]!r}")
        if not success:
            assert result.stderr
            if args[0] != "bootstrap":
                assert not result.stdout
            return result.stderr
        return result.stdout

    assert b"build" in cli("--help")
    assert b"create-native" in cli("patch", "--help")
    assert b"REPLACEMENT" in cli("patch", "create-native", "--help")
    assert b"KIND" in cli("store", "query", "--help")
    cli("patch", "create-native", "Missing.pr", "f", success=False)
    assert cli("--version").startswith(b"prism ")
    (src / "Main.pr").write_text("import M (answer)\nfn main() = print(answer())\n")
    member = src / "M.pr"
    member.write_text("pub fn answer() = 42\n")
    assert not cli("check")
    core = cli("dump", "core", "--json")
    lowered = cli("dump", "lowered")
    original = subprocess.check_output([prefix / "bin/frontend", "native", "--lib",
                                        prefix / "lib", "src/Main.pr"], cwd=project, env=env)
    assert original == core + lowered and json.loads(core) and json.loads(lowered)
    assert b"@prismfn_main" in cli("dump", "llvm", "--general")
    output = project / "a program"
    for level, answer in (("0", 42), ("2", 43)):
        member.write_text(f"pub fn answer() = {answer}\n")
        cli("build", "-o", output, "-O", level)
        assert subprocess.check_output([output], env=env).strip() == str(answer).encode()
    cli("build", "-o", "src/Main.pr", success=False)
    for command in (["build"], ["test"], ["bootstrap", "--smoke"]):
        for option in ("-O", "--backend-opt"):
            assert option.encode() in cli(*command, option, "9", success=False)
    assert b"-O" in cli("dump", "core", "-O", "9", success=False)
    sample = work / "Optimization.pr"
    shutil.copy2(ROOT / "fixtures/core/Optimization.pr", sample)
    saved = work / "sample"
    cores = set()
    displays = set()
    for n in range(3):
        opt = f"-O{n}"
        cli("build", sample, opt, "--backend-opt", "0", "--save-temps", "-o", saved)
        for phase, suffix in (("core", ".core"), ("lowered", ".lowered"), ("llvm", ".ll")):
            options = ["--json"] if phase == "core" else []
            dumped = cli("dump", phase, sample, "-O", str(n), *options)
            if phase != "llvm":
                dumped = dumped.removesuffix(b"\n")
            assert saved.with_suffix(suffix).read_bytes() == dumped
        wire = saved.with_suffix(".core").read_bytes()
        cores.add(wire)
        readable = cli("dump", "core", sample, opt)
        displays.add(canonical_locals(readable))
        names = [fn["tokens"][0] for fn in json.loads(wire)["functions"]]
        assert re.findall(r"^fn ([^(]+)\(", readable.decode(), re.M) == names
        assert "main" in names and b"print(" in readable
        raw = subprocess.check_output([prefix / "bin/frontend", "readable-core", "--opt",
                                       str(n), "--lib", prefix / "lib", sample], cwd=project, env=env)
        assert raw == readable
        assert subprocess.check_output([saved], env=env) == b"42\n"
    assert len(cores) == len(displays) == 3
    loaded = subprocess.run(["prism", "repl"], input=f":load {sample}\n:core\n:q\n".encode(),
                            cwd=project, env=env, check=True, capture_output=True)
    session = loaded.stdout.split(b"\nok\n", 1)[1].strip()
    assert session and b"fn main(" not in session
    raw_file = cli("dump", "core", sample, "-O0")
    before_main, header, _ = raw_file.partition(b"\n\nfn main() =")
    assert header and canonical_locals(session) == canonical_locals(before_main), (session, raw_file)

    cli("dump", "unknown", success=False)
    cli("build", success=False, extra={"PRISM_CC": "absent-compiler"})
    cli("check", success=False, extra={"PRISM_FRONTEND": "absent-frontend"})
    member.write_text('pub fn answer() = 1 + true\n')
    cli("check", success=False)
    cli("build", success=False)
    assert sorted(p.name for p in project.iterdir()) == ["a program", "src"]
    assert not cli("test")
    assert b"E7204" in cli("test", "--fail-if-no-tests", success=False)
    cli("test", "--timeout-ms", "0", success=False)
    member.write_text("pub fn answer() = 42\n")
    cases = project / "tests" / "nested dir"
    cases.mkdir(parents=True)
    suite = cases / "Cases.pr"
    suite.write_text("""import M (answer)
import Test (expect_equal)
-- test fn ignored() = fail()
fn main() = exit(1)
test fn private_check() = expect_equal(42, answer())
""")
    assert b"1 tests passed" in cli("test")
    audit = tools / "record flags"
    audit.write_text("""#!/bin/sh
echo "$@" >>"${0%/*}/flags"
exec clang "$@"
""")
    audit.chmod(0o755)
    extra = {"PRISM_CC": str(audit)}
    for level in ("0", "1", "2"):
        assert b"1 tests passed" in cli("test", "-O", level, "--backend-opt", "1", extra=extra)
    with suite.open("a") as f:
        f.write("""fn spin(n) = if n == 0 then () else spin(n + 1)
test fn wrong() = expect_equal(1, 2)
test fn early_exit() = exit(0)
test fn timeout() = spin(1)
test fn survivor() = ()
""")
    # Exercise the independent process deadline even on a fast native worker.
    failed = subprocess.run(["prism", "test", "tests", "--timeout-ms", "200", "--max-steps", "10000000000"],
                            cwd=project, env=env, capture_output=True, timeout=120)
    assert failed.returncode == 1 and b"survivor" in failed.stdout
    assert b"DeadlineExceeded" in failed.stderr and b"3 failures across 5 tests" in failed.stderr
    assert not list(project.glob(".prism-tests.*"))
    # A case whose result would be discarded must be refused, not reported ok.
    malformed = project / "Malformed.pr"
    for case, reason in (
        ('bad(x : Int) = expect(1 > 2, "x")', b"test function `bad` must take no parameters"),
        ("main() = ()", b"test function `main` may not be named `main`"),
        ("bad() = expect(1 > 2)", b"E1022"),
        ("bad() = 1 > 2", b"E1022"),
        ("bad() : Int = 3", b"E1022"),
    ):
        malformed.write_text(f"import Test (expect)\ntest fn {case}\n")
        refused = subprocess.run(["prism", "test", malformed.name], cwd=project, env=env,
                                 capture_output=True, timeout=120)
        assert refused.returncode == 1 and reason in refused.stderr, (case, refused.stderr)
        assert b"ok " not in refused.stdout and b"0 tests" in refused.stderr
    malformed.unlink()
    fixture = Path("tests/lowering/cases/BoxedChoice.pr")
    (project / fixture).parent.mkdir(parents=True)
    shutil.copy2(ROOT / fixture, project / fixture)
    for level in ("0", "1", "2"):
        flags = ["-O", level, "--backend-opt", "1"]
        cli("build", fixture, *flags, "--general", "-o", output, extra=extra)
        assert subprocess.check_output([output], env=env) == b"[2, 1]\n"
        assert b"fixture repeatability passed" in cli("bootstrap", "--smoke", *flags, extra=extra)
    assert (tools / "flags").read_text().count("-O1 ") == 12
    repeated = cli("bootstrap", "--smoke")
    assert repeated.count(b"identical ") == 4 and b"fixture repeatability passed" in repeated
    assert b"absent-compiler" in cli("bootstrap", "--smoke", success=False,
                                     extra={"PRISM_CC": "absent-compiler"})
    # Make only the saved lowered artifact differ after code generation.
    mismatch = tools / "different compiler"
    mismatch.write_text("""#!/bin/sh
case "$PWD" in
  */stage3) printf x >>choice.lowered ;;
esac
exec clang "$@"
""")
    mismatch.chmod(0o755)
    failed = cli("bootstrap", "--smoke", success=False, extra={"PRISM_CC": str(mismatch)})
    assert b"first difference at lowered Core" in failed
    # A package is built from its manifest. The typed form is evaluated by the
    # frontend, and a local dependency may still use the TOML form.
    app = work / "packages" / "app"
    for name, source in (("app/src/main.pr", "import Area (area)\nfn main() = print(area(3, 4))\n"),
                         ("area/src/Area.pr", "pub fn area(w, h) = w * h\n"),
                         ("volume/src/Area.pr", "pub fn area(w, h) = w * h * 2\n")):
        (work / "packages" / name).parent.mkdir(parents=True)
        (work / "packages" / name).write_text(source)
    for name in ("area", "volume"):
        (work / "packages" / name / "prism.toml").write_text(PACKAGE % (name, "src/Area.pr"))
    for name, answer in (("area", b"12"), ("volume", b"24")):
        (app / "prism.pr").write_text(MANIFEST % SHAPE % name)
        cli("build", app, "-o", output)
        assert subprocess.check_output([output], env=env).strip() == answer
    # One manifest evaluation per compiler pair, with no reuse across stages.
    pair = app.parent / "pair"
    (pair / "src").mkdir(parents=True)
    for tool in ("Main", "Compiler"):
        shutil.copy2(app / "src/main.pr", pair / f"src/{tool}.pr")
    observer = tools / "observe"
    observer.write_text('#!/bin/sh\necho "$1" >> calls\nexec "$PRISM_HOME/bin/frontend" "$@"\n')
    observer.chmod(0o755)
    for name, answer in (("area", b"12"), ("volume", b"24")):
        (pair / "prism.pr").write_text(MANIFEST % SHAPE % name)
        (pair / "calls").write_text("")
        cli("--bootstrap-tools", cwd=pair, extra={"PRISM_FRONTEND": str(observer)})
        assert (pair / "calls").read_text().splitlines() == ["config", "machine-save", "machine-save"]
        for tool in ("frontend", "compiler"):
            assert subprocess.check_output([pair / tool], env=env).strip() == answer
    # Tests import what the package imports, and a rebuild freezes the package
    # together with the packages it reaches.
    (app / "tests").mkdir()
    (app / "tests/Shape.pr").write_text("import Area (area)\nimport Test (expect_equal)\n"
                                        "test fn dependency() = expect_equal(24, area(3, 4))\n")
    assert b"1 tests passed" in cli("test", cwd=app)
    (app / fixture).parent.mkdir(parents=True)
    shutil.copy2(ROOT / fixture, app / fixture)
    assert b"fixture repeatability passed" in cli("bootstrap", "--smoke", cwd=app)
    frozen = next((app / "target").glob("prism-bootstrap.*")) / "stage3"
    assert (frozen / "app/prism.pr").exists() and (frozen / "volume/src/Area.pr").exists()
    (app / "prism.toml").write_text(PACKAGE % ("app", "src/absent.pr"))
    assert not cli("check", app / "src/main.pr")
    (app / "prism.pr").write_text(MANIFEST % SHAPE % "absent")
    assert b"dependency `shape`" in cli("build", app, "-o", output, success=False)
    (work / "packages/area/prism.toml").write_text(PACKAGE % ("area", "src/Area.pr") + 'app = "../app"\n')
    (app / "prism.pr").write_text(MANIFEST % SHAPE % "area")
    assert b"dependency cycle" in cli("check", app, success=False)
    # A pinned package is read from the bundle in `vendor`, which must hash to
    # the pin the lock records. Nothing beside the package is consulted.
    pinned = work / "alone" / "pinned"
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
    cli("build", pinned, "-o", output)
    assert subprocess.check_output([output], env=env).strip() == b"24"
    assert b"1 tests passed" in cli("test", cwd=pinned)
    (pinned / fixture).parent.mkdir(parents=True)
    shutil.copy2(ROOT / fixture, pinned / fixture)
    assert b"fixture repeatability passed" in cli("bootstrap", "--smoke", cwd=pinned)
    frozen = next((pinned / "target").glob("prism-bootstrap.*")) / "stage3"
    assert (frozen / "prism.lock").exists() and (frozen / "vendor" / bundle.name).exists()
    with held.open("a") as f:
        f.write("pub fn more() = 1\n")
    assert b"hashes to" in cli("check", pinned, success=False)
    held.unlink()
    assert b"no bundle for it" in cli("check", pinned, success=False)
    shutil.copy2(bundle, held)
    (pinned / "prism.lock").unlink()
    assert b"not pinned in prism.lock" in cli("check", pinned, success=False)
    # Use the bundled LLVM package without copying it into the project.
    shutil.copytree(ROOT / "src", project / "compiler", ignore=shutil.ignore_patterns("Stage0.pr", "Data", "Syntax"))
    assert not cli("check", "compiler/Compiler.pr")
    if rebuild:
        successor = work / "next"
        shutil.copytree(prefix, successor)
        for entry, name in (("Compiler", "compiler"), ("Main", "frontend")):
            cli("build", f"compiler/{entry}.pr", "--backend-opt", "0", "-o", successor / "bin" / name)
        env["PATH"] = os.pathsep.join([str(successor / "bin"), str(tools)])
        shutil.copy2(ROOT / "fixtures/core/Choice.pr", project)
        cli("build", "Choice.pr", "-o", output)
        assert subprocess.check_output([output], env=env).strip() == b"42"
    else:
        # Lowering the entire compiler takes several minutes on hosted runners.
        assert b"@prismfn_main" in cli("dump", "llvm", "compiler/Compiler.pr", timeout=900)
    print("standalone checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--rebuild", action="store_true", help="rebuild both tools and run a multishot program")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.prefix, Path(tmp), args.rebuild)
