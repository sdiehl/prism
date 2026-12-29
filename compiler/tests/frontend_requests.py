"""Compare a unified driver, its external worker and the Snowdrop wire protocol."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run(args, cwd, stdin=b"", **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    result = subprocess.run(args, cwd=cwd, env=dict(env, HOME=str(cwd), **settings),
                            input=stdin, capture_output=True, timeout=120)
    return result.returncode, result.stdout, result.stderr


def build_requests(driver, root):
    # Stop at the worker so the cross-build test needs neither an SDK nor Zig.
    probe = root / "probe"
    probe.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > request\necho captured >&2\nexit 1\n')
    probe.chmod(0o755)
    runtime = root / "runtime"
    triple = "x86_64-linux-gnu"
    (runtime / triple).mkdir(parents=True)
    for folder in (runtime, runtime / triple):
        for archive in ("libprism_rt.a", "libprism_libm.a"):
            (folder / archive).touch()
    for save in (False, True):
        for general in (False, True):
            name = "machine" + ("-save" if save else "") + ("-general" if general else "")
            options = (["--save-temps"] if save else []) + (["--general"] if general else [])
            for target in ([], ["--target", triple]):
                capture = root / "request"
                capture.unlink(missing_ok=True)
                argv = [driver, "build", "--opt", "2", *options, *target, "Main.pr", "-o", "out"]
                status, _, error = run(argv, root, PRISM_FRONTEND=str(probe),
                                       PRISM_RUNTIME=str(runtime))
                assert status != 0 and b"captured" in error, (argv, error)
                fields = capture.read_text().splitlines()
                assert fields[:4] == [name, "--opt", "2", "--lib"], fields
                assert fields[4] and fields[5:] == ["Main.pr"], fields


def saved_build(driver, root, general, **settings):
    options = ["--general"] if general else []
    output = root / "program"
    paths = [output.with_suffix(ext) for ext in (".core", ".lowered", ".ll")]
    for path in [output, *paths]:
        path.unlink(missing_ok=True)
    argv = [driver, "build", *options, "--save-temps", "Main.pr", "-o", output]
    code, _, err = run(argv, root, **settings)
    assert code == 0, err
    assert run([output], root) == (0, b"42\n", b"")
    return [path.read_bytes() for path in paths]


def check(driver, previous):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, binary in (("current", driver), ("previous", previous)):
            (root / name / "bin").mkdir(parents=True)
            (root / name / "bin/frontend").symlink_to(binary)
        worker = root / "current/bin/frontend"
        old = root / "previous/bin/frontend"
        (root / "Main.pr").write_text("fn main() = println(42)\n")
        build_requests(driver, root)
        session = b"let n = 40\nn + 2\n:q\n"
        repl = run([driver, "repl", "--no-banner"], root, stdin=session)
        assert repl[0] == 0 and b"42" in repl[1], repl
        assert repl == run([previous, "repl", "--no-banner"], root, stdin=session)
        readable = [driver, "dump", "core", "Main.pr"]
        status, text, err = run(readable, root)
        assert status == 0 and text.startswith(b"fn main() =") and b"print(42)" in text, (text, err)
        assert run(readable, root, PRISM_FRONTEND=str(worker)) == (status, text, err)
        assert run([*readable, "--general"], root)[0] != 0
        assert run([driver, "dump", "llvm", "--json", "Main.pr"], root)[0] != 0
        for general in (False, True):
            expected = saved_build(driver, root, general)
            for external in (worker, old):
                assert saved_build(driver, root, general, PRISM_FRONTEND=str(external)) == expected

        for cmd in ("check", "infer", "tokens", "core", "session-core", "expression-core"):
            argv = [cmd, "Main.pr"]
            expected = run([old, *argv], root)
            assert run([worker, *argv], root) == expected, cmd
        for argv in (["machine", "--opt", "3", "--lib", ".", "Main.pr"],
                     ["check", "--lib", ".", "--root", "missing"]):
            expected = run([old, *argv], root)
            assert expected[0] and b"usage:" in expected[2], expected
            assert run([worker, *argv], root) == expected, argv
        for options in (["check", "--no-cache"], ["dump", "core", "--json"], ["dump", "llvm"],
                        ["dump", "--general", "llvm"]):
            args = [driver, *options, "Main.pr"]
            local = run(args, root)
            assert local[0] == 0, (args, local[2])
            for external in (worker, old):
                assert local == run(args, root, PRISM_FRONTEND=str(external)), options


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("snowdrop", type=Path)
    args = parser.parse_args()
    check(args.driver.resolve(), args.snowdrop.resolve())
