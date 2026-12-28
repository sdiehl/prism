"""Exercise the installed developer commands outside any source checkout."""
import errno
import os
import pty
import select
import signal
import subprocess
import sys
import termios
import time
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent / "differential"))
from workflows import CASES, SOURCE, execute, valid


def check_repl(fd, until):
    assert b"prism interactive compiler" in until()
    os.write(fd, b"let kept = 41\r")
    until()
    os.write(fd, b"let discarded = ")
    until(b"discarded = ")
    os.write(fd, b"\x03")
    until()
    os.write(fd, b"\x03")
    until()
    os.write(fd, b"kept + 1\r")
    assert b"\r\n42 : Int\r\n" in until()
    os.write(fd, b'let _ = println("waiting") in read_line()\r')
    until(b"\r\nwaiting\r\n")
    os.write(fd, b"\x03")
    until()
    os.write(fd, b"kept + 2\r")
    assert b"\r\n43 : Int\r\n" in until()
    # Recall, replace the last digit and submit. Completion works on
    # the current session without persisting any history in HOME.
    os.write(fd, b"\x1b[A\x7f3\r")
    assert b"\r\n44 : Int\r\n" in until()
    os.write(fd, b"ke\t + 4\r")
    assert b"\r\n45 : Int\r\n" in until()
    os.write(fd, b":he\t\r")
    assert b"Enter a declaration" in until()
    os.write(fd, b"\x04")


def check_editor(fd, until):
    until(b"first> ")
    os.write(fd, b"blocking\r")
    assert b"\r\nblocking\r\n" in until(b"second> ")
    os.write(fd, b"async\r")
    until(b"\r\nasync\r\n")


def terminal_session(driver, root, env, exercise_input=check_repl, args=("repl",)):
    """Send terminal control characters to the actual foreground group."""
    pid, fd = pty.fork()
    if pid == 0:
        # Background shells can pass SIG_IGN through exec. A new foreground
        # terminal session must deliver Ctrl-C to the guest reading stdin.
        signal.signal(signal.SIGINT, signal.SIG_DFL)
        termios.tcsetwinsize(0, (24, 80))
        os.chdir(root)
        os.execve(driver, [str(driver), *args], env)

    def until(marker=b"\x1b[?2004hprism> "):
        buf = b""
        end = time.monotonic() + 60
        while marker not in buf:
            if not select.select([fd], [], [], max(0, end - time.monotonic()))[0]:
                raise AssertionError(("prompt timeout", buf))
            chunk = os.read(fd, 4096)
            if not chunk:
                raise AssertionError(("premature EOF", buf))
            buf += chunk
        return buf

    try:
        exercise_input(fd, until)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            done, status = os.waitpid(pid, os.WNOHANG)
            if done:
                pid = None
                assert os.waitstatus_to_exitcode(status) == 0
                break
            # Drain the terminal echo while the session leader closes its tty.
            if select.select([fd], [], [], 0.05)[0]:
                try:
                    os.read(fd, 4096)
                except OSError as e:
                    if e.errno != errno.EIO:
                        raise
        else:
            raise AssertionError("terminal session did not exit")
    finally:
        if pid:
            try:
                os.killpg(pid, signal.SIGKILL)
            except (PermissionError, ProcessLookupError):
                pass
            os.waitpid(pid, os.WNOHANG)
        os.close(fd)


def interpreter_sessions(invoke, banner):
    """Compare full live transcripts with the external compiler disabled."""
    fixtures = Path(__file__).with_name("repl")
    for script in sorted(fixtures.glob("*.repl")):
        result = invoke("repl", stdin=script.read_text(), extra={"PRISM_CC": "/usr/bin/false"})
        expected = banner + "\n" + script.with_suffix(".stdout").read_text()
        assert result.stdout == expected, (script, result)
        errors = script.with_suffix(".stderr")
        assert result.stderr == (errors.read_text() if errors.exists() else ""), (script, result)

    ranges = invoke("repl", stdin=(fixtures / "range.in").read_text(),
                    extra={"PRISM_CC": "/usr/bin/false"})
    assert not ranges.stderr and "999, 1000] : List(Int)" in ranges.stdout, ranges
    assert ranges.stdout.endswith("1000 : Int\n"), ranges

    source = (fixtures / "backend.in").read_text()
    forced = invoke("repl", stdin=source, extra={"PRISM_CC": "/usr/bin/false"})
    assert forced.stderr and "3 : Int" not in forced.stdout and "4 : Int" in forced.stdout, forced
    chosen = invoke("repl", stdin=source)
    assert not chosen.stderr and "3 : Int" in chosen.stdout and "4 : Int" in chosen.stdout, chosen
    assert "backend      llvm" in chosen.stdout and "backend      interpreter" in chosen.stdout, chosen

    # A live Int can exceed the tagged payload even when it fits a signed word.
    numbers = [123456789012345678901234567890, (1 << 63) - 1, -(1 << 62) - 1]
    names = ["huge", "high", "low"]
    lines = [f"let {name} = {value}" for name, value in zip(names, numbers)]
    lines.extend([":set backend llvm", *names, ":q"])
    transferred = invoke("repl", stdin="\n".join(lines) + "\n")
    expected = [f"{value} : Int" for value in numbers]
    assert not transferred.stderr and transferred.stdout.splitlines() == [
        banner, *expected, *expected,
    ], transferred

    bindings = invoke("repl", stdin=(fixtures / "backend-bindings.in").read_text())
    assert bindings.stdout.splitlines() == [
        banner, "once", "5 : Int ! {IO}", "<function> : (Int) -> Int", "7 : Int",
        "<function> : (Int) -> Int", "9 : Int", '(Some(1), "hi") : (Option(Int), String)',
        "ok", "9 : Int", "8 : Int", "9 : Int", "11 : Int", '(Some(1), "hi") : (Option(Int), String)',
    ], bindings
    # An explicit show(g) belongs to the user. Only the generated renderer
    # may fall back when the solver cannot discharge its Show obligation.
    assert bindings.stderr.count("error[") == 1 and "E3012" in bindings.stderr, bindings
    assert "<repl>" in bindings.stderr and "Session.pr" not in bindings.stderr, bindings


def cross_refusals(invoke, root, file):
    linux = "x86_64-linux-gnu"
    for args, status, message in (
            (("build", file, "--target", "mips-linux-gnu"), 1, "unknown target mips-linux-gnu"),
            (("build", file, "--target", linux, "--backend", "native"), 1,
             "--target requires the llvm backend, not native"),
            (("build", file, "--target", linux, "--backend", "wasm"), 1,
             "--target requires the llvm backend, not wasm"),
            (("build", file, "--sysroot", root), 1, "--sysroot requires --target"),
            (("run", file, "--target", linux), 2, f"not {linux}"),
            (("test", file, f"--target={linux}"), 2, f"not {linux}")):
        assert message in invoke(*args, status=status).stderr, (args, message)
    p = invoke("build", file, "--target", linux, status=1, extra={"PRISM_RUNTIME": str(root)})
    assert f"missing {linux} runtime archives in {root}/{linux}" in p.stderr, p
    # Arguments after the delimiter belong to the program.
    assert invoke("run", file, "--", "--target", linux).stdout == "--target\n"


def exercise(image):
    driver = image.resolve() / "bin/prism"
    for case in CASES:
        # Use the installed renderer to prepare the current and stale docs.
        result = execute(driver, case, driver)
        if not valid(case, result):
            raise RuntimeError((case.argv, case.label, result))

    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        scratch = root / "compiler's temporary files"
        scratch.mkdir()
        env = dict(PATH=os.environ["PATH"], HOME=str(root), TMPDIR=str(scratch))

        def invoke(*args, stdin="", status=0, extra=None):
            p = subprocess.run([driver, *args], cwd=root, env=env | (extra or {}), input=stdin,
                               capture_output=True, text=True, timeout=120)
            if p.returncode != status or list(scratch.glob("prism-session.*")):
                raise RuntimeError((args, p.returncode, p.stderr, list(scratch.iterdir())))
            return p

        file = root / "Main.pr"
        file.write_text("fn main() =\n  println(arg(0))\n  eprintln(read_line())\n  exit(7)\n")
        word = "'a b' $(echo expanded) --help"
        p = invoke("run", file, "--", word, stdin="hello\n", status=7)
        if p.stdout != word + "\n" or p.stderr != "hello\n":
            raise RuntimeError(p)
        file.write_text("fn main() = println(arg(0))\n")
        cross_refusals(invoke, root, file)
        file.write_text("fn main() = 42\n")
        if "result: 42" not in invoke("report", file).stdout:
            raise RuntimeError("report discarded main's result")
        file.write_text(SOURCE)
        lines = ["import Data.List (reverse)", "reverse([1, 2])",
                 "let x = 21", ":type x", ":type println(x)", "no_such_name", "x + 1", "exit(7)",
                 "x + 2", ":load Main.pr", "twice(21)", ":reload", "twice(22)", ":q"]
        p = invoke("repl", stdin="\n".join(lines) + "\n")
        for line in ("[2, 1] : List(Int)", "x : Int", "22 : Int", "23 : Int", "42 : Int", "44 : Int"):
            if line not in p.stdout.splitlines():
                raise RuntimeError(p)
        if "Unit ! {IO" not in p.stdout:
            raise RuntimeError(p)
        if "no_such_name" not in p.stderr or "program exited 7" not in p.stderr:
            raise RuntimeError(p)
        p = invoke("repl", stdin="\n  \t \r\nlet kept = 41\n\nkept + 1")
        assert p.stdout.splitlines()[1:] == ["41 : Int", "42 : Int"], p
        assert not p.stderr, p
        banner = invoke("--version").stdout.strip() + " | :help for commands"
        assert invoke("repl").stdout == banner + "\n"
        interpreter_sessions(invoke, banner)
        lines = [
            "let x = 3", "fn bump(n) = n + 1", ":t bump", ":info List", "Some(3)", "it",
            ":load Main.pr", ":reload", "bump(twice(x))", "println(42)", ":q",
        ]
        result = invoke("repl", "--no-banner", stdin="\n".join(lines) + "\n")
        assert not result.stderr and result.stdout.splitlines() == [
            banner, "3 : Int", "ok", "bump : (Int) -> Int", "type List(a) = Nil | Cons",
            "Some(3) : Option(Int)", "Some(3) : Option(Int)", "ok", "ok", "7 : Int",
            "42", "() : Unit ! {IO}",
        ], result
        lines = ["None", "it", "Ok(3)", "it", "type Shade = Red | Blue deriving (Show)",
                 "Red", "it", ":info Shade", ":q"]
        result = invoke("repl", stdin="\n".join(lines) + "\n")
        assert not result.stderr and result.stdout.splitlines() == [
            banner, "None : forall a. Option(a)", "None : forall a. Option(a)",
            "Ok(3) : forall a. Result(Int, a)", "Ok(3) : forall a. Result(Int, a)",
            "ok", "Red : Shade", "Red : Shade", "type Shade = Red | Blue",
        ], result
        lines = ["fn apply_one(f, x) = f(x)", ":t apply_one", ":q"]
        result = invoke("repl", stdin="\n".join(lines) + "\n")
        assert not result.stderr and result.stdout.splitlines()[2] == (
            "apply_one : forall e0 a b. ((a) -> b ! {| e0}, a) -> b ! {| e0}"
        ), result
        lines = ["type Custom = Example(Int)", ":{", "instance customShow : Show(Custom)",
                 '  fn show(x) = "custom"', ":}", "Example(2)", "it", ":q"]
        result = invoke("repl", stdin="\n".join(lines) + "\n")
        assert not result.stderr and result.stdout.endswith("custom : Custom\n" * 2), result
        p = invoke("repl", stdin="read_line()\n" + word + "\n")
        assert word in p.stdout and " : String ! {Console" in p.stdout, p
        session = ":k List\n:{\nfn twice(x) =\n  x + x\n:}\n:info twice\n:t twice(2)\ntwice(20)\nit + 2\n:set +e\n1\n:set -t\n7\n:q\n"
        direct = invoke(stdin=session)
        explicit = invoke("repl", "--no-banner", stdin=session)
        assert direct.stdout == explicit.stdout and not direct.stderr and not explicit.stderr, (direct, explicit)
        for expected in ["List : * -> *", "twice : (Int) -> Int", "40 : Int", "42 : Int", "1 : Int ! {}", "\n7\n"]:
            assert expected in direct.stdout, direct
        p = invoke("repl", stdin=":b Data.List\n:ex E1022\n:core 1\n:q\n")
        assert not p.stderr and "Data.List.reverse" in p.stdout and "E1022" in p.stdout and "return 1" in p.stdout, p
        assert "$lower." not in p.stdout and "prism.typed-core/" not in p.stdout, p
        p = invoke("repl", stdin=":help\n:set\n:browse\nfn local_probe() = 3\nlet live_probe = Some(local_probe())\n:browse\n:core\n:q\n")
        assert not p.stderr, p
        lines = [line.strip() for line in p.stdout.splitlines()]
        for item in (":type ", ":browse ", ":core ", ":load ", ":quit ", "+t ", "+e ", "+s ", "+h "):
            assert any(line.startswith(item) for line in lines), (item, p)
        assert sum(line.startswith("map : ") for line in lines) == 2, p
        assert "live_probe : Option(Int)" in lines, p
        assert "local_probe : () -> Int" in lines and "fn local_probe() =" in lines, p
        terminal_session(driver, root, env)
        editor = root / "editor"
        fixture = Path(__file__).resolve().parent / "repl/Terminal.pr"
        invoke("build", fixture, "-o", editor)
        terminal_session(editor, root, env, check_editor, ())
        assert not list(scratch.glob("prism-session.*"))
    print("Installed developer commands passed")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]))
