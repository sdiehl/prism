"""Installed diagnostics use byte spans from the files the checker read."""
import json
import os
import pty
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(image, work):
    env = dict(os.environ, PRISM_HOME="", HOME=str(work), PRISM_CC="/usr/bin/false")
    for key in ("PRISM_CHECK_CACHE", "PRISM_LIB", "PRISM_FRONTEND", "PRISM_WARN_SHADOWING"):
        env.pop(key, None)

    def run(*args):
        return subprocess.run([image / "bin/prism", *args, "Main.pr"], cwd=work, env=env,
                              text=True, capture_output=True, timeout=120)

    def tty(no_color, status):
        master, slave = pty.openpty()
        try:
            result = subprocess.run([image / "bin/prism", "check", "Main.pr"], cwd=work,
                                    env=dict(env, TERM="xterm", NO_COLOR=no_color),
                                    stdout=subprocess.PIPE, stderr=slave, timeout=120)
            # On macOS closing the last slave discards pending bytes.
            os.set_blocking(master, False)
            data = bytearray()
            while chunk := os.read(master, 4096):
                data.extend(chunk)
        except BlockingIOError:
            pass
        finally:
            os.close(slave)
            os.close(master)
        assert result.returncode == status and not result.stdout, result
        return data.decode().replace("\r\n", "\n")

    def failure(command):
        result = run(command, "--json")
        assert result.returncode == 1 and not result.stderr, result
        diagnostic, = json.loads(result.stdout)
        assert diagnostic["schema"] == "prism.diagnostic/1"
        return diagnostic

    leaf = work / "Leaf.pr"
    main = work / "Main.pr"
    main.write_text("""fn f(x : Int) : Int = g(x)
fn g(x : Int) : Int = if x == 0 then "oops" else f(x - 1)
fn main() = println(f(2))
""")
    mutual = failure("check")
    assert mutual["code"] == "E1022" and mutual["primary"]["line"] == 2, mutual
    assert mutual["primary"]["column"] == 38, mutual

    main.write_text("""class Size(a)
  size : (a) -> Int
instance sizeList : Size([a]) given Size(a)
  fn size(_xs) = 0
alias Deep(a) = [[[[[[a]]]]]]
fn go(x : Deep(Deep(Deep(Deep(Deep(Deep(Int))))))) : Int = size(x)
fn main() = println(1)
""")
    depth = failure("check")
    assert depth["code"] == "E3008" and depth["primary"]["line"] == 6, depth
    assert "instance resolution too deep for Size" in depth["message"], depth

    leaf.write_text("pub fn get_value() = true\n")
    main.write_text("import Leaf (get_value)\nfn main() : Int = get_value()\n")
    mismatch = failure("check")
    assert mismatch == {
        "schema": "prism.diagnostic/1", "code": "E1022",
        "message": 'Main.main: type mismatch: expected Int, got Bool',
        "primary": {"file": "Main.pr", "line": 2, "column": 19, "start": 42, "end": 53},
        "secondary": {"file": "./Leaf.pr", "line": 1, "column": 5, "start": 4, "end": 25},
    }, mismatch
    terminal = run("check")
    assert terminal.returncode == 1 and "╭─[ Main.pr:2:19 ]" in terminal.stderr
    assert "╭─[ ./Leaf.pr:1:5 ]" in terminal.stderr
    assert "expected Int, got Bool" in terminal.stderr
    assert "Proc.Exited" not in terminal.stderr and "Solve.Mismatch" not in terminal.stderr
    def golden(name, source, status, code, title, color):
        main.write_text(source)
        expected = (Path(__file__).parent / "diagnostics" / (name + ".txt")).read_text()
        colored = expected.replace(title, f"\x1b[1;{color}m{title}\x1b[0m", 1)
        for flags in [("--no-cache",), (), ()]:
            result = run("check", *flags)
            assert result.returncode == status and not result.stdout, result
            assert result.stderr == expected, repr(result.stderr)
        assert tty("", status) == colored
        assert tty("1", status) == expected
        machine = run("check", "--json")
        assert machine.returncode == status and not machine.stderr, machine
        diag, = json.loads(machine.stdout)
        assert diag["schema"] == "prism.diagnostic/1" and diag["code"] == code
        for forbidden in ("\x1b", "Solve.", "Proc.", "at bytes"):
            assert forbidden not in str(diag["message"]), diag
        for site in ("primary", "secondary"):
            span = diag[site]
            assert span["file"] == "Main.pr"
            prefix = source.encode()[:span["start"]].decode()
            assert span["line"] == prefix.count("\n") + 1
            assert span["column"] == len(prefix.split("\n")[-1].encode()) + 1
        return diag

    bad = golden("mismatch", 'fn main() : Int = "oops"\n', 1, "E1022", "error[E1022]", 31)
    assert "expected Int, got String" in bad["message"]
    assert (bad["primary"]["start"], bad["primary"]["end"]) == (18, 24)
    assert (bad["secondary"]["start"], bad["secondary"]["end"]) == (12, 15)
    main.write_text("import Data.Vec (..)\nfn main() = vzip(vsingle(1), vempty())\n")
    dimension = failure("check")
    assert dimension["code"] == "E1998" and dimension["primary"]["line"] == 2, dimension
    shadow = golden("shadow", "fn args() : Int = 1\nfn f(args : Int) : Int = args\n",
                    0, "W0001", "warning[W0001]", 33)
    assert shadow["severity"] == "warning"
    assert (shadow["primary"]["start"], shadow["primary"]["end"]) == (25, 29)
    assert (shadow["secondary"]["start"], shadow["secondary"]["end"]) == (3, 7)
    assert not run("check", "--no-warn-shadowing").stderr
    assert json.loads(run("check", "--json", "--no-warn-shadowing").stdout) == []
    main.write_text("fn f(map : Int) : Int = map\nfn main() = let map = 3 in println(f(map))\n")
    cold = run("check", "--no-cache")
    assert cold.returncode == 0 and cold.stderr.count("`map` shadows global") == 2, cold
    assert "Main.pr:1:6" in cold.stderr and "Main.pr:2:17" in cold.stderr, cold
    assert "╰─ here" in cold.stderr and "─┬─" in cold.stderr, cold
    for _ in range(2):
        cached = run("check")
        assert cached.returncode == 0 and cached.stderr == cold.stderr, cached
    assert not run("check", "--no-warn-shadowing").stderr
    main.write_text("import Leaf (get_value)\nfn main() = get_value() + 1\n")
    overloaded = failure("check")
    assert overloaded["code"] == "E3012" and overloaded["secondary"] == mismatch["secondary"]
    span = overloaded["primary"]
    assert main.read_bytes()[span["start"]:span["end"]] == b"get_value() + 1"
    leaf.write_text("-- λ\npub fn get_value() = unknown_name\n")
    scope = failure("check")
    span = scope["primary"]
    assert scope["code"] == "E2000" and span["file"] == "./Leaf.pr", scope
    assert leaf.read_bytes()[span["start"]:span["end"]] == b"unknown_name"
    # A public library body that cannot resolve has no exported scheme.
    # The diagnostic must point at the body, not at its import.
    library = shutil.copytree(Path(__file__).resolve().parents[2] / "lib", work / "lib")
    bad = library / "std/Data/Bad.pr"
    bad.write_bytes(leaf.read_bytes())
    main.write_text("import Data.Bad (get_value)\nfn main() = get_value() + 1\n")
    env["PRISM_LIB"] = str(library)
    broken = failure("check")
    at = broken["primary"]
    assert broken["code"] == "E2000" and Path(at["file"]) == bad, broken
    assert bad.read_bytes()[at["start"]:at["end"]] == b"unknown_name"
    del env["PRISM_LIB"]
    main.write_text("import Leaf (get_value)\nfn main() = get_value() + 1\n")
    # A parse error in an import must keep the imported source and byte range.
    leaf.write_text("-- λ\npub fn get_value() = )\n")
    syntax = failure("check")
    at = syntax["primary"]
    assert syntax["code"] == "E7100" and at["file"] == "./Leaf.pr", syntax
    assert (at["line"], at["column"]) == (2, 22)
    assert leaf.read_bytes()[at["start"]:at["end"]] == b")"
    imported = run("check")
    assert imported.returncode == 1 and "./Leaf.pr:2:22" in imported.stderr
    assert "at bytes" not in imported.stderr and "found `)`" in imported.stderr
    main.write_text('fn main() = "oops\n')
    broken = failure("check")
    assert broken["code"] == "E7100" and "unterminated string" in broken["message"]
    assert broken["primary"]["column"] == 13
    for opts in [(), ("--no-cache",)]:
        text = run("check", *opts)
        assert text.returncode == 1 and "Main.pr:1:13" in text.stderr
        assert "unterminated string literal" in text.stderr and "at bytes" not in text.stderr
    for literal in ("9223372036854775808i64", "-9223372036854775809i64", "18446744073709551616u64"):
        main.write_text(f"fn main() = println({literal})\n")
        err = failure("check")
        span = err["primary"]
        assert err["code"] == "E1005", err
        assert main.read_bytes()[span["start"]:span["end"]] == literal.encode(), err
    main.write_text("fn main() = println((-9223372036854775808i64, 18446744073709551615u64))\n")
    assert json.loads(run("check", "--json").stdout) == []
    main.write_text("fn main() = 42\n")
    assert json.loads(run("check", "--json").stdout) == []
    link = failure("build")
    assert link == {"schema": "prism.diagnostic/1", "code": "E7400",
                    "message": "/usr/bin/false exited with status 1",
                    "primary": None, "secondary": None}, link
    assert not (work / "a.out").exists()


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
    print("diagnostic snapshots passed")
