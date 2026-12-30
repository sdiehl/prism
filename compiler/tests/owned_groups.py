"""Compare optimized and owned function reuse to the ordinary compiler."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(prism, root):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env["HOME"] = str(root)
    cache = root / "owned groups"
    main = root / "Main.pr"
    leaf = root / "Leaf.pr"

    def compare(expected, level="-O0", backend="llvm", *extra):
        extensions = ("", ".core", ".lowered", ".ll") if backend == "llvm" else ("", ".o")
        out = root / "app"
        files = [out.with_suffix(ext) for ext in extensions]

        def build(*flags):
            for f in files:
                f.unlink(missing_ok=True)
            cmd = [prism, "build", level, "--backend", backend, "--save-temps",
                   "--reuse-groups", cache, *extra, *flags, "Main.pr", "-o", out]
            proc = subprocess.run(cmd, cwd=root, env=env, capture_output=True, timeout=120)
            assert proc.returncode == 0, proc
            actual = subprocess.check_output([out], cwd=root, env=env, timeout=10)
            assert actual == expected, (actual, expected)
            return {f.name: f.read_bytes() for f in files}, proc.stderr

        artifacts, log = build("--compiler-stats")
        clean, diagnostics = build("--no-compiler-cache")
        assert b"function groups" not in diagnostics, diagnostics
        for name in clean:
            assert artifacts[name] == clean[name], name
        match = re.search(rb"function groups (\d+) optimized hits (\d+) ownership hits (\d+) write failures 0", log)
        assert match, log
        return tuple(map(int, match.groups()))

    # Passing a caller-owned temporary in tail position revokes the loan
    # on the otherwise unchanged imported function.
    leaf.write_text("pub fn choose(x : I64) : Int = 42\n")
    caller = ("import Leaf (choose)\n"
              "fn call(x : I64) = let n = 2i64 in choose(x)\n"
              "fn main() = println(call(1i64))\n")
    main.write_text(caller)
    blocked = root / "blocked"
    blocked.touch()
    for backend in ("llvm", "native-scan"):
        quiet = root / backend
        for directory, flags in ((quiet, []), (quiet, []), (blocked, []),
                                 (blocked, ["--explain-cache"])):
            out = root / "quiet"
            proc = subprocess.run([prism, "build", "--backend", backend, "--reuse-groups",
                                   directory, *flags, "Main.pr", "-o", out], cwd=root,
                                  env=env, capture_output=True, timeout=120, check=True)
            if flags:
                assert b"function groups bypass: cache unavailable" in proc.stderr, proc
            else:
                assert not proc.stderr, proc
            assert any(quiet.glob("*.group"))
            assert subprocess.check_output([out], cwd=root, env=env, timeout=10) == b"42\n"

    count, optimized, owned = compare(b"42\n")
    assert count > 1 and optimized == owned == 0
    snapshots = sorted(cache.glob("*.group"))
    assert len(snapshots) == count
    stamps = [p.stat().st_mtime_ns for p in snapshots]
    assert compare(b"42\n") == (count, count, count)
    assert stamps == [p.stat().st_mtime_ns for p in snapshots]
    main.write_text(caller.replace("choose(x)", "choose(n)"))
    total, optimized, owned = compare(b"42\n")
    assert 0 < owned < optimized < total, (total, optimized, owned)
    main.write_text(caller)
    assert compare(b"42\n")[2] < count

    # Neither a damaged record nor a valid record at the wrong key is usable.
    record = snapshots[0]
    good = record.read_bytes()
    for damaged in (good[:24], snapshots[1].read_bytes(), good + b"x"):
        record.write_bytes(damaged)
        assert compare(b"42\n")[1:] == (count - 1, count - 1)
        assert record.read_bytes() == good

    # Growing one body changes the old program-wide binder count. The
    # following entries and their loans must still be reusable.
    program = ("fn grow(x : Int) = x + 1\n"
               "fn keep(y : Int) = y * 3\n"
               "fn main() = println(keep(grow(3)))\n")
    main.write_text(program)
    total, _, _ = compare(b"12\n")
    main.write_text(program.replace("x + 1", "(x + 1) * x"))
    assert compare(b"36\n") == (total, total - 1, total - 1)
    assert compare(b"36\n") == (total, total, total)

    # Keep optimized captures and an ADT match across edits, including
    # changes to global literal and closure tables.
    leaf.write_text("pub fn pick(x : Option(Int)) = match x of { Some(n) => n, None => 0 }\n")
    program = ("import Leaf (pick)\nfn use_it(f) = f(Some(41))\n"
               'fn main() = let _ = println("one") in println(use_it(\\(x) -> pick(x) + 1))\n')
    main.write_text(program)
    total, optimized, owned = compare(b"one\n42\n", "-O1", "llvm", "--reuse-core", root / "checked")
    assert optimized == owned == 0
    assert compare(b"one\n42\n", "-O1") == (total, total, total)
    main.write_text(program.replace("one", "two").replace("+ 1", "+ 2"))
    assert compare(b"two\n43\n", "-O1")[2] > 0
    for backend in ("native-scan", "native-stack"):
        assert compare(b"two\n43\n", "-O1", backend)[2] > 0
    compare(b"two\n43\n", "-O2", "llvm", "--general")

    # The edit also precedes a pair of generated callback workers. Keep
    # their symbols fixed even though the global Core supply has shifted.
    callback = (Path(__file__).parent / "optimizer/cases/Callback.pr").read_text()
    program = "fn grow(x : Int) = x + 1\n" + callback.replace("offset = 2", "offset = grow(1)")
    main.write_text(program)
    total, _, _ = compare(b"42\n", "-O1")
    assert b"$callback." in (root / "app.core").read_bytes()
    main.write_text(program.replace("fn grow(x : Int) = x + 1", "fn grow(x : Int) = (x + 1) * x"))
    assert compare(b"42\n", "-O1") == (total, total - 1, total - 1)

    # Force multiple storage batches. An insertion near the start should
    # stop shifting groups at the next boundary selected by a symbol.
    chain = "".join(f"fn f{i}() = f{i - 1}() + 1\n" for i in range(1, 193))
    chain += "fn main() = println(f192())\n"
    main.write_text("fn f0() = 0\n" + chain)
    compare(b"192\n")
    main.write_text("fn extra() = 1\nfn f0() = extra()\n" + chain)
    total, optimized, owned = compare(b"193\n")
    assert total > 2 and total > optimized >= owned > total // 2, (total, optimized, owned)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
    print("Optimized and owned groups agree with clean builds")
