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

        artifacts, log = build()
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


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
    print("Optimized and owned groups agree with clean builds")
