"""Exercise a real non-tail call, including the linker's debug map."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(prism, root):
    apple = sys.platform == "darwin"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(HOME=str(root), DEBUGINFOD_URLS="")

    def run(*command):
        result = subprocess.run(command, cwd=root, capture_output=True, text=True,
                                env=env, timeout=120)
        assert result.returncode == 0, (command, result.stdout, result.stderr)
        return result.stdout

    (root / "Leaf.pr").write_text("pub fn inner(n : Int) =\n  n + 2\n")
    (root / "Main.pr").write_text(
        "import Leaf (inner)\n"
        "fn outer(n : Int) =\n  inner(n) + 3\n"
        "fn main() =\n  println(outer(37))\n"
    )
    for backend in ("native-scan", "native-stack"):
        command = [prism, "build", "-O0", "--backend", backend, "Main.pr", "-o", "app"]
        run(*command)
        assert run("./app") == "42\n"
        assert "FDE cie=" in run("llvm-dwarfdump", "--eh-frame", "app")
        obj = root / "app.o"
        assert not obj.exists()
        saved = [*command, "--save-temps"]
        run(*saved)
        artifact = obj.read_bytes(), (root / "app").read_bytes()
        obj.unlink()
        run(*saved, "--reuse-core", "imports")
        assert (obj.read_bytes(), (root / "app").read_bytes()) == artifact
        run("llvm-dwarfdump", "--verify", obj)
        frames = run("llvm-dwarfdump", "--eh-frame", obj)
        for op in ("DW_CFA_def_cfa_register", "DW_CFA_remember_state", "DW_CFA_restore_state"):
            assert op in frames, op

        if apple:
            trace = run("/usr/bin/lldb", "-b", "-o", "breakpoint set -f Leaf.pr -l 2",
                        "-o", "run", "-o", "bt", "-o", "continue", "./app")
        else:
            trace = run("gdb", "-nx", "-batch", "-ex", "break Leaf.pr:2", "-ex", "run",
                        "-ex", "bt", "-ex", "continue", "./app")
        for depth, name, location in ((0, "inner", "Leaf.pr:2"), (1, "outer", "Main.pr:3"),
                                      (2, "main", "Main.pr:5")):
            assert re.search(rf"#{depth}\b.*{name}.*{re.escape(location)}\b", trace), trace

        # Mach-O stores the lines in the retained object, ELF in the executable.
        run("llvm-strip", "--strip-debug", "-o", "stripped", obj if apple else "app")
        sections = run("llvm-readobj", "--sections", "stripped")
        assert "debug_line" not in sections and "eh_frame" in sections, sections
        obj.unlink()
        print(f"{backend} unwound inner, outer and main at their source lines")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
