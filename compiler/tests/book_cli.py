"""Run the compiler chapter's CLI tour in a fresh, isolated workspace."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

CHAPTER = Path(__file__).resolve().parents[2] / "docs/src/compiler.md"


def tour(prism, root):
    chapter = CHAPTER.read_text().split("## 27. Command-Line Interface")[1]
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env.update(HOME=str(root), TMPDIR=str(root), XDG_CACHE_HOME=str(root / "cache"))

    def run(command, status=0, diagnostic=None):
        # Only execute fixed argument lists, never shell text from the book.
        p = subprocess.run([prism, *shlex.split(command)], cwd=root, env=env,
                           stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
        assert p.returncode == status, (command, p.returncode, p.stdout, p.stderr)
        if diagnostic:
            assert diagnostic in p.stderr, (command, p.stderr)
        return p.stdout

    def example(name):
        section = chapter.split(f"`{name}.pr`", 1)[1]
        source = re.search(r"^```prism[^\n]*\n(.*?)^```", section, re.M | re.S)[1]
        (root / f"{name}.pr").write_text(source)
        return source

    def documented(command, expected=None):
        line = f"prism {command}"
        assert line in chapter, f"missing worked command: {line}"
        out = run(command)
        if expected is not None:
            assert out == expected, (line, out, expected)
        return out

    source = example("Main")
    example("Arithmetic")
    answer = "42\n"
    documented("check Main.pr", "")
    documented("run Main.pr", answer)
    documented("build Main.pr -o hello")
    assert subprocess.check_output([root / "hello"], cwd=root, env=env, text=True, timeout=10) == answer
    assert "1 tests passed" in documented("test Arithmetic.pr")
    assert "main ! IO" in documented("why-effect main IO Main.pr")
    replacement = re.search(r"Put `(fn inc[^\n`]+)` in `Replacement.pr`", chapter)[1]
    (root / "Replacement.pr").write_text(replacement + "\n")
    patch = documented("patch create Main.pr inc Replacement.pr")
    assert json.loads(patch)["replacement"]["name"] == "inc"
    assert (root / "Main.pr").read_text() == source

    documented("exec interpret Main.pr", answer)
    documented("run --record demo.trace Main.pr", answer)
    assert (root / "demo.trace").stat().st_size
    documented("exec replay Main.pr demo.trace", answer)
    documented("run Main.pr --record lineage.trace --lineage run.prl", answer)
    assert (root / "lineage.trace").stat().st_size and (root / "run.prl").stat().st_size
    graph = documented("lineage show run.prl")
    assert "lineage Main.pr" in graph and "trace:" in graph
    assert "lineage verified" in documented("lineage verify run.prl")
    assert "verified by replay" in run("lineage verify --replay run.prl")
    generation = documented("store produce objects Main.pr").strip()
    assert re.fullmatch(r"objects/[0-9a-f]{64}", generation), generation
    assert "dependencies def inc" in run(f"store read {generation} main")
    for backend in ("native-stack", "native-scan"):
        documented(f"run --backend {backend} Main.pr", answer)

    widget = example("Widget")
    error, = json.loads(run("check Widget.pr --json", status=1))
    assert error["code"] == "E1021" and "typed hole ?answer" in error["message"]
    site = error["primary"]
    assert widget.encode()[site["start"]:site["end"]] == b"?answer"
    suggestion = chapter.split("$ prism check Widget.pr --at-hole\n")[1].split("```")[0]
    documented("check Widget.pr --at-hole", suggestion)
    documented("synth Widget.pr --at-hole answer --limit 3", suggestion)
    hole, = json.loads(run("check Widget.pr --at-hole --json"))
    assert (hole["expected"], hole["fillable_with"]) == ("Widget", "base")
    assert (hole["start"], hole["end"]) == (site["start"], site["end"])
    documented("run --defer-holes Widget.pr", "")
    reached = widget.replace("fn main() = ()", "fn main() = let _picked = pick(Widget(1)) in ()")
    (root / "Reached.pr").write_text(reached)
    run("run --defer-holes Reached.pr", status=1, diagnostic="fatal: deferred hole ?answer")
    assert (root / "Widget.pr").read_text() == widget
    documented("check Widget.pr --at-hole --fill", suggestion)
    assert (root / "Widget.pr").read_text() == widget.replace("?answer", "base")
    assert run("check Widget.pr") == ""
    print("Compiler tour passed including replay, lineage and checked hole filling")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("book CLI checks require assertions")
    with TemporaryDirectory() as tmp:
        tour(Path(sys.argv[1]).absolute(), Path(tmp))
