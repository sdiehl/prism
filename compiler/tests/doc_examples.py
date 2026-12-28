"""Integration checks for the example runner using a temporary mdBook input."""
import json
import re
from html import unescape
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

RUNNER = Path(__file__).resolve().parents[1] / "scripts/doc_examples.py"
CODE = """```prism,mod=Data.List
# let n = 41
n + 1
```
```output
42
```
"""
MODES = """```prism,no_run
fn main() = println("never executed")
```
```prism,compile_fail
fn main() : Int = true
```
```prism,ignore
invalid
```
"""


def check(image, cache):
    def book(body, cached=True, jobs=3):
        chapter = dict(path="examples.md", content=body, sub_items=[])
        request = [{}, {"sections": [{"Chapter": chapter}]}]
        result = subprocess.run([sys.executable, RUNNER, "--mdbook", "--image", image,
                                 "--jobs", str(jobs), *(["--cache", cache] if cached else [])], text=True, input=json.dumps(request),
                                capture_output=True, env=dict(os.environ, PRISM_MDBOOK_STRICT="1"),
                                timeout=60)
        if result.returncode == 0 and MODES in body:
            html = json.loads(result.stdout)["sections"][0]["Chapter"]["content"]
            assert "data-prism-source=" in html and "import Data.List" in html
            assert "language-prism cfail" in html and "# let n" not in html
        return result

    cold = book(CODE + CODE + MODES)
    assert cold.returncode == 0 and "2 checks, 1 runs, 0 cached" in cold.stderr, cold
    html = json.loads(cold.stdout)["sections"][0]["Chapter"]["content"]
    assert html.count("data-typespans=") == 3 and "prism-type-span" in html
    assert "language-prism ignore" in html
    utf = book('```prism\n# let n = 1\nlet x = "漢"\nn + n\n```\n')
    assert utf.returncode == 0, utf
    html = json.loads(utf.stdout)["sections"][0]["Chapter"]["content"]
    data = json.loads(unescape(re.search('data-typespans="([^"]+)"', html)[1]))
    assert data["format"] == "prism-typespans-v1"
    visible = 'let x = "漢"\nn + n'.encode()
    names = [s for s in data["spans"] if visible[s["start"]:s["end"]] == b"n"]
    assert len(names) == 2 and all(s["type"] == "Int" for s in names), data
    path = book("""```prism,mod=Path
let p = relative(["docs", "index.md"])
path_eq(mappend(mempty(), p), p) && path_eq(mappend(p, mempty()), p)
```
```output
true
```
""")
    assert path.returncode == 0, path
    missing = book('```prism\nmappend("a", "b")\n```\n')
    assert missing.returncode == 1 and "unbound name mappend" in missing.stderr, missing
    once = 'fn apply(f : ((Int) -> Int) @ once, n : Int) : Int = '
    assert book("```prism\n" + once + "if n == 0 then f(1) else f(n)\n```\n").returncode == 0
    twice = book("```prism\n" + once + "f(f(n))\n```\n")
    assert twice.returncode == 1 and "E6059" in twice.stderr, twice
    warm = book(CODE + MODES)
    assert warm.returncode == 0 and "0 checks, 0 runs, 3 cached" in warm.stderr, warm
    uncached = book(CODE + MODES, cached=False, jobs=1)
    assert uncached.returncode == 0 and uncached.stdout == warm.stdout, uncached
    mixed = book(CODE + CODE.split("```output")[0])
    assert mixed.returncode == 0 and "0 checks, 0 runs, 1 cached" in mixed.stderr, mixed
    volatile = CODE.replace("prism,", "prism,no_cache,")
    for _ in range(2):
        fresh = book(volatile)
        assert fresh.returncode == 0 and "1 runs, 0 cached" in fresh.stderr, fresh
    edited = book(CODE + MODES + """```prism,mod=Json
[JInt(2), JBool(true)]
```
```output
[Json.JInt(2), Json.JBool(true)]
```
""")
    assert edited.returncode == 0 and "0 checks, 1 runs, 3 cached" in edited.stderr, edited
    wrapped = book(CODE + MODES + """```prism
newtype Count = Count(Int)
type Box = Box(Int)
fn main() = (Count(2), Box(3))
```
```output
(2, Box(3))
```
""")
    assert wrapped.returncode == 0, wrapped
    mismatch = book(CODE + CODE.replace("42", "43"))
    assert mismatch.returncode == 1 and "1 cached" in mismatch.stderr, mismatch
    assert "examples.md:9: expected" in mismatch.stderr, mismatch
    fresh_mismatch = book(CODE + CODE.replace("42", "43"), cached=False)
    assert fresh_mismatch.stderr.splitlines()[1:] == mismatch.stderr.splitlines()[1:]
    wrong = book(MODES.replace("true", "42"))
    assert wrong.returncode == 1 and "compile_fail got ok" in wrong.stderr, wrong
    broken = book(MODES.replace('println("never executed")', 'missing_function()'))
    assert broken.returncode == 1 and "check got rejected" in broken.stderr, broken


def dependencies(image, tmp):
    env = dict(os.environ, PRISM_MDBOOK_STRICT="1")
    env.pop("PRISM_DOC_REFERENCE", None)
    sources = tmp / "modules"
    sources.mkdir()
    leaf = sources / "Leaf.pr"
    leaf.write_text("pub fn answer() = 42\n")
    (sources / "Wrapper.pr").write_text("import Leaf (answer)\npub fn value() = answer()\n")
    docs = tmp / "src/stdlib"
    docs.mkdir(parents=True)
    (docs / "page.md").write_text("```prism,mod=Wrapper\nvalue()\n```\n```output\n42\n```\n")
    chapter = dict(name="API", path="stdlib/index.md", content="- [Page](./page.md)", sub_items=[])
    request = [{"root": str(tmp)}, {"items": [{"Chapter": chapter}]}]

    def build():
        return subprocess.run([sys.executable, RUNNER, "--mdbook", "--image", image,
                               "--cache", tmp / "cache", "--modules", sources],
                              text=True, input=json.dumps(request), capture_output=True,
                              env=env, timeout=60)

    cold = build()
    assert cold.returncode == 0 and "1 runs" in cold.stderr, cold
    page = json.loads(cold.stdout)["items"][0]["Chapter"]["sub_items"][0]["Chapter"]
    assert 'class="prism-modules"' in page["content"] and "import Wrapper" in page["content"]
    assert "1 cached" in build().stderr
    (sources / "Unrelated.pr").write_text("pub fn other() = 0\n")
    assert "1 cached" in build().stderr
    receipt, = (tmp / "cache").glob("*/*")
    receipt.write_text("truncated")
    repaired = build()
    assert repaired.returncode == 0 and "1 runs" in repaired.stderr, repaired
    leaf.write_text("pub fn answer() = 43\n")
    stale = build()
    assert stale.returncode == 1 and "expected" in stale.stderr and "43" in stale.stderr, stale


def scheduling(tmp):
    # Interleave two package contexts. A slow first case must still be
    # reported first, and a timed-out run must never poison the cache.
    image = tmp / "scheduler"
    tool = image / "bin/frontend"
    tool.parent.mkdir(parents=True)
    (image / "lib/std").mkdir(parents=True)
    (image / "lib/prelude.pr").write_text("")
    tool.write_text("""#!/bin/sh
if grep -q slow Main.pr; then exec sleep 5; fi
echo '{"output":"0","spans":[]}'
""")
    tool.chmod(0o755)
    chapters = []
    for path, name in [("packages/a/x.md", "slow"), ("b.md", "second"), ("packages/a/y.md", "third")]:
        body = f"```prism\n{name}()\n```\n```output\n1\n```\n"
        chapters.append({"Chapter": dict(path=path, content=body, sub_items=[])})
    request = json.dumps([{}, {"items": chapters}])

    def build():
        result = subprocess.run([sys.executable, RUNNER, "--mdbook", "--image", image,
                                 "--cache", image / "cache", "--jobs", "2", "--timeout", "0.5"],
                                text=True, input=request, capture_output=True, timeout=10,
                                env=dict(os.environ, PRISM_MDBOOK_STRICT="1"))
        assert result.returncode == 1, result
        errors = result.stderr.splitlines()
        assert "x.md:2: run got error: timeout" in errors[1], errors
        assert "b.md:2: expected" in errors[2] and "y.md:2: expected" in errors[3], errors
        return errors[0]

    assert "3 runs, 0 cached" in build()
    assert "1 runs, 2 cached" in build()
    (image / "lib/prelude.pr").write_text("-- changed")
    assert "3 runs, 0 cached" in build()
    (image / "runtime").mkdir()
    (image / "runtime/runtime.a").write_bytes(b"updated")
    assert "3 runs, 0 cached" in build()
    tool.write_text(tool.read_text() + "# rebuilt\n")
    assert "3 runs, 0 cached" in build()


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        scheduling(Path(directory))
        check(Path(sys.argv[1]).resolve(), directory)
        dependencies(Path(sys.argv[1]).resolve(), Path(directory))
    print("example checks passed")
