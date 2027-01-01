"""Compare checked imports with clean builds. Run IMAGE [--case NAME ...]."""

import argparse
from functools import partial
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from harness import RUN, add_selection, clean_env, replace_once, run, scenarios
from reuse_receipt import clear_history, hit, miss, receipt, verify

SRC = Path(__file__).resolve().parents[1] / "src"
SHARED_PLUS = "fn one() = 1\npub fn plus(x : Int) = x + one()\n"
BOOL_PLUS = "pub fn plus(x : Bool) = if x then 3 else 4\n"
PLUS = "pub fn plus(x : Int) : Int = x + 1\n"
ENTRY = "import Leaf (plus)\nfn main() = println(plus(41))\n"
FORWARD = "import Leaf (answer)\npub fn value() = answer()\n"


class Workspace:
    """One source history and two separate compiler homes."""

    def __init__(self, driver, root):
        self.driver = driver
        self.root = root
        self.env = clean_env(XDG_CACHE_HOME="")
        self.cache = root / "core cache"
        self.leaf = root / "Leaf.pr"
        self.middle = root / "Middle.pr"
        self.main = root / "Main.pr"

    def build(self, cached, *options, backend="llvm", error=False):
        place = self.root / ("warm" if cached else "clean")
        place.mkdir(exist_ok=True)
        out = place / "app"
        files = [out]
        flags = ["--backend", backend, *options]
        if backend == "llvm":
            flags.append("--save-temps")
            files.extend(out.with_suffix(ext) for ext in (".core", ".lowered", ".ll"))
        for file in files:
            file.unlink(missing_ok=True)
        flags.extend(["--reuse-core", self.cache] if cached else ["--no-compiler-cache"])
        command = [self.driver, "build", "Main.pr", "-o", out, *flags]
        if cached:
            clear_history(self.cache)
        proc = run(
            command, cwd=self.root, env=dict(self.env, HOME=str(place)), expect=1 if error else 0
        )
        if error:
            assert not out.exists(), proc
            return proc.returncode, proc.stdout, proc.stderr
        output = run([out], cwd=place, env=self.env, timeout=RUN).stdout
        return proc.stderr, output, {p.name: p.read_bytes() for p in files}

    def seed(self, *names):
        """Warm a predecessor once. Its own scenario already checks the clean build."""
        self.build(True)
        verify(self.cache, miss(*names))

    def reject(self, reason=None):
        failed = self.build(True, error=True)
        baseline = self.build(False, error=True)
        assert failed == baseline, (failed, baseline)
        if reason:
            assert reason in failed[2], failed

    def compare(self, actions, expected, *flags, unused=None, **kwargs):
        message, result, actual = self.build(True, *flags, **kwargs)
        if actions is None:
            # An occupied cache path cannot hold a receipt.
            assert self.cache.is_file() and b"checked import unavailable" in message, message
        else:
            verify(self.cache, actions, unused)
        diagnostics, baseline, wanted = self.build(False, *flags, **kwargs)
        assert b"checked import" not in diagnostics
        assert result == baseline == expected, (result, baseline)
        for key, content in wanted.items():
            assert actual[key] == content, (actions, key)
        return actual

    def graph_status(self):
        return receipt(self.cache)["graph"]


def edit(path, old, new):
    path.write_text(replace_once(path.read_text(), old, new))


def plus_sources(w):
    w.leaf.write_text(PLUS)
    w.main.write_text(ENTRY)


def rebasing(w):
    plus_sources(w)
    before = w.compare(miss("Leaf.plus"), b"42\n")
    (saved,) = w.cache.glob("*.core")
    stamp = saved.stat().st_mtime_ns
    assert before == w.compare(hit("Leaf.plus"), b"42\n")
    # A new local changes the fresh supply. Bound references must be rebased.
    w.main.write_text(replace_once(ENTRY, "println(plus(41))", "let n = 11 in println(plus(n))"))
    w.compare(hit("Leaf.plus"), b"12\n")
    assert saved.stat().st_mtime_ns == stamp
    w.main.write_text(replace_once(ENTRY, "41", "true"))
    w.reject()


def repair(w):
    plus_sources(w)
    w.seed("Leaf.plus")
    (saved,) = w.cache.glob("*.core")
    good = saved.read_bytes()
    w.leaf.write_text(replace_once(PLUS, "+ 1", "+ 2"))
    w.compare(miss("Leaf.plus"), b"43\n")
    (newer,) = set(w.cache.glob("*.core")) - {saved}
    w.leaf.write_text(PLUS)
    unknown = b"prism.checked-import/unknown\n" + good.split(b"\n", 1)[1]
    for damaged in (good[:20], b"\xff", unknown, newer.read_bytes()):
        saved.write_bytes(damaged)
        w.compare(miss("Leaf.plus"), b"42\n")
        assert saved.read_bytes() == good
    w.compare(hit("Leaf.plus"), b"42\n", "--general", "-O0")
    for backend in ("native-stack", "native-scan"):
        w.compare(hit("Leaf.plus"), b"42\n", backend=backend)


def shared_snapshot(w):
    plus_sources(w)
    w.seed("Leaf.plus")
    (saved,) = w.cache.glob("*.core")
    saved.write_bytes(b"bad")
    message, result, _ = w.build(True, "--no-compiler-cache")
    assert b"checked import" not in message and result == b"42\n"
    assert saved.read_bytes() == b"bad"
    w.leaf.write_text(replace_once(PLUS, "+ 1", "+ true"))
    w.reject()
    w.leaf.write_text(SHARED_PLUS)
    w.compare(miss("Leaf.one", "Leaf.plus"), b"42\n")
    w.compare(hit("Leaf.one") | hit("Leaf.plus", kind="body hit"), b"42\n")
    # Both declarations share one snapshot. Losing that snapshot must
    # rebuild both slots and a hit must leave the file untouched.
    (shared,) = set(w.cache.glob("*.core")) - {saved}
    payload = shared.read_bytes()
    shared.write_bytes(payload[:-1])
    w.compare(miss("Leaf.one", "Leaf.plus"), b"42\n")
    assert shared.read_bytes() == payload
    stamp = shared.stat().st_mtime_ns
    w.compare(hit("Leaf.one") | hit("Leaf.plus", kind="body hit"), b"42\n")
    assert shared.stat().st_mtime_ns == stamp
    assert saved.read_bytes() == b"bad"


def boolean_snapshot(w):
    w.main.write_text(ENTRY)
    w.leaf.write_text(SHARED_PLUS)
    w.seed("Leaf.one", "Leaf.plus")
    (previous,) = w.cache.glob("*.core")
    # A one-function module can still fall outside the integer fragment.
    w.leaf.write_text(BOOL_PLUS)
    w.main.write_text(replace_once(ENTRY, "41", "true"))
    message, result, _ = w.build(True, "--explain-cache")
    assert result == b"3\n"
    verify(w.cache, miss("Leaf.plus"))
    (report,) = [json.loads(line) for line in message.splitlines() if line.startswith(b"{")]
    assert report["modules"]["Leaf"]["action"] == "worker"
    assert report["modules"]["Main"]["action"] == "rebuild"
    assert "--reuse-core" in report["request"]["frontend"]
    (boolean,) = set(w.cache.glob("*.core")) - {previous}
    w.compare(hit("Leaf.plus", kind="body hit"), b"3\n")
    boolean.write_bytes(boolean.read_bytes()[:-1])
    w.compare(miss("Leaf.plus"), b"3\n")


def arity(w):
    w.main.write_text(replace_once(ENTRY, "41", "true"))
    w.leaf.write_text(BOOL_PLUS)
    w.seed("Leaf.plus")
    # Check both ends of the parameter vector and the zero-argument case.
    for signature, args, output in [
        ("plus() = 42", "", b"42\n"),
        ("plus(x : Int, y : Int) : Int = y - x", "5, 13", b"8\n"),
    ]:
        w.leaf.write_text(f"pub fn {signature}\n")
        w.main.write_text(replace_once(ENTRY, "41", args))
        w.compare(miss("Leaf.plus"), output)
        w.compare(hit("Leaf.plus"), output)


def polymorphic(w):
    # Reuse the same generic bodies with different instantiations and
    # different numbers of entry binders. Compare every saved representation.
    w.leaf.write_text(
        "pub type Box(a) = Box(a)\n"
        "pub fn wrap(x) = let y = Box(x) in y\n"
        "pub fn unwrap(b) = match b of { Box(x) => x }\n"
        'pub fn emit(x : String) = println(x)\n'
        "pub fn render(x : a) : String given Show(a) = show(x)\n"
        "pub fn pass(f, x) = f(x)\n"
        "pub fn local(x) = let ident = \\(z) -> z in ident(x)\n"
    )
    w.main.write_text(
        "import Leaf (..)\n"
        "fn main() =\n"
        '  emit("hello")\n'
        "  println(render(pass(unwrap, wrap(local(42)))))\n"
    )
    names = ("wrap", "unwrap", "emit", "pass", "local", "render")
    hits = hit(*(f"Leaf.{name}" for name in names), kind="inference hit")
    w.compare(miss(*(f"Leaf.{name}" for name in names)), b"hello\n42\n")
    w.compare(hits, b"hello\n42\n")
    edit(w.main, 'emit("hello")', 'let a = "world"\n  emit(a)')
    w.compare(hits, b"world\n42\n")
    edit(w.main, "local(42)", "local(true)")
    w.compare(hits, b"world\ntrue\n")
    for backend in ("native-stack", "native-scan"):
        w.compare(hits, b"world\ntrue\n", backend=backend)


def coverage(w):
    # The match in a different file becomes incomplete when its input
    # type grows. A prior coverage check cannot survive this layout change.
    kind = w.root / "Kind.pr"
    kind.write_text("pub type Bit = Off | On\n")
    w.leaf.write_text("import Kind (..)\npub fn number(b) = match b of { Off => 0, On => 1 }\n")
    w.main.write_text("import Kind (..)\nimport Leaf (number)\nfn main() = println(number(On))\n")
    w.compare(miss("Leaf.number"), b"1\n")
    w.compare(hit("Leaf.number", kind="body hit"), b"1\n")
    kind.write_text("pub type Bit = Off | On | Unknown\n")
    w.reject(b"non-exhaustive")
    kind.write_text("pub type Bit = Off | On\n")
    w.compare(hit("Leaf.number", kind="body hit"), b"1\n")


def chain(w):
    # A private edit must reach optimization through two unchanged callers.
    bridge = w.root / "Bridge.pr"
    w.leaf.write_text("fn private_value() = 41\npub fn answer() = private_value()\n")
    w.middle.write_text(
        "import Leaf (answer)\npub fn value() = answer()\n"
        "pub fn neighbor(b) = if b then 1 else 2\n"
    )
    bridge.write_text("import Middle (value)\npub fn result() = value()\n")
    w.main.write_text("import Bridge (result)\nfn main() = println(result())\n")
    callers = hit("Middle.value", "Bridge.result")
    first = w.compare(miss("Middle.value", "Bridge.result"), b"41\n")
    w.compare(hit("Leaf.private_value", "Leaf.answer") | callers, b"41\n")
    edit(w.leaf, "41", "57")
    changed = w.compare(miss("Leaf.private_value", "Leaf.answer") | callers, b"57\n")
    assert changed["app"] != first["app"]
    # A body edit can change an inferred type without touching the header.
    # Neither the direct caller nor the transitive caller can keep its Int.
    edit(w.leaf, "57", "true")
    # Replacing one slot must preserve an independent neighbor.
    w.compare(
        miss("Middle.value", "Bridge.result") | hit("Middle.neighbor", kind="body hit"), b"true\n"
    )
    w.compare(hit("Middle.value", "Middle.neighbor", "Bridge.result", kind="body hit"), b"true\n")
    edit(w.main, "result())", "result() + 1)")
    w.reject()
    edit(w.leaf, "true", "41")
    w.compare(callers, b"42\n")

    # Stop a type change at a caller whose result is still Int. Its body
    # needs ordinary checking, but its consumer can keep the old contract.
    edit(w.middle, "= answer()", "= let _ = answer() in 9")
    w.compare(miss("Middle.value") | hit("Bridge.result"), b"10\n")
    edit(w.leaf, "41", "true")
    w.compare(miss("Middle.value") | hit("Bridge.result"), b"10\n")


def subtraction_sources(w):
    w.leaf.write_text("pub fn sub(x : Int, y : Int) = x - y\n")
    w.middle.write_text("import Leaf (sub)\npub fn value(x : Int) = sub(13, x)\n")
    w.main.write_text("import Middle (value)\nfn main() = println(value(5))\n")


def argument_order(w):
    # Replace a cached nullary call with a call that reorders its arguments.
    w.leaf.write_text("pub fn answer() = true\n")
    w.middle.write_text(replace_once(FORWARD, "= answer()", "= let _ = answer() in 9"))
    w.main.write_text("import Middle (value)\nfn main() = println(value())\n")
    w.seed("Middle.value")
    subtraction_sources(w)
    w.compare(miss("Middle.value"), b"8\n")
    edit(w.leaf, "x - y", "y - x")
    w.compare(hit("Middle.value"), b"-8\n")

    # A new effect invalidates the caller even if it still returns Int.
    pure = w.leaf.read_text()
    w.leaf.write_text(replace_once(pure, "y - x", 'let _ = println("effect") in y - x'))
    w.compare(miss("Middle.value"), b"effect\n-8\n")
    w.compare(hit("Middle.value", kind="inference hit"), b"effect\n-8\n")
    w.leaf.write_text(pure)
    w.compare(hit("Middle.value"), b"-8\n")


def generic_sources(w):
    w.middle.write_text(FORWARD)
    generic = "fn pick(x, y) = x\npub fn answer() = pick(2, 7)\n"
    w.leaf.write_text(generic)
    w.main.write_text("import Middle (value)\nfn main() = println(value())\n")
    return generic


def specialization(w):
    # Rebuild specialized code from the new generic body. A monomorphic
    # consumer above it can reuse its checked call.
    subtraction_sources(w)
    edit(w.leaf, "x - y", "y - x")
    w.seed("Middle.value")
    generic = generic_sources(w)
    w.compare(miss("Leaf.pick", "Middle.value"), b"2\n")
    w.leaf.write_text(replace_once(generic, "= x", "= y"))
    w.compare(miss("Leaf.pick") | hit("Middle.value"), b"7\n")


def layout_sources(w):
    w.middle.write_text(FORWARD)
    data = (
        "pub type Level = Low | High deriving (Eq, Ord, Show)\n"
        "pub class Label(a)\n  label : (a) -> String\n"
        "pub instance labelLevel : Label(Level)\n  fn label(_x) = \"one\"\n"
        "pub fn answer() = if Low < High then 2 else 7\n"
    )
    w.main.write_text(
        "import Middle (value)\nimport Leaf (..)\n"
        "fn main() =\n  println(value())\n  println(label(Low))\n"
    )
    w.leaf.write_text(data)
    return data


def layout(w):
    # Warm the unchanged Middle.value call before adding a type and instance.
    generic_sources(w)
    edit(w.leaf, "= x", "= y")
    w.seed("Middle.value")
    # Layout and instance assumptions are pinned across the project. Even
    # a function whose own text is unchanged must lose its old cache key.
    data = layout_sources(w)
    w.compare(miss("Middle.value"), b"2\none\n")
    w.compare(hit("Middle.value"), b"2\none\n")
    data = replace_once(data, "Low | High", "High | Low")
    w.leaf.write_text(data)
    w.compare(miss("Middle.value"), b"7\none\n")
    w.leaf.write_text(replace_once(data, "one", "two"))
    w.compare(miss("Middle.value"), b"7\ntwo\n")


def standard(w):
    # Standard imports work without any project dependencies. Changing
    # reachability must not discard the other slots in Data.List.
    program = "import Data.List (take, drop)\n" "fn main() = println(take(2, [1, 2, 3]))\n"
    w.main.write_text(program)
    w.compare(miss("Data.List.take"), b"[1, 2]\n", unused="Data.List.drop")
    assert w.graph_status() == "miss"
    assert list((w.cache / "std").glob("*.core"))
    assert not list(w.cache.glob("*.core"))
    w.main.write_text(replace_once(program, "take(2", "drop(2"))
    w.compare(miss("Data.List.drop"), b"[3]\n", unused="Data.List.take")
    assert w.graph_status() == "miss"
    w.main.write_text(replace_once(program, "take(2", "take(1"))
    w.compare(hit("Data.List.take"), b"[1]\n", unused="Data.List.drop")
    w.main.write_text(replace_once(program, "take(2", "drop(1"))
    w.compare(hit("Data.List.drop"), b"[2, 3]\n", unused="Data.List.take")
    w.main.write_text(replace_once(program, "[1, 2, 3]", "[true, false]"))
    w.compare(hit("Data.List.take"), b"[true, false]\n", backend="native-scan")


def local_library(w):
    # A standalone image unpacks its library into its private home on first use.
    source = next(
        (w.root / "warm").glob(".cache/prism/embedded/*/lib"), w.driver.parents[1] / "lib"
    )
    if not source.is_dir():
        w.main.write_text("fn main() = ()\n")
        w.build(True)
        (source,) = (w.root / "warm").glob(".cache/prism/embedded/*/lib")
    library = shutil.copytree(source, w.root / "local library")
    w.env["PRISM_LIB"] = str(library)
    (library / "std/Data/Answer.pr").write_text(
        "import Data.SeedValue (seed_value)\npub fn answer() = seed_value()\n"
    )
    return library / "std/Data/SeedValue.pr"


def library_dependency(w):
    # Replace a transitive dependency in place. Its path and its inferred
    # interface stay fixed, but a previously saved caller must see new code.
    w.main.write_text("import Data.List (take)\nfn main() = println(take(2, [true, false]))\n")
    w.seed("Data.List.take")
    provider = local_library(w)
    provider.write_text("pub fn seed_value() = 3\n")
    w.main.write_text("import Data.Answer (answer)\nfn main() = println(answer())\n")
    w.compare(miss("Data.SeedValue.seed_value", "Data.Answer.answer"), b"3\n")
    w.compare(hit("Data.SeedValue.seed_value", "Data.Answer.answer"), b"3\n")
    provider.write_text("pub fn seed_value() = 8\n")
    w.compare(miss("Data.SeedValue.seed_value", "Data.Answer.answer"), b"8\n")
    provider.write_text("pub fn seed_value() = true + 1\n")
    w.reject()
    provider.write_text("pub fn seed_value() = 3\n")
    w.compare(hit("Data.SeedValue.seed_value", "Data.Answer.answer"), b"3\n")


def library_schedule(w):
    # Library planning can skip a declaration, but its local names still
    # occupy slots before the reachable declaration and the next module.
    provider = local_library(w)
    provider.write_text(
        "pub fn unused(n : Int) = let x = n + 2 in let y = x + 3 in y\n"
        "pub fn seed_value() = let x = 6 in x + 1\n"
        "pub fn other(n : Int) = let y = n + 1 in y\n"
    )
    program = (
        "import Data.Answer (answer)\n"
        "import Data.SeedValue (unused)\n"
        "fn main() = println(answer() + 1)\n"
    )
    w.main.write_text(program)
    w.compare(miss("Data.Answer.answer"), b"8\n", unused="Data.SeedValue.unused")
    assert w.graph_status() == "miss"
    w.main.write_text(replace_once(program, "+ 1", "+ 2"))
    w.compare(hit("Data.Answer.answer"), b"9\n", unused="Data.SeedValue.unused")
    assert w.graph_status() == "hit"
    w.compare(hit("Data.Answer.answer"), b"9\n", backend="native-scan")
    w.main.write_text(replace_once(program, "answer() + 1", "unused(4)"))
    w.compare(miss("Data.SeedValue.unused"), b"9\n", unused="Data.Answer.answer")
    assert w.graph_status() == "miss"
    w.compare(hit("Data.SeedValue.unused"), b"9\n", unused="Data.Answer.answer")
    assert w.graph_status() == "hit"
    edit(provider, "x + 3", "x + 4")
    w.compare(miss("Data.SeedValue.unused"), b"10\n")
    assert w.graph_status() == "miss"
    # Skipping resolution cannot conceal errors in the library audit.
    edit(provider, "n + 1", "n + true")
    w.reject()


def arm64(w):
    # A real compiler module with an unchanged body and a new caller.
    # Switch from a warmed library import back to a project module.
    provider = local_library(w)
    provider.write_text("pub fn unused(n : Int) = n + 6\n")
    w.main.write_text("import Data.SeedValue (unused)\nfn main() = println(unused(4))\n")
    w.seed("Data.SeedValue.unused")
    del w.env["PRISM_LIB"]
    machine = w.root / "Machine"
    machine.mkdir()
    source = SRC / "Machine/Arm64.pr"
    (machine / source.name).write_bytes(source.read_bytes())
    caller = "import Machine.Arm64 (add)\nfn main() = println(add(1, 2, 3))\n"
    w.main.write_text(caller)
    w.compare(miss("Machine.Arm64.add"), b"2332229697\n")
    w.main.write_text(replace_once(caller, "1, 2", "1, 3"))
    w.compare(hit("Machine.Arm64.add", kind="body hit"), b"2332229729\n")


def occupied(w):
    # Cache publication must not decide whether a valid program builds.
    data = layout_sources(w)
    reordered = replace_once(data, "Low | High", "High | Low")
    w.leaf.write_text(replace_once(reordered, "one", "two"))
    w.cache.write_text("leave me alone")
    w.compare(None, b"7\ntwo\n")
    assert w.cache.read_text() == "leave me alone"


def recursive(w):
    # One solution owns all the binders in a recursive component. A
    # provider edit with an unchanged interface can keep the solution.
    w.leaf.write_text("pub fn seed() = 41\n")
    cycle = (
        "import Leaf (seed)\n"
        "pub fn even(n) = if n == 0 then seed() else odd(n - 1)\n"
        "pub fn odd(n) = if n == 0 then 7 else even(n - 1)\n"
    )
    w.middle.write_text(cycle)
    w.main.write_text("import Middle (even)\nfn main() = println(even(2))\n")
    misses = miss("Middle.even", "Middle.odd")
    reused = hit("Middle.even", "Middle.odd", kind="inference hit")
    w.compare(misses, b"41\n")
    w.compare(reused, b"41\n")
    w.leaf.write_text("pub fn seed() = 42\n")
    w.compare(reused, b"42\n")
    edit(w.main, "even(2)", "even(3)")
    w.compare(reused, b"7\n")
    w.middle.write_text(replace_once(cycle, "then 7", "then 9"))
    w.compare(misses, b"9\n")
    w.compare(reused, b"9\n")
    w.leaf.write_text("pub fn seed() = true\n")
    w.reject()
    w.leaf.write_text("pub fn seed() = 42\n")
    w.compare(reused, b"9\n")

    # Same headers and imports, different edges. Split the component
    # and then close the cycle again using the PLUS module snapshot.
    w.middle.write_text(replace_once(cycle, "else even(n - 1)", "else seed()"))
    w.compare(misses, b"42\n")
    assert w.graph_status() == "miss"
    w.compare(hit("Middle.even", "Middle.odd", kind="body hit"), b"42\n")
    assert w.graph_status() == "hit"
    w.middle.write_text(cycle)
    w.compare(reused, b"7\n")
    assert w.graph_status() == "miss"


def shared_types(w):
    # Shared type variables must be rebased once for the entire group.
    w.leaf.write_text(
        "pub fn left(n, x) = if n == 0 then x else right(n - 1, x)\n"
        "pub fn right(n, x) = if n == 0 then x else left(n - 1, x)\n"
        "pub fn down(n) = if n == 0 then 0 else down(n - 1)\n"
    )
    w.main.write_text("import Leaf (left, down)\nfn main() = println(left(down(2), 7))\n")
    w.compare(miss("Leaf.left", "Leaf.right", "Leaf.down"), b"7\n")
    w.main.write_text(
        "import Leaf (left, down)\n" "fn main() = let n = down(2) in println(left(n + 3, true))\n"
    )
    w.compare(hit("Leaf.left", "Leaf.right", "Leaf.down", kind="inference hit"), b"true\n")
    (snapshot,) = w.cache.glob("*.core")
    snapshot.write_bytes(snapshot.read_bytes()[:-3])
    w.compare(miss("Leaf.left", "Leaf.right", "Leaf.down"), b"true\n")


def formatter(w):
    # The real formatter has rewritten expressions. Recheck their types
    # before reusing coverage, even when only the caller changed.
    (provider,) = [
        p for p in (SRC / "Syntax/Format").rglob("*.pr") if "pub fn inline_with(" in p.read_text()
    ]
    formatter = provider.relative_to(SRC)
    module = ".".join(formatter.with_suffix("").parts)
    source = provider.read_text()
    target = w.root / formatter
    target.parent.mkdir(parents=True)
    target.write_text(source)
    w.main.write_text(
        "import Syntax.Ast (Sp, EBool)\n"
        "import Syntax.Source (Span)\n"
        "import Syntax.Format.Context (Flat, make_cx)\n"
        f"import {module} (inline_with)\n"
        "fn main() =\n"
        "  let e = Sp { node = EBool(true), span = Span { lo = 0, hi = 0 }, synth = true }\n"
        '  match inline_with(\\(cx, e, i, m) -> \"broken\", make_cx("", []), e, Flat) of\n'
        "    Some(text) => println(text)\n"
        '    None => println("empty")\n'
    )
    functions = [f"{module}.inline_all", f"{module}.inline_with"]
    misses = miss(*functions)
    w.compare(misses, b"true\n")
    edit(w.main, "EBool(true)", "EBool(false)")
    w.compare(hit(*functions, kind="coverage hit"), b"false\n")
    target.write_text(replace_once(source, 'Some("false")', 'Some("no")'))
    w.compare(misses, b"no\n")


def scalars(w):
    # Direct replay must preserve scalar result types, not just the Int inputs.
    ops = [
        ("eq", "=="),
        ("ne", "/="),
        ("lt", "<"),
        ("le", "<="),
        ("gt", ">"),
        ("ge", ">="),
        ("quotient", "/"),
        ("remainder", "%"),
    ]
    w.leaf.write_text(
        "".join(f"pub fn probe_{name}(x : Int) = x {op} 3\n" for name, op in ops)
        + 'pub fn yes() = true\npub fn greeting() = "雪"\n'
    )
    w.main.write_text(
        "import Leaf (..)\nfn main() =\n"
        + "".join(f"  println(probe_{name}(7))\n" for name, _ in ops)
        + "  println(yes())\n  println(greeting())\n"
    )
    expected = "false\ntrue\nfalse\nfalse\ntrue\ntrue\n2\n1\ntrue\n雪\n".encode()
    w.compare(miss("Leaf.probe_eq"), expected)
    w.compare(hit("Leaf.probe_eq"), expected)
    (row,) = [m for m in receipt(w.cache)["modules"] if m["module"] == "Leaf"]
    assert set(row["decisions"].values()) == {"core hit"}, row
    w.compare(hit("Leaf.probe_eq"), expected, backend="native-scan")


def interpolation(w):
    # Interpolation rewrites the expression tree. Recheck its witnesses,
    # then reuse coverage only if the imported interface is unchanged.
    w.leaf.write_text("pub fn seed() = 42\n")
    w.middle.write_text('import Leaf (seed)\npub fn message() = "value {seed()}"\n')
    w.main.write_text("import Middle (message)\nfn main() = println(message())\n")
    w.compare(miss("Middle.message"), b"value 42\n")
    w.leaf.write_text("pub fn seed() = 43\n")
    w.compare(hit("Middle.message", kind="coverage hit"), b"value 43\n")
    (row,) = [m for m in receipt(w.cache)["modules"] if m["module"] == "Middle"]
    assert row["resolution"] == "hit", row
    w.leaf.write_text("pub fn seed() = true\n")
    w.compare(miss("Middle.message"), b"value true\n")
    w.compare(hit("Middle.message", kind="coverage hit"), b"value true\n")
    w.leaf.write_text("pub fn renamed() = 43\n")
    w.reject()


def aliases(w):
    # Alias resolution survives a caller edit and a provider body edit.
    # Changing the import itself must select the new provider.
    w.leaf.write_text("pub fn seed() = 41\n")
    (w.root / "Other.pr").write_text("pub fn seed() = 5\n")
    alias = "import Leaf as A\nimport Other as B\npub fn choose() = A.seed()\n"
    w.middle.write_text(alias)
    w.main.write_text("import Middle (choose)\nfn main() = println(choose())\n")
    w.compare(miss("Middle.choose"), b"41\n")
    w.leaf.write_text("pub fn seed() = 42\n")
    w.compare(hit("Middle.choose"), b"42\n")
    swapped = replace_once(alias, "Leaf as A", "Leaf as B")
    w.middle.write_text(replace_once(swapped, "Other as B", "Other as A"))
    w.compare(miss("Middle.choose"), b"5\n")
    w.compare(hit("Middle.choose"), b"5\n")


def templates(w):
    # Keep the dependency edges fixed while moving the fresh supply. Check
    # matches against the current constructors and compare all emitted files.
    w.leaf.write_text(
        "pub type Parcel = Parcel(Int)\n"
        "pub fn wrap(n : Int) = Parcel(n)\n"
        "pub fn unwrap(p : Parcel) = match p of { Parcel(x) => x + 3 }\n"
        "pub fn choose(n : Int) = let k = n + 2 in if k < 6 then k * 2 else k - 1\n"
        "pub fn paired(n : Int) = (n, n + 1)\n"
    )
    program = "import Leaf (..)\n" "fn main() = println(paired(choose(unwrap(wrap(1)))))\n"
    w.main.write_text(program)
    w.compare(miss("Leaf.choose"), b"(5, 6)\n")
    (graph,) = w.cache.glob("*.graph")
    stamp = graph.stat().st_mtime_ns
    good = graph.read_bytes()
    assert w.graph_status() == "miss"
    hits = hit("Leaf.wrap", "Leaf.unwrap", "Leaf.choose", "Leaf.paired", kind="body hit")
    w.main.write_text(replace_once(program, "wrap(1)", "wrap(2)"))
    w.compare(hits, b"(6, 7)\n")
    assert w.graph_status() == "hit" and stamp == graph.stat().st_mtime_ns
    graph.write_bytes(good[:25])
    w.compare(hits, b"(6, 7)\n")
    assert w.graph_status() == "miss" and graph.read_bytes() == good
    local = replace_once(program, "println(", "let z = 0 in println(")
    w.main.write_text(replace_once(local, "wrap(1)", "wrap(z)"))
    w.compare(hits, b"(10, 11)\n")
    w.compare(hits, b"(10, 11)\n", backend="native-scan")


def template_contracts(w):
    # A provider can change effects without changing graph edges in its
    # caller. Never pair a previous body with new inference evidence.
    w.leaf.write_text("pub fn seed() = 3\n")
    w.middle.write_text("import Leaf (seed)\n" "pub fn value() = let n = seed() in n + 1\n")
    w.main.write_text("import Middle (value)\nfn main() = println(value())\n")
    w.compare(miss("Middle.value"), b"4\n")
    w.compare(hit("Middle.value", kind="body hit"), b"4\n")
    w.leaf.write_text("pub fn seed() = 8\n")
    w.compare(hit("Middle.value", kind="body hit"), b"9\n")
    assert w.graph_status() == "hit"
    w.leaf.write_text('pub fn seed() = let _ = println("effect") in 8\n')
    w.compare(miss("Middle.value"), b"effect\n9\n")
    w.compare(hit("Middle.value", kind="inference hit"), b"effect\n9\n")
    w.leaf.write_text("pub fn seed() = 8\n")
    w.compare(miss("Middle.value"), b"9\n")
    w.compare(hit("Middle.value", kind="body hit"), b"9\n")


def world(w):
    # A local named args shadows the prelude function. Only a free
    # reference can change the world wrapper. Exercise both directions.
    w.leaf.write_text("pub fn seed() = 41\n")
    plain = "let n = seed() in let _ = n + 1 in ()"
    shadow = "let args = seed() in let _ = args + 1 in ()"
    wrapped = "let _ = args() in " + plain
    transitions = (
        (plain, "miss"),
        (plain, "hit"),
        (shadow, "hit"),
        (wrapped, "miss"),
        (wrapped, "hit"),
        (shadow, "miss"),
    )
    for index, (body, status) in enumerate(transitions):
        w.main.write_text(f"import Leaf (seed)\nfn main() = {body}\n")
        decision = hit if index else miss
        w.compare(decision("Leaf.seed"), b"")
        assert w.graph_status() == status, (body, status, w.graph_status())


def certificates(w):
    # Qualified aliases must see the provider's current allocation contract.
    provider = "pub fn copy(n : Int) : Int @ noalloc = n\n"
    w.leaf.write_text(provider)
    w.main.write_text(
        "import Leaf as A\n"
        "fn call(n : Int) : Int @ noalloc = A.copy(n)\n"
        "fn main() = println(call(42))\n"
    )
    w.compare(miss("Leaf.copy"), b"42\n")
    w.compare(hit("Leaf.copy"), b"42\n")
    w.leaf.write_text(replace_once(provider, " @ noalloc", ""))
    w.reject(b"E6076")


CASES = (
    rebasing,
    repair,
    shared_snapshot,
    boolean_snapshot,
    arity,
    polymorphic,
    coverage,
    chain,
    argument_order,
    specialization,
    layout,
    standard,
    library_dependency,
    library_schedule,
    arm64,
    occupied,
    recursive,
    shared_types,
    formatter,
    scalars,
    interpolation,
    aliases,
    templates,
    template_contracts,
    world,
    certificates,
)


def in_workspace(case, driver, root):
    case(Workspace(driver, root))


def cases(driver):
    if not __debug__:
        raise RuntimeError("checked imports require Python assertions. Run without -O.")
    return {case.__name__: partial(in_workspace, case, driver) for case in CASES}


def exercise(driver, root):
    """Run each scenario below the supplied scratch directory."""
    for case in cases(driver).values():
        with TemporaryDirectory(dir=root) as directory:
            case(Path(directory))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    add_selection(parser)
    args = parser.parse_args(argv)
    driver = args.image.resolve() / "bin/prism"
    scenarios(cases(driver), args.cases, list_only=args.list)
    if not args.list and not args.cases:
        print("Checked import reuse agrees with clean builds")


if __name__ == "__main__":
    main()
