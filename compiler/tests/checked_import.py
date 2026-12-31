"""Exercise an opt-in checked import against a separate forced-clean build."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(driver, root):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env["XDG_CACHE_HOME"] = ""
    cache = root / "core cache"
    leaf = root / "Leaf.pr"
    main = root / "Main.pr"
    original = "pub fn plus(x : Int) : Int = x + 1\n"
    entry = "import Leaf (plus)\nfn main() = println(plus(41))\n"
    leaf.write_text(original)
    main.write_text(entry)

    def build(cached, *options, backend="llvm", error=False):
        place = root / ("warm" if cached else "clean")
        place.mkdir(exist_ok=True)
        out = place / "app"
        files = [out]
        flags = ["--backend", backend, *options]
        if backend == "llvm":
            flags.append("--save-temps")
            files.extend(out.with_suffix(ext) for ext in (".core", ".lowered", ".ll"))
        for file in files:
            file.unlink(missing_ok=True)
        flags.extend(["--reuse-core", cache] if cached else ["--no-compiler-cache"])
        command = [driver, "build", "Main.pr", "-o", out, *flags]
        proc = subprocess.run(command, cwd=root, capture_output=True,
                              env=dict(env, HOME=str(place)), timeout=120)
        if error:
            assert proc.returncode and not out.exists(), proc
            return proc.returncode, proc.stdout, proc.stderr
        assert proc.returncode == 0, proc
        output = subprocess.check_output([out], cwd=place, env=env, timeout=15)
        return proc.stderr, output, {p.name: p.read_bytes() for p in files}

    def compare(reason, expected, *flags, unused=None, **kwargs):
        message, result, actual = build(True, *flags, **kwargs)
        for decision in reason.split(", "):
            assert f"checked import {decision}".encode() in message, (decision, message)
        if unused:
            assert unused.encode() not in message, message
        diagnostics, baseline, wanted = build(False, *flags, **kwargs)
        assert b"checked import" not in diagnostics
        assert result == baseline == expected, (result, baseline)
        for key, content in wanted.items():
            assert actual[key] == content, (reason, key)
        return actual

    def graph_status():
        history, = cache.glob("reuse-*.json")
        return json.loads(history.read_text())["graph"]

    before = compare("miss Leaf.plus", b"42\n")
    saved, = cache.glob("*.core")
    good = saved.read_bytes()
    stamp = saved.stat().st_mtime_ns
    assert before == compare("hit Leaf.plus", b"42\n")
    # A new local changes the fresh supply. Bound references must be rebased.
    main.write_text(entry.replace("println(plus(41))", "let n = 11 in println(plus(n))"))
    compare("hit Leaf.plus", b"12\n")
    assert saved.stat().st_mtime_ns == stamp
    main.write_text(entry.replace("41", "true"))
    assert build(True, error=True) == build(False, error=True)
    main.write_text(entry)
    leaf.write_text(original.replace("+ 1", "+ 2"))
    compare("miss Leaf.plus", b"43\n")
    newer, = set(cache.glob("*.core")) - {saved}
    leaf.write_text(original)
    unknown = b"prism.checked-import/unknown\n" + good.split(b"\n", 1)[1]
    for damaged in (good[:20], b"\xff", unknown, newer.read_bytes()):
        saved.write_bytes(damaged)
        compare("miss Leaf.plus", b"42\n")
        assert saved.read_bytes() == good
    compare("hit Leaf.plus", b"42\n", "--general", "-O0")
    for backend in ("native-stack", "native-scan"):
        compare("hit Leaf.plus", b"42\n", backend=backend)
    saved.write_bytes(b"bad")
    message, result, _ = build(True, "--no-compiler-cache")
    assert b"checked import" not in message and result == b"42\n"
    assert saved.read_bytes() == b"bad"
    leaf.write_text(original.replace("+ 1", "+ true"))
    assert build(True, error=True) == build(False, error=True)
    leaf.write_text("fn one() = 1\npub fn plus(x : Int) = x + one()\n")
    compare("miss Leaf.one, miss Leaf.plus", b"42\n")
    compare("hit Leaf.one, hit Leaf.plus (body)", b"42\n")
    prior = set(cache.glob("*.core"))
    # Both declarations share one snapshot. Losing that snapshot must
    # rebuild both slots and a hit must leave the file untouched.
    shared, = prior - {saved, newer}
    payload = shared.read_bytes()
    shared.write_bytes(payload[:-1])
    compare("miss Leaf.one, miss Leaf.plus", b"42\n")
    assert shared.read_bytes() == payload
    stamp = shared.stat().st_mtime_ns
    compare("hit Leaf.one, hit Leaf.plus (body)", b"42\n")
    assert shared.stat().st_mtime_ns == stamp
    assert saved.read_bytes() == b"bad"
    # A one-function module can still fall outside the integer fragment.
    leaf.write_text("pub fn plus(x : Bool) = if x then 3 else 4\n")
    main.write_text(entry.replace("41", "true"))
    message, result, _ = build(True, "--explain-cache")
    assert result == b"3\n" and b"checked import miss Leaf.plus" in message
    report, = [json.loads(line) for line in message.splitlines() if line.startswith(b"{")]
    assert report["modules"]["Leaf"]["action"] == "worker"
    assert report["modules"]["Main"]["action"] == "rebuild"
    assert "--reuse-core" in report["request"]["frontend"]
    boolean, = set(cache.glob("*.core")) - prior
    compare("hit Leaf.plus (body)", b"3\n")
    boolean.write_bytes(boolean.read_bytes()[:-1])
    compare("miss Leaf.plus", b"3\n")
    # Check both ends of the parameter vector and the zero-argument case.
    for signature, args, output in [
        ("plus() = 42", "", b"42\n"),
        ("plus(x : Int, y : Int) : Int = y - x", "5, 13", b"8\n"),
    ]:
        leaf.write_text(f"pub fn {signature}\n")
        main.write_text(entry.replace("41", args))
        compare("miss Leaf.plus", output)
        compare("hit Leaf.plus", output)

    # Reuse the same generic bodies with different instantiations and
    # different numbers of entry binders. Compare every saved representation.
    cache = root / "polymorphic"
    leaf.write_text("pub type Box(a) = Box(a)\n"
                    "pub fn wrap(x) = let y = Box(x) in y\n"
                    "pub fn unwrap(b) = match b of { Box(x) => x }\n"
                    'pub fn emit(x : String) = println(x)\n'
                    "pub fn render(x : a) : String given Show(a) = show(x)\n"
                    "pub fn pass(f, x) = f(x)\n"
                    "pub fn local(x) = let ident = \\(z) -> z in ident(x)\n")
    main.write_text("import Leaf (..)\n"
                    "fn main() =\n"
                    '  emit("hello")\n'
                    "  println(render(pass(unwrap, wrap(local(42)))))\n")
    names = ("wrap", "unwrap", "emit", "pass", "local", "render")
    hits = ", ".join(f"hit Leaf.{name} (inference)" for name in names)
    compare(", ".join(f"miss Leaf.{name}" for name in names), b"hello\n42\n")
    compare(hits, b"hello\n42\n")
    main.write_text(main.read_text().replace('emit("hello")', 'let a = "world"\n  emit(a)'))
    compare(hits, b"world\n42\n")
    main.write_text(main.read_text().replace("local(42)", "local(true)"))
    compare(hits, b"world\ntrue\n")
    for backend in ("native-stack", "native-scan"):
        compare(hits, b"world\ntrue\n", backend=backend)

    # The match in a different file becomes incomplete when its input
    # type grows. A prior coverage check cannot survive this layout change.
    cache = root / "coverage"
    kind = root / "Kind.pr"
    kind.write_text("pub type Bit = Off | On\n")
    leaf.write_text("import Kind (..)\npub fn number(b) = match b of { Off => 0, On => 1 }\n")
    main.write_text("import Kind (..)\nimport Leaf (number)\nfn main() = println(number(On))\n")
    compare("miss Leaf.number", b"1\n")
    compare("hit Leaf.number (body)", b"1\n")
    kind.write_text("pub type Bit = Off | On | Unknown\n")
    failed = build(True, error=True)
    assert failed == build(False, error=True) and b"non-exhaustive" in failed[2], failed
    kind.write_text("pub type Bit = Off | On\n")
    compare("hit Leaf.number (body)", b"1\n")

    # A private edit must reach optimization through two unchanged callers.
    cache = root / "chain"
    middle = root / "Middle.pr"
    bridge = root / "Bridge.pr"
    leaf.write_text("fn private_value() = 41\npub fn answer() = private_value()\n")
    middle.write_text("import Leaf (answer)\npub fn value() = answer()\n"
                      "pub fn neighbor(b) = if b then 1 else 2\n")
    bridge.write_text("import Middle (value)\npub fn result() = value()\n")
    main.write_text("import Bridge (result)\nfn main() = println(result())\n")
    callers = "hit Middle.value, hit Bridge.result"
    first = compare("miss Middle.value, miss Bridge.result", b"41\n")
    compare("hit Leaf.private_value, hit Leaf.answer, " + callers, b"41\n")
    leaf.write_text(leaf.read_text().replace("41", "57"))
    changed = compare("miss Leaf.private_value, miss Leaf.answer, " + callers, b"57\n")
    assert changed["app"] != first["app"]
    # A body edit can change an inferred type without touching the header.
    # Neither the direct caller nor the transitive caller can keep its Int.
    leaf.write_text(leaf.read_text().replace("57", "true"))
    # Replacing one slot must preserve an independent neighbor.
    compare("miss Middle.value, hit Middle.neighbor (body), miss Bridge.result", b"true\n")
    compare("hit Middle.value (body), hit Middle.neighbor (body), "
            "hit Bridge.result (body)", b"true\n")
    main.write_text(main.read_text().replace("result())", "result() + 1)"))
    assert build(True, error=True) == build(False, error=True)
    leaf.write_text(leaf.read_text().replace("true", "41"))
    compare(callers, b"42\n")

    # Stop a type change at a caller whose result is still Int. Its body
    # needs ordinary checking, but its consumer can keep the old contract.
    middle.write_text(middle.read_text().replace("= answer()", "= let _ = answer() in 9"))
    compare("miss Middle.value, hit Bridge.result", b"10\n")
    leaf.write_text(leaf.read_text().replace("41", "true"))
    compare("miss Middle.value, hit Bridge.result", b"10\n")

    # Reorder arguments through a direct call and alter the implementation.
    leaf.write_text("pub fn sub(x : Int, y : Int) = x - y\n")
    middle.write_text("import Leaf (sub)\npub fn value(x : Int) = sub(13, x)\n")
    main.write_text("import Middle (value)\nfn main() = println(value(5))\n")
    compare("miss Middle.value", b"8\n")
    leaf.write_text(leaf.read_text().replace("x - y", "y - x"))
    compare("hit Middle.value", b"-8\n")

    # A new effect invalidates the caller even if it still returns Int.
    pure = leaf.read_text()
    leaf.write_text(pure.replace("y - x", 'let _ = println("effect") in y - x'))
    compare("miss Middle.value", b"effect\n-8\n")
    compare("hit Middle.value (inference)", b"effect\n-8\n")
    leaf.write_text(pure)
    compare("hit Middle.value", b"-8\n")

    # Rebuild specialized code from the new generic body. A monomorphic
    # consumer above it can reuse its checked call.
    generic = "fn pick(x, y) = x\npub fn answer() = pick(2, 7)\n"
    leaf.write_text(generic)
    middle.write_text("import Leaf (answer)\npub fn value() = answer()\n")
    main.write_text("import Middle (value)\nfn main() = println(value())\n")
    compare("miss Leaf.pick, miss Middle.value", b"2\n")
    leaf.write_text(generic.replace("= x", "= y"))
    compare("miss Leaf.pick, hit Middle.value", b"7\n")

    # Layout and instance assumptions are pinned across the project. Even
    # a function whose own text is unchanged must lose its old cache key.
    data = ("pub type Level = Low | High deriving (Eq, Ord, Show)\n"
            "pub class Label(a)\n  label : (a) -> String\n"
            "pub instance labelLevel : Label(Level)\n  fn label(_x) = \"one\"\n"
            "pub fn answer() = if Low < High then 2 else 7\n")
    main.write_text("import Middle (value)\nimport Leaf (..)\n"
                    "fn main() =\n  println(value())\n  println(label(Low))\n")
    leaf.write_text(data)
    compare("miss Middle.value", b"2\none\n")
    compare("hit Middle.value", b"2\none\n")
    data = data.replace("Low | High", "High | Low")
    leaf.write_text(data)
    compare("miss Middle.value", b"7\none\n")
    leaf.write_text(data.replace("one", "two"))
    compare("miss Middle.value", b"7\ntwo\n")

    previous_main = main.read_text()
    # Standard imports work without any project dependencies. Changing
    # reachability must not discard the other slots in Data.List.
    cache = root / "standard"
    program = ("import Data.List (take, drop)\n"
               "fn main() = println(take(2, [1, 2, 3]))\n")
    main.write_text(program)
    compare("miss Data.List.take", b"[1, 2]\n", unused="Data.List.drop")
    assert graph_status() == "miss"
    assert list((cache / "std").glob("*.core"))
    assert not list(cache.glob("*.core"))
    main.write_text(program.replace("take(2", "drop(2"))
    compare("miss Data.List.drop", b"[3]\n", unused="Data.List.take")
    assert graph_status() == "miss"
    main.write_text(program.replace("take(2", "take(1"))
    compare("hit Data.List.take", b"[1]\n", unused="Data.List.drop")
    main.write_text(program.replace("take(2", "drop(1"))
    compare("hit Data.List.drop", b"[2, 3]\n", unused="Data.List.take")
    main.write_text(program.replace("[1, 2, 3]", "[true, false]"))
    compare("hit Data.List.take", b"[true, false]\n", backend="native-scan")

    # Replace a transitive dependency in place. Its path and its inferred
    # interface stay fixed, but a previously saved caller must see new code.
    unpacked = next((root / "warm").glob(".cache/prism/embedded/*/lib"),
                    driver.parents[1] / "lib")
    library = shutil.copytree(unpacked, root / "local library")
    env["PRISM_LIB"] = str(library)
    provider = library / "std/Data/SeedValue.pr"
    provider.write_text("pub fn seed_value() = 3\n")
    (library / "std/Data/Answer.pr").write_text(
        "import Data.SeedValue (seed_value)\npub fn answer() = seed_value()\n")
    main.write_text("import Data.Answer (answer)\nfn main() = println(answer())\n")
    compare("miss Data.SeedValue.seed_value, miss Data.Answer.answer", b"3\n")
    compare("hit Data.SeedValue.seed_value, hit Data.Answer.answer", b"3\n")
    provider.write_text("pub fn seed_value() = 8\n")
    compare("miss Data.SeedValue.seed_value, miss Data.Answer.answer", b"8\n")
    provider.write_text("pub fn seed_value() = true + 1\n")
    assert build(True, error=True) == build(False, error=True)
    provider.write_text("pub fn seed_value() = 3\n")
    compare("hit Data.SeedValue.seed_value, hit Data.Answer.answer", b"3\n")

    # Library planning can skip a declaration, but its local names still
    # occupy slots before the reachable declaration and the next module.
    cache = root / "library schedule"
    provider.write_text(
        "pub fn unused(n : Int) = let x = n + 2 in let y = x + 3 in y\n"
        "pub fn seed_value() = let x = 6 in x + 1\n"
        "pub fn other(n : Int) = let y = n + 1 in y\n")
    program = ("import Data.Answer (answer)\n"
               "import Data.SeedValue (unused)\n"
               "fn main() = println(answer() + 1)\n")
    main.write_text(program)
    compare("miss Data.Answer.answer", b"8\n", unused="Data.SeedValue.unused")
    assert graph_status() == "miss"
    main.write_text(program.replace("+ 1", "+ 2"))
    compare("hit Data.Answer.answer", b"9\n", unused="Data.SeedValue.unused")
    assert graph_status() == "hit"
    compare("hit Data.Answer.answer", b"9\n", backend="native-scan")
    main.write_text(program.replace("answer() + 1", "unused(4)"))
    compare("miss Data.SeedValue.unused", b"9\n", unused="Data.Answer.answer")
    assert graph_status() == "miss"
    compare("hit Data.SeedValue.unused", b"9\n", unused="Data.Answer.answer")
    assert graph_status() == "hit"
    provider.write_text(provider.read_text().replace("x + 3", "x + 4"))
    compare("miss Data.SeedValue.unused", b"10\n")
    assert graph_status() == "miss"
    # Skipping resolution cannot conceal errors in the library audit.
    provider.write_text(provider.read_text().replace("n + 1", "n + true"))
    assert build(True, error=True) == build(False, error=True)
    del env["PRISM_LIB"]
    main.write_text(previous_main)

    # A real compiler module with an unchanged body and a new caller.
    machine = root / "Machine"
    machine.mkdir()
    source = Path(__file__).resolve().parents[1] / "src/Machine/Arm64.pr"
    (machine / source.name).write_bytes(source.read_bytes())
    caller = "import Machine.Arm64 (add)\nfn main() = println(add(1, 2, 3))\n"
    previous = main.read_text()
    main.write_text(caller)
    compare("miss Machine.Arm64.add", b"2332229697\n")
    main.write_text(caller.replace("1, 2", "1, 3"))
    compare("hit Machine.Arm64.add (body)", b"2332229729\n")
    main.write_text(previous)

    # Cache publication must not decide whether a valid program builds.
    cache = root / "occupied"
    cache.write_text("leave me alone")
    compare("unavailable", b"7\ntwo\n")
    assert cache.read_text() == "leave me alone"

    # One solution owns all the binders in a recursive component. A
    # provider edit with an unchanged interface can keep the solution.
    cache = root / "recursive"
    leaf.write_text("pub fn seed() = 41\n")
    cycle = ("import Leaf (seed)\n"
             "pub fn even(n) = if n == 0 then seed() else odd(n - 1)\n"
             "pub fn odd(n) = if n == 0 then 7 else even(n - 1)\n")
    middle.write_text(cycle)
    main.write_text("import Middle (even)\nfn main() = println(even(2))\n")
    misses = "miss Middle.even, miss Middle.odd"
    reused = "hit Middle.even (inference), hit Middle.odd (inference)"
    compare(misses, b"41\n")
    compare(reused, b"41\n")
    leaf.write_text("pub fn seed() = 42\n")
    compare(reused, b"42\n")
    main.write_text(main.read_text().replace("even(2)", "even(3)"))
    compare(reused, b"7\n")
    middle.write_text(cycle.replace("then 7", "then 9"))
    compare(misses, b"9\n")
    compare(reused, b"9\n")
    leaf.write_text("pub fn seed() = true\n")
    assert build(True, error=True) == build(False, error=True)
    leaf.write_text("pub fn seed() = 42\n")
    compare(reused, b"9\n")

    # Same headers and imports, different edges. Split the component
    # and then close the cycle again using the original module snapshot.
    middle.write_text(cycle.replace("else even(n - 1)", "else seed()"))
    compare(misses, b"42\n")
    assert graph_status() == "miss"
    compare("hit Middle.even (body), hit Middle.odd (body)", b"42\n")
    assert graph_status() == "hit"
    middle.write_text(cycle)
    compare(reused, b"7\n")
    assert graph_status() == "miss"

    # Shared type variables must be rebased once for the entire group.
    cache = root / "shared-types"
    leaf.write_text("pub fn left(n, x) = if n == 0 then x else right(n - 1, x)\n"
                    "pub fn right(n, x) = if n == 0 then x else left(n - 1, x)\n"
                    "pub fn down(n) = if n == 0 then 0 else down(n - 1)\n")
    main.write_text("import Leaf (left, down)\nfn main() = println(left(down(2), 7))\n")
    compare("miss Leaf.left, miss Leaf.right, miss Leaf.down", b"7\n")
    main.write_text("import Leaf (left, down)\n"
                    "fn main() = let n = down(2) in println(left(n + 3, true))\n")
    compare("hit Leaf.left (inference), hit Leaf.right (inference), hit Leaf.down (inference)",
            b"true\n")
    snapshot, = cache.glob("*.core")
    snapshot.write_bytes(snapshot.read_bytes()[:-3])
    compare("miss Leaf.left, miss Leaf.right, miss Leaf.down", b"true\n")

    # The real formatter has rewritten expressions. Recheck their types
    # before reusing coverage, even when only the caller changed.
    cache = root / "formatter"
    formatter = Path("Syntax/Format/Expr/Inline.pr")
    source = (Path(__file__).resolve().parents[1] / "src" / formatter).read_text()
    target = root / formatter
    target.parent.mkdir(parents=True)
    target.write_text(source)
    main.write_text("import Syntax.Ast (Sp, EBool)\n"
                    "import Syntax.Source (Span)\n"
                    "import Syntax.Format.Context (Flat, make_cx)\n"
                    "import Syntax.Format.Expr.Inline (inline_with)\n"
                    "fn main() =\n"
                    "  let e = Sp { node = EBool(true), span = Span { lo = 0, hi = 0 }, synth = true }\n"
                    '  match inline_with(\\(cx, e, i, m) -> \"broken\", make_cx("", []), e, Flat) of\n'
                    "    Some(text) => println(text)\n"
                    '    None => println("empty")\n')
    misses = "miss Syntax.Format.Expr.Inline.inline_all, miss Syntax.Format.Expr.Inline.inline_with"
    compare(misses, b"true\n")
    main.write_text(main.read_text().replace("EBool(true)", "EBool(false)"))
    compare("hit Syntax.Format.Expr.Inline.inline_all (coverage), hit Syntax.Format.Expr.Inline.inline_with (coverage)",
            b"false\n")
    target.write_text(source.replace('Some("false")', 'Some("no")'))
    compare(misses, b"no\n")

    # Direct replay must preserve scalar result types, not just the Int inputs.
    cache = root / "scalars"
    ops = [("eq", "=="), ("ne", "/="), ("lt", "<"), ("le", "<="),
           ("gt", ">"), ("ge", ">="), ("quotient", "/"), ("remainder", "%")]
    leaf.write_text("".join(f"pub fn probe_{name}(x : Int) = x {op} 3\n" for name, op in ops)
                    + 'pub fn yes() = true\npub fn greeting() = "雪"\n')
    main.write_text("import Leaf (..)\nfn main() =\n"
                    + "".join(f"  println(probe_{name}(7))\n" for name, _ in ops)
                    + "  println(yes())\n  println(greeting())\n")
    expected = "false\ntrue\nfalse\nfalse\ntrue\ntrue\n2\n1\ntrue\n雪\n".encode()
    compare("miss Leaf.probe_eq", expected)
    compare("hit Leaf.probe_eq", expected)
    history, = cache.glob("reuse-*.json")
    row, = [m for m in json.loads(history.read_text())["modules"] if m["module"] == "Leaf"]
    assert set(row["decisions"].values()) == {"core hit"}, row
    compare("hit Leaf.probe_eq", expected, backend="native-scan")

    # Interpolation rewrites the expression tree. Recheck its witnesses,
    # then reuse coverage only if the imported interface is unchanged.
    cache = root / "singleton"
    leaf.write_text("pub fn seed() = 42\n")
    middle.write_text('import Leaf (seed)\npub fn message() = "value {seed()}"\n')
    main.write_text("import Middle (message)\nfn main() = println(message())\n")
    compare("miss Middle.message", b"value 42\n")
    leaf.write_text("pub fn seed() = 43\n")
    compare("hit Middle.message (coverage)", b"value 43\n")
    history, = cache.glob("reuse-*.json")
    row, = [m for m in json.loads(history.read_text())["modules"] if m["module"] == "Middle"]
    assert row["resolution"] == "hit", row
    leaf.write_text("pub fn seed() = true\n")
    compare("miss Middle.message", b"value true\n")
    compare("hit Middle.message (coverage)", b"value true\n")
    leaf.write_text("pub fn renamed() = 43\n")
    assert build(True, error=True) == build(False, error=True)

    # Alias resolution survives a caller edit and a provider body edit.
    # Changing the import itself must select the new provider.
    cache = root / "names"
    leaf.write_text("pub fn seed() = 41\n")
    (root / "Other.pr").write_text("pub fn seed() = 5\n")
    alias = "import Leaf as A\nimport Other as B\npub fn choose() = A.seed()\n"
    middle.write_text(alias)
    main.write_text("import Middle (choose)\nfn main() = println(choose())\n")
    compare("miss Middle.choose", b"41\n")
    leaf.write_text("pub fn seed() = 42\n")
    compare("hit Middle.choose", b"42\n")
    middle.write_text(alias.replace("Leaf as A", "Leaf as B").replace("Other as B", "Other as A"))
    compare("miss Middle.choose", b"5\n")
    compare("hit Middle.choose", b"5\n")

    # Keep the dependency edges fixed while moving the fresh supply. Check
    # matches against the current constructors and compare all emitted files.
    cache = root / "templates"
    leaf.write_text(
        "pub type Parcel = Parcel(Int)\n"
        "pub fn wrap(n : Int) = Parcel(n)\n"
        "pub fn unwrap(p : Parcel) = match p of { Parcel(x) => x + 3 }\n"
        "pub fn choose(n : Int) = let k = n + 2 in if k < 6 then k * 2 else k - 1\n"
        "pub fn paired(n : Int) = (n, n + 1)\n")
    program = ("import Leaf (..)\n"
               "fn main() = println(paired(choose(unwrap(wrap(1)))))\n")
    main.write_text(program)
    compare("miss Leaf.choose", b"(5, 6)\n")
    graph, = cache.glob("*.graph")
    stamp = graph.stat().st_mtime_ns
    good = graph.read_bytes()
    assert graph_status() == "miss"
    hits = ", ".join(f"hit Leaf.{name} (body)" for name in
                     ("wrap", "unwrap", "choose", "paired"))
    main.write_text(program.replace("wrap(1)", "wrap(2)"))
    compare(hits, b"(6, 7)\n")
    assert graph_status() == "hit" and stamp == graph.stat().st_mtime_ns
    graph.write_bytes(good[:25])
    compare(hits, b"(6, 7)\n")
    assert graph_status() == "miss" and graph.read_bytes() == good
    main.write_text(program.replace("println(", "let z = 0 in println(").replace("wrap(1)", "wrap(z)"))
    compare(hits, b"(10, 11)\n")
    compare(hits, b"(10, 11)\n", backend="native-scan")

    # A provider can change effects without changing graph edges in its
    # caller. Never pair a previous body with new inference evidence.
    cache = root / "template contracts"
    middle = root / "Middle.pr"
    leaf.write_text("pub fn seed() = 3\n")
    middle.write_text("import Leaf (seed)\n"
                      "pub fn value() = let n = seed() in n + 1\n")
    main.write_text("import Middle (value)\nfn main() = println(value())\n")
    compare("miss Middle.value", b"4\n")
    compare("hit Middle.value (body)", b"4\n")
    leaf.write_text("pub fn seed() = 8\n")
    compare("hit Middle.value (body)", b"9\n")
    assert graph_status() == "hit"
    leaf.write_text('pub fn seed() = let _ = println("effect") in 8\n')
    compare("miss Middle.value", b"effect\n9\n")
    compare("hit Middle.value (inference)", b"effect\n9\n")
    leaf.write_text("pub fn seed() = 8\n")
    compare("miss Middle.value", b"9\n")
    compare("hit Middle.value (body)", b"9\n")

    # A local named args shadows the prelude function. Only a free
    # reference can change the world wrapper. Exercise both directions.
    cache = root / "world"
    leaf.write_text("pub fn seed() = 41\n")
    plain = "let n = seed() in let _ = n + 1 in ()"
    shadow = "let args = seed() in let _ = args + 1 in ()"
    wrapped = "let _ = args() in " + plain
    for body, status in ((plain, "miss"), (plain, "hit"), (shadow, "hit"),
                         (wrapped, "miss"), (wrapped, "hit"), (shadow, "miss")):
        main.write_text(f"import Leaf (seed)\nfn main() = {body}\n")
        decision = "hit" if cache.exists() else "miss"
        compare(f"{decision} Leaf.seed", b"")
        assert graph_status() == status, (body, status, graph_status())

    # Qualified aliases must see the provider's current allocation contract.
    cache = root / "certificates"
    provider = "pub fn copy(n : Int) : Int @ noalloc = n\n"
    leaf.write_text(provider)
    main.write_text("import Leaf as A\n"
                    "fn call(n : Int) : Int @ noalloc = A.copy(n)\n"
                    "fn main() = println(call(42))\n")
    compare("miss Leaf.copy", b"42\n")
    compare("hit Leaf.copy", b"42\n")
    leaf.write_text(provider.replace(" @ noalloc", ""))
    failure = build(True, error=True)
    assert failure == build(False, error=True) and b"E6076" in failure[2]


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
    print("Checked import reuse agrees with clean builds")
