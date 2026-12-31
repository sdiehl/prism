"""Run the independent frontend with only sources available, then link its output."""

from copy import deepcopy
import json
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

import native

ROOT = native.ROOT
RUST = native.RUST
FRONTEND = ROOT / "target/prism-in-prism"
# Core fixtures whose declarations carry operations, or row kinds as well.
OPERATIONS = {"Grid": 4, "Rungs": 3, "WorldSpelling": 2, "ValueWorld": 3, "IdleHandler": 3}
# A stable block composes the names of the steps written in it.
COMPOSED = {"Rungs": ("upgrade_", "downgrade_")}
# Generated declarations stand past the end of any source file.
GENERATED = 1 << 30


EFFECTS = {
    "CallbackRow": "probe",
    "FieldKeys": "row\ncolumn\nrhs\n12",
    "Masked": "1\n42", "VisitState": 42,
    "Poly": 42, "Ask": 42, "Abort": 42, "Branches": 21, "Cell": 42, "Choice": 42, "Cleanup": 0,
    "Fresh": 42, "Install": "1\n2\n42", "Once": 42, "Reader": 42,
    "Answer": "3\n10\n10", "Shadowed": 42, "Instanced": 52,
}
MODULES = {"LibraryFresh": 42, "LibraryWriter": 42, "LibraryState": 42, "RefusalMain": 42}
LINKED = {
    "BigInt": 4611686018427387904, "Scalars": 18446744073709551615, "Storage": 42, "Widen": 42, "Loop": 42,
    "Names": 42, "Instances": 42, "RenderList": '[(1, "a\\n"), (3, "λ")]',
    "Callbacks": 42, "Folds": 42, "Lists": 42, "Layouts": 42, "JsonFields": 42,
    "SyntaxTypes": 42, "EffectMap": "20\n20\n42", "Opened": 42,
    "Codecs": "null\n[1,2]\nLine(Point { x = 1, y = 2 }, Point { x = 3, y = 4 })",
}
CASES = {
    "ReuseBranches": b"Small(10)Large(20, 10)Large(10, 20)Small(5)Large(7, 7)Small(4)Large(6, 12)",
    "Guard": "1\n2\n42", "NestedVisit": "1\n4\n5\n48", "Rose": 42,
    "Visit": "10\n30\n42", "LeafVisit": 42,
    **EFFECTS, "Interp": "value 42", "ManyTags": 42,
    "Adder": 42, "Boxed": 42, "Branch": 45, "Capture": 23, "Compose": 42,
    "Arithmetic": 42, "Derived": 22, "Dictionaries": 35, "Instance": 42,
    "Render": "Score { points = 42, live = true }",
    "Manual": 42, "Point": 23, "Products": 42, "Main": 42,
    "Factorial": 720, "Optimization": 42, "Generic": 40, "Identity": 17, "List": 25,
    "Local": 31, "Map": 6, "Maybe": 13, "Result": 110, "Tree": 42,
    "Partial": "make\nbound\napply\n3\napply\n4", "CallOrder": "arg\nmake\napply\n3",
    "Containers": "1\n3\n1\n10\n7\ntrue",
    "Forwarded": "Some(6)\nSome([1, 2])\nNone\n[[1, 3], [2, 3]]\nSome(3)",
    "Branded": "8\n6\n16",
    "Sized": "[7]\n[]", "WorldSpelling": 42, "Defaults": "3\n5\n8\n10\n8\n17",
    "Irrefutable": 6, "ValueWorld": 42, "IdleHandler": 5,
    "Rungs": ('Order.V1 { id = 7, qty = 3, sym = "ABC" }\n["venue", "tif"]\n'
              'Order { id = 7, qty = 3, sym = "ABC", tif = 0, venue = 7 }\ntrue\na50f56d8b33fd611'),
    "Grid": "1.5\n0\n-1\n1.5\n7",
    "Hidden": "40\n2\n41\n42\n7\n9", "DefaultScope": "3\n6\n11",
    "Classes": "13\n15\n20\n42\n6",
}
# Programs of several modules, which live beside the modules they import.
PROJECTS = {"Main", "Classes"}


def fixture(name):
    directory = "coremodules" if name in PROJECTS else "core"
    return ROOT / "fixtures" / directory / f"{name}.pr"


def effect_modules(folder):
    # Exercise the actual compiler module without maintaining a fixture copy.
    for relative in ("Common/Refusal.pr", "Reports/Problem.pr"):
        dest = folder / relative
        dest.parent.mkdir(exist_ok=True)
        copyfile(ROOT / "src" / relative, dest)
    for name in MODULES:
        path = folder / f"{name}.pr"
        copyfile(ROOT / "fixtures/effects" / path.name, path)
        yield path


def emit(path, empty):
    return subprocess.run([FRONTEND, "core", "--lib", RUST / "lib", path.resolve()],
                          env={"PATH": str(empty)}, cwd=empty, capture_output=True)


def written_in(path, name):
    """The files a linked function can have been written in, nearest first."""
    prelude = RUST / "lib/prelude.pr"
    if name.startswith("$prelude."):
        return [prelude]
    parts = name.split(".")
    module = []
    while parts and parts[0][:1].isupper():
        module.append(parts.pop(0))
    if not module:
        # An instance keeps its bare name in whichever module of a program declares it.
        beside = sorted(path.parent.glob("*.pr")) if path.stem in PROJECTS else [path]
        return [*beside, prelude]
    relative = Path(*module).with_suffix(".pr")
    local = path.parent / relative
    return [local if local.exists() else RUST / "lib/std" / relative]


def check_span(path, function):
    """A function stands where its source does, or past every file if generated."""
    lo, hi = function["span"]
    name = function["tokens"][0]
    if lo >= GENERATED:
        assert hi == lo + 1, (path, name)
        return
    last = name.split(".")[-1]
    # A helper the compiler names itself is spelled nowhere in the source.
    composed = last.startswith("$") or last.startswith(COMPOSED.get(path.stem, ()))
    word = b"deriving" if "$derive." in name else b"" if composed else last.encode()
    # Stable declarations generate codecs at the block and instances at the
    # corresponding version. The current version drops its suffix.
    if path.stem == "Rungs":
        if name in {"wire_encode_Order", "wire_decode_Order", "decode_ladder_Order"}:
            word = b"stable Order"
        elif name.startswith(("$derive.Eq.Order", "$derive.Show.Order")):
            word = {"Order": b"V3 =", "V1": b"V1 =", "V2": b"V2 ="}[last]
    sources = [file.read_bytes() for file in written_in(path, name)]
    assert any(0 <= lo < hi <= len(source) and word in source[lo:hi] for source in sources), (path, name, lo, hi)


def check_frontend():
    with TemporaryDirectory() as tmp:
        empty = Path(tmp)
        paths = sorted((ROOT / "fixtures/core").glob("*.pr"))
        paths.extend(fixture(name) for name in sorted(PROJECTS))
        assert {path.stem for path in paths} == CASES.keys()
        for path in paths:
            result = emit(path, empty)
            assert result.returncode == 0, result.stderr
            assert result.stdout == emit(path, empty).stdout, path
            module = json.loads(result.stdout)
            version = 3 if path.stem in EFFECTS else 2 if "declarations" in module else 1
            version = OPERATIONS.get(path.stem, version)
            assert module["schema"] == f"prism.typed-core/{version}"
            if path.stem in EFFECTS:
                tokens = {t for f in module["functions"] for t in f["tokens"]}
                assert {"Do", "Handle"} <= tokens, path
            if path.stem == "Poly":
                functions = {f["tokens"][0]: f["tokens"] for f in module["functions"]}
                assert all("Row" in functions[n] for n in ("apply", "again", "main"))
            if path.stem == "ManyTags":
                methods = {f["tokens"][0]: f["tokens"] for f in module["functions"]}
                for method, patterns in [("Eq", 60), ("Ord", 90)]:
                    tokens = methods[f"$derive.{method}.Many"]
                    assert tokens.count("Ctor") == patterns
                    assert tokens.count("Wild") == 30
            if path.stem == "Map":
                assert version == 2
                tokens = [t for f in module["functions"] for t in f["tokens"]]
                assert {"Ctor", "Case", "Type", "Lam", "Force", "App"} <= set(tokens)
            for function in module["functions"]:
                check_span(path, function)
            if path.stem == "Main":
                names = {f["tokens"][0] for f in module["functions"]}
                assert {"RightSide.Pair", "LeftSide.Pair"} <= set(module["declarations"])
                assert {"RightSide.helper", "LeftSide.helper"} <= names
            if path.stem == "Dictionaries":
                tokens = module["functions"][0]["tokens"]
                assert "Force" in tokens and "App" in tokens
            report = subprocess.run(
                [FRONTEND, "core-coverage", "--lib", RUST / "lib", path],
                env={"PATH": str(empty)}, cwd=empty, capture_output=True, text=True, check=True,
            )
            rows = [line.split("\t") for line in report.stdout.splitlines()]
            assert rows and all(row[1] == "elaborated" for row in rows), (path, rows)
            if path.stem == "Main":
                assert len(rows) == 5
        for path in effect_modules(empty):
            result = emit(path, empty)
            assert result.returncode == 0, (path, result.stderr)
            assert json.loads(result.stdout)["schema"] == "prism.typed-core/3"
        for name in LINKED:
            path = ROOT / "fixtures/link" / f"{name}.pr"
            result = emit(path, empty)
            assert result.returncode == 0, (path, result.stderr)
            module = json.loads(result.stdout)
            names = {f["tokens"][0] for f in module["functions"]}
            if name == "Widen":
                # The pure lambda must use the effectful callback ABI even
                # when optimization can inline the consumer in this fixture.
                tokens = next(f["tokens"] for f in module["functions"]
                              if f["tokens"][0] == "test_callback")
                lam = tokens.index("Lam")
                assert tokens[lam - 5:lam] == ["Extend", "Ask", 0, "Empty", "Empty"]
            if name == "Instances":
                assert {"$derive.Eq.Option", "$derive.Eq.List", "$prelude.$instance.eqPair.eq",
                        "$prelude.$instance.ordTriple.cmp"} <= names
                assert "$derive.Show.Option" not in names
            if name == "Names":
                assert {"Data.Name.$instance.eqBinder.eq", "Data.Name.$instance.eqName.eq",
                        "Data.Name.$instance.ordBinder.cmp", "Data.Name.$instance.ordName.cmp"} <= names
            if name == "SyntaxTypes":
                assert {"Syntax.Ast.Ty", "Syntax.Ast.CField", "Syntax.Ast.Row"} <= set(module["declarations"])
                assert "Syntax.Ast.Expr" not in module["declarations"]
            if name == "Layouts":
                assert {"Syntax.Ast.Sp", "Syntax.Source.Span"} <= set(module["declarations"])
                assert "Syntax.Source.span_len" in names
            if name == "EffectMap":
                assert "Data.List.map" in names
            if name == "Folds":
                assert {"Data.List.foldl", "Data.Foldable.any", "Data.Foldable.length"} <= names
            if name == "Lists":
                assert {"Data.List.map", "Data.List.filter", "Data.List.foldl"} <= names
            if name == "Opened":
                # The entry file sees what the prelude imports, and its own definition wins.
                assert {"Data.Foldable.length", "Data.List.reverse", "Data.Map.map_size"} <= names
                assert "sum" in names and "Data.Foldable.sum" not in names
            report = subprocess.check_output(
                [FRONTEND, "core-coverage", "--lib", RUST / "lib", path], text=True,
            )
            assert all("\telaborated" in row for row in report.splitlines()), report
            pairs = {"Layouts", "JsonFields", "SyntaxTypes", "EffectMap", "Instances", "Names", "Loop", "Opened"}
            expected = 3 if name == "Widen" else 2 if name in pairs else 1
            assert len(report.splitlines()) == expected, report
        path = empty / "DerivedTree.pr"
        path.write_text("type Tree = Tip | Fork(Tree, Tree) deriving (Plate)\nfn main() = println(1)\n")
        result = emit(path, empty)
        assert result.returncode == 0, result.stderr
        names = {f["tokens"][0] for f in json.loads(result.stdout)["functions"]}
        assert {"$instance.plateTree.children", "$instance.plateTree.rebuild"} <= names
        path.write_text("type Tree = Tip deriving (Unknown)\nfn main() = println(1)\n")
        bad = emit(path, empty)
        assert bad.returncode and not bad.stdout and b"error[E6017]: DerivedTree: unknown derived class Unknown" in bad.stderr, bad
        # A linked Foldable function serves every instance, not only List.
        path = empty / "NonList.pr"
        path.write_text("import Data.Foldable (length)\nfn main() = println(length(Some(1)))\n")
        result = emit(path, empty)
        assert result.returncode == 0, result.stderr
        # Imported synonyms expand in signatures without exporting private ones.
        (empty / "Aliases.pr").write_text("pub alias Pair(a) = (a, a)\nalias Hidden = Int\n")
        path = empty / "AliasUse.pr"
        path.write_text("import Aliases (Pair)\nfn first(p : Pair(Int)) = fst(p)\n"
                        "fn main() = println(first((42, 42)))\n")
        result = emit(path, empty)
        assert result.returncode == 0, result.stderr
        path.write_text("import Aliases (Hidden)\nfn main() = println(42)\n")
        bad = emit(path, empty)
        assert bad.returncode and not bad.stdout and b"no public export Aliases.Hidden" in bad.stderr
        # Only the entry file sees what the prelude imports.
        (empty / "Counted.pr").write_text("pub fn count(xs : List(Int)) : Int = length(xs)\n")
        path = empty / "Counts.pr"
        path.write_text("import Counted (count)\nfn main() = println(count([1]))\n")
        bad = emit(path, empty)
        assert bad.returncode and not bad.stdout and b"unbound name length" in bad.stderr, bad
        partial = empty / "Partial.pr"
        partial.write_text(
            "effect Ask\n  ask() : Int\n"
            "fn ok() : Int = mask<Ask>(1)\nfn bad(x : Int) = match x of { _ => 1, _ => 2 }\n"
        )
        # Unreachable arms are rejected before per-body coverage runs.
        cmd = [FRONTEND, "core-coverage", "--lib", RUST / "lib", partial]
        invalid = subprocess.run(cmd, text=True, capture_output=True)
        assert invalid.returncode == 1 and not invalid.stdout and "E4000" in invalid.stderr, invalid
        # A quantified non-function type reaches the Core boundary.
        partial.write_text(
            "effect Ask\n  ask() : Int\n"
            "fn ok() : Int = mask<Ask>(1)\nfn bad(x : forall a. List(a)) = 1\n"
        )
        report = subprocess.check_output(cmd, text=True)
        assert "Partial.ok\telaborated" in report, report
        assert "Partial.bad\trefused\tunsupported Core type" in report, report
        for source in [
            "type Token = Token(Int)\n"
            "instance left : Eq(Token)\n  fn eq(x, y) = true\n"
            "instance right : Eq(Token)\n  fn eq(x, y) = false\n"
            "fn main() = println(if Token(1) == Token(2) then 42 else 0)",
            "type Opaque = Opaque\nfn main() = println(if [Opaque] == [Opaque] then 1 else 0)",
            "fn f(x : Int) : Int requires missing(x) = x\nfn main() = println(f(2))",
            "fn f(x : Int) : Int ensures |r| 42 = x\nfn main() = println(f(2))",
            "fn f(x : Int) : Int requires x + 1 = x\nfn main() = println(f(2))",
            "fn main() = println(reflect fn absent)",
            "fn main() = println(missing)",
            "fn main() = println(1 + true)",
            "fn main() = println(show(1) + 2)",
            "fn main() = println(match Some(1) of { Some(x) => x })",
            "fn main() = println(match Some(1) of { Some(x) => x + true, _ => 0 })",
            "fn id(x) = x\nfn main() = println(id(true) + 1)",
            "fn main() = println((\\(x) -> x + 1)(true))",
            "fn main() = println((\\(x) -> missing)(1))",
            "fn main(x : Int) = println(x)",
        ]:
            path = empty / "Reject.pr"
            path.write_text(source + "\n")
            bad = emit(path, empty)
            assert bad.returncode == 1 and not bad.stdout and bad.stderr, (source, bad)
    print("Core emission is deterministic and rejects unsupported input")


def check_native(compiler, bridge, args):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        modules = {p.stem: p for p in effect_modules(folder)}
        modules.update({n: ROOT / "fixtures/link" / f"{n}.pr" for n in LINKED})
        fixtures = {name: (modules.get(name, fixture(name)), value)
                    for name, value in {**CASES, **MODULES, **LINKED}.items()}
        groups = {"core": CASES, "effects": {**EFFECTS, **MODULES}, "link": LINKED}
        native.run(compiler, bridge, FRONTEND, fixtures, groups, check_witnesses, folder, args)


def check_witnesses(name, module, bridge, out):
    def reject(candidate, reason=b"verification failed"):
        bad = subprocess.run([bridge, out], input=json.dumps(candidate).encode(),
                             capture_output=True, timeout=native.BUILD_SECONDS)
        assert bad.returncode and reason in bad.stderr, (name, bad)
        assert not out.exists()

    if name == "Branch":
        wrong = deepcopy(module)
        tokens = wrong["functions"][0]["tokens"]
        tokens[tokens.index("Int")] = "Bool"
        reject(wrong)
        for function in module["functions"]:
            tokens = function["tokens"]
            for index, token in enumerate(tokens):
                if tokens[index - 2:index] == ["Int", "Int"] and type(token) is int:
                    tokens[index] = 1 << 62
        reject(module, b"boxed representation")
    elif name == "Poly":
        tokens = next(f["tokens"] for f in module["functions"] if f["tokens"][0] == "again")
        i = tokens.index("Row", tokens.index("Call"))
        assert tokens[i + 1] == "Var"
        tokens[i + 2] = "unbound-row"
        reject(module)
    elif name == "Ask":
        declaration = module["declarations"]
        declaration[declaration.index("Int")] = "Bool"
        reject(module)
    elif name == "Map":
        tokens = module["functions"][-1]["tokens"]
        tokens[tokens.index("Ctor") + 2] += 1
        reject(module)
    elif name == "Identity":
        tokens = module["functions"][-1]["tokens"]
        start = tokens.index("Call")
        assert tokens[start + 3] == "Type"
        tokens[start + 4] = "Int"
        reject(module)
    elif name == "Capture":
        tokens = module["functions"][-1]["tokens"]
        index = tokens.index("Var", tokens.index("Lam"))
        tokens[index + 1] = "missing-local"
        reject(module)
    elif name == "WorldSpelling":
        # The pattern binds rand locally. Only a free capability needs the handler.
        assert all(f["tokens"][0] != "run_io" for f in module["functions"]), name


if __name__ == "__main__":
    if sys.argv[3:4] == ["--focus"]:
        check_native(*sys.argv[1:3], sys.argv[4:])
    else:
        check_frontend()
        check_native(*sys.argv[1:3], ["--cold", "all"])
