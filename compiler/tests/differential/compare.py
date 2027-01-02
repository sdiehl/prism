"""Compare the standalone frontend with a reference kept out of the worker environment."""
import argparse
from collections import Counter
from functools import partial
import json
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FRONTEND = ROOT / "target/prism-in-prism"
LIBRARY = ROOT.parent / "prism/lib"
FIXTURES = ROOT / "tests"
CALLS = ROOT / "fixtures/primitive_calls.pr"

sys.path.insert(0, str(HERE.parent))
try:
    from harness import CHECK, REBUILD, add_selection, clean_env, run, scenarios
finally:
    sys.path.pop(0)


class Comparison:
    """Each oracle has its own home. Every worker invocation gets an empty PATH."""
    def __init__(self, compiler, root):
        self.compiler = compiler
        self.root = root
        self.env = clean_env(HOME=str(root), TMPDIR=str(root))

    def worker(self, *args, expect=0, timeout=CHECK):
        with TemporaryDirectory(dir=self.root) as empty:
            return run([FRONTEND, *args], cwd=empty, env={"PATH": empty},
                       text=True, expect=expect, timeout=timeout)

    def oracle(self, *args, expect=0):
        return run([self.compiler, *args], cwd=self.root, env=self.env,
                   text=True, expect=expect, timeout=CHECK)

    def reference(self, phase, path):
        if phase == "surface-syntax":
            # Parse only these bytes. Do not resolve the enclosing package manifest.
            with TemporaryDirectory(dir=self.root) as folder:
                source = Path(folder) / path.name
                shutil.copyfile(path, source)
                return json.loads(self.oracle("dump", phase, source).stdout)
        return json.loads(self.oracle("dump", phase, path).stdout)

    def infer(self, path, expect=0):
        src = ROOT / "src"
        roots = ("--root", src) if path.is_relative_to(src) else ()
        return self.worker("infer", "--lib", LIBRARY, *roots, path, expect=expect)


def surface(path, ctx):
    result = ctx.worker(path)
    actual = json.loads(result.stdout)
    expected = ctx.reference("surface-syntax", path)
    reference_version = ctx.oracle("--version").stdout.split()[1]
    candidate_version = (ROOT / "compiler-version").read_text().strip()
    versions = expected.pop("compiler", None), actual.pop("compiler", None)
    if versions != (reference_version, candidate_version):
        raise AssertionError(f"{path}: expected {(reference_version, candidate_version)}, got {versions}")
    if actual != expected:
        raise AssertionError(f"{path}: surface syntax mismatch {result.stderr}")


def diagnostic(name, expected, ctx):
    path = FIXTURES / "negative" / f"{name}.pr.in"
    first = ctx.reference("syntax-diagnostics", path)["diagnostics"][0]
    result = ctx.worker(path, expect=1)
    message = f"{path}: {expected} at bytes {first['span'][0]}..{first['span'][1]}\n"
    if first["code"] != expected or result.stdout or result.stderr != message:
        raise AssertionError(f"{path}: expected {message!r}, got {result!r}")


def missing_input(ctx):
    ctx.worker(expect=1)
    ctx.worker("missing.pr", expect=1)


def compare_primitives(ctx):
    index = ctx.root / "prism.json"
    ctx.oracle("index", CALLS, "-o", index)
    builtins = json.loads(index.read_text())["builtins"]

    # The public index omits the interpolation helper and two nominal names
    # used in signatures. The checker installs fail as an effect operation.
    expected = Counter(["value\t__display\tforall a. (a) -> String",
                        "name\tArray", "name\tArena.Cell"])
    expected["name\tForeign"] += 1
    expected["value\tprim_foreign_call\t(String, String) -> String ! {Foreign}"] += 1
    expected["value\tprim_wait_until\t(Int, String) -> Int ! {IO}"] += 1
    # Native terminal editing is provided by the successor runtime.
    expected["value\tprim_terminal_begin\t(String, String) -> Int ! {IO}"] += 1
    expected["value\tprim_terminal_finish\t(Int) -> Result(String, Int) ! {IO}"] += 1
    expected["value\tprim_terminal_read\t(String, String) -> Result(String, Int) ! {IO}"] += 1
    for item in builtins:
        name = item["name"]
        if name == "fail":
            if item["signature"] != "forall a. () -> a":
                raise AssertionError(f"incorrect fail signature: {item!r}")
        elif item["kind"] == "value":
            expected[f"value\t{name}\t{item['signature']}"] += 1
        else:
            expected[f"name\t{name}"] += 1

    result = ctx.worker("--primitives")
    actual = Counter(result.stdout.splitlines())
    if actual != expected:
        raise AssertionError(f"primitive drift: missing {expected - actual}, unexpected {actual - expected}")
    print(f"primitive interface matches ({len(actual)} entries)")


# These first-order fixtures have no callback or explicit row parameter.
# Rust hides the fresh latent tail that the solver keeps for instantiation.
def compare_function(path, names, ctx):
    oracle_path = path
    if path.is_relative_to(ROOT / "src"):
        # The Rust dump command resolves imports beside its input. Mirror the
        # worker's --root without relying on a parent package manifest.
        sources = shutil.copytree(ROOT / "src", ctx.root / "src")
        oracle_path = sources / path.name
        if path.parent != ROOT / "src":
            shutil.copyfile(path, oracle_path)
    types = ctx.oracle("dump", "types", oracle_path).stdout
    expected = sorted(line for line in types.splitlines() if line.partition(" : ")[0] in names)
    result = ctx.infer(path)
    actual = sorted(re.sub(r" \| r[0-9]+\}$", "}", line).removesuffix(" ! {}")
                    for line in result.stdout.splitlines())
    if len(expected) != len(names) or actual != expected:
        raise AssertionError(f"{path}: expected {expected!r}, got {result!r}")


def compare_inventory(path, ctx):
    items = ctx.reference("surface-syntax", path)["items"]
    names = [item["name"] for item in items if path == CALLS or item["kind"] == "fn"]
    compare_function(path, names, ctx)


def type_error(ctx):
    path = FIXTURES / "negative/type_error.pr.in"
    oracle = ctx.oracle("check", path, expect=1)
    result = ctx.infer(path, expect=1)
    if ("E1022" not in oracle.stderr or result.stdout
            or "wrong: type mismatch: expected Bool, got Int" not in result.stderr):
        raise AssertionError(f"{path}: expected a type mismatch, got {result!r}, Rust {oracle!r}")


def reject_project(source, error, ctx, **deps):
    path = ctx.root / "Entry.pr"
    path.write_text(source + "\n")
    for name, text in deps.items():
        (ctx.root / f"{name}.pr").write_text(text + "\n")
    result = ctx.infer(path, expect=1)
    oracle = ctx.oracle("check", path, expect=1)
    if result.stdout or error not in re.sub(r"error(\[E\d+\]): ", r"\1 ", result.stderr):
        raise AssertionError(f"{source}: expected {error!r}, got {result!r}, Rust {oracle!r}")


WEIGH = "pub class Weigh(a)\n  weigh : (a) -> Int"


def rejection_cases():
    return {
        "self_binding": partial(
            reject_project, "fn f() =\n  let x = x\n  x", "unbound name x"),
        "prelude_method": partial(
            reject_project, "fn plus(x : Int, y : Int) = x + y",
            "function plus in Entry clashes with method plus of class Num in the prelude"),
        # Classes, effects and operations are each known by one symbol, and methods,
        # instance names and the entry's functions share one namespace.
        "duplicate_class": partial(
            reject_project, "class Weigh(a)\n  weigh : (a) -> Int\nclass Weigh(a)\n  heft : (a) -> Int",
            "class Weigh in Entry clashes with class Weigh in Entry"),
        "prelude_class": partial(
            reject_project, "class Show(a)\n  render : (a) -> String",
            "class Show in Entry clashes with class Show in the prelude"),
        "imported_methods": partial(
            reject_project, "import A\nimport B\nfn f() = 0",
            "method weigh of class Heft in B clashes with method weigh of class Weigh in A",
            A=WEIGH, B="pub class Heft(a)\n  weigh : (a) -> Int"),
        "imported_instance": partial(
            reject_project, "import A (Weigh)\nimport B\ninstance intWeigh : Weigh(Int)\n  fn weigh(n) = n",
            "instance intWeigh in Entry clashes with instance intWeigh in B", A=WEIGH,
            B="import A (Weigh)\ninstance intWeigh : Weigh(Int)\n  fn weigh(n) = n + 1"),
        "instance_function": partial(
            reject_project, WEIGH + "\ninstance one : Weigh(Int)\n  fn weigh(n) = n\nfn one() = 1",
            "function one in Entry clashes with instance one in Entry"),
        "private_method": partial(
            reject_project, "import A (Weigh, weigh)\nfn f() = 0", "no public export A.weigh", A=WEIGH),
        "duplicate_effect": partial(
            reject_project, "effect Tick\n  tick() : Unit\neffect Tick\n  tock() : Unit",
            "effect Tick in Entry clashes with effect Tick in Entry"),
        "builtin_operation": partial(
            reject_project, "effect Mine\n  fail() : Unit",
            "operation fail of effect Mine in Entry clashes with operation fail of effect Fail in the compiler"),
        "duplicate_binder": partial(
            reject_project, "fn f(x, x) = x", "duplicate binder x"),
        "missing_module": partial(
            reject_project, "import Absent\nfn f() = 0", "missing module Absent"),
        "private_function": partial(
            reject_project, "import A (hidden)\nfn f() = 0", "no public export A.hidden",
            A="fn hidden() = 1"),
        "ambiguous_import": partial(
            reject_project, "import A (x)\nimport B (x)\nfn f() = x()", "ambiguous name x",
            A="pub fn x() = 1", B="pub fn x() = 2"),
        "dependency_type": partial(
            reject_project, "import A (x)\nfn f() = x()", "A.bad: type mismatch: expected Bool, got Int",
            A="pub fn x() = 1\nfn bad() : Bool = 0"),
        "unknown_type": partial(
            reject_project, "fn f(x : Missing) = x", "unknown type or effect Missing"),
        "private_type": partial(
            reject_project, "import A\nfn f(x : A.Secret) = x", "unknown type or effect A.Secret",
            A="type Secret = Secret(Int)"),
        "unknown_deriving": partial(
            reject_project, "type Thing = Thing deriving (Serialize)", "unknown class in deriving: Serialize"),
        "derive_field": partial(
            reject_project, "type Marker = Marker\ntype Key = Key(Marker) deriving (Eq)\n"
            "fn same_key(x : Key, y : Key) = x == y", "cannot derive Eq for Key"),
        "derive_parameter": partial(
            reject_project, "type Marker = Marker\ntype Key(a) = Key(a) deriving (Eq)\n"
            "fn same_key(x : Key(Marker), y : Key(Marker)) = x == y",
            '[E3012] no instance for Eq'),
        "ord_without_eq": partial(
            reject_project, "type Foo = Foo(Int) deriving (Ord)\nfn has_order(x : Foo, y : Foo) = x < y",
            '[E3012] no instance for Eq'),
        "qualified_instance": partial(
            reject_project, "import LeftSide as L\nimport RightSide as R\nfn same(x : R.Tag, y : R.Tag) = x == y",
            '[E3012] no instance for Eq',
            LeftSide="pub type Tag = LTag(Int) deriving (Eq)",
            RightSide="pub type Tag = RTag(Int)"),
        "unsigned_negation": partial(
            reject_project, "fn negate(x : U64) = -x", '[E1015] Entry.negate: expected a signed operand, found U64'),
        "instance_result": partial(
            reject_project, "type Flag = Flag\ninstance eqFlag : Eq(Flag)\n  fn eq(x, y) = 42",
            "eqFlag.eq: type mismatch: expected Bool, got Int"),
        "imported_result": partial(
            reject_project, "import Dep (Flag)\nfn demo() = 1", "eqFlag.eq: type mismatch: expected Bool, got Int",
            Dep="pub type Flag = Flag\ninstance eqFlag : Eq(Flag)\n  fn eq(x, y) = 42"),
        "instance_effect": partial(
            reject_project, "type Flag = Flag\ninstance eqFlag : Eq(Flag)\n"
            "  fn eq(x, y) = prim_args_count() == 0", "[E3006] eqFlag.eq: method effects {IO} exceed {}"),
        "generic_instance": partial(
            reject_project, "type Box(a) = Box(a)\ninstance eqBox : Eq(Box(a))\n"
            "  fn eq(x, y) =\n    match (x, y) of\n      (Box(a), Box(b)) => a == b",
            '[E3012] eqBox.eq: no instance for Eq'),
        "missing_method": partial(
            reject_project, "class Measure(a)\n  size : (a) -> Int\n  cost : (a) -> Int\n"
            "instance measureInt : Measure(Int)\n  fn size(n) = n",
            "missing method measureInt.cost"),
        "functor_result": partial(
            reject_project, "type Res(a, b) = Bad(a) | Good(b)\ninstance mapRes : Functor(Res(a))\n"
            "  fn fmap(g, x) =\n    match x of\n      Bad(err) => Bad(g(err))\n"
            "      Good(v) => Good(g(v))", "[E1022] mapRes.fmap: type mismatch"),
        "polymorphic_effect": partial(
            reject_project, "import Data.List (map)\nclass Visit(f)\n"
            "  visit : ((a) -> b ! {| e}, f(a)) -> f(b) ! {| e}\n"
            "instance visitList : Visit(List)\n  fn visit(g, xs) =\n"
            "    let n = prim_args_count()\n    map(g, xs)", "[E3006] visitList.visit: method effects {IO} exceed {}"),
        "array_element": partial(
            reject_project, "fn mismatch() = array_push(array_new(1, true), 42)", "[E1022]"),
        "declared_row": partial(
            reject_project, "fn no_io() : Int ! {} = prim_args_count()", "[E5004] Entry.no_io: incompatible rows {} and {IO}"),
        # A local binding takes two types only as a value that mentions no enclosing local.
        "captured_value": partial(
            reject_project, "fn held(base : Int) : Int =\n  let pick = \\(x) -> if base > 0 then x else x\n"
            "  if pick(true) then pick(1) else 0", "[E1022]"),
        "expansive_value": partial(
            reject_project, "fn same(x) = x\nfn made() : Int =\n  let e = same([])\n  let a = 1 :: e\n"
            "  let b = true :: e\n  0", "[E1022]"),
    }


def legacy(check, ctx):
    # Legacy modules use sibling imports, relative paths, and Python assertions.
    if not __debug__:
        raise RuntimeError("run the coverage and core checks without Python -O")
    previous = Path.cwd()
    sys.path.insert(0, str(HERE))
    try:
        os.chdir(ROOT)
        if check == "coverage":
            from accounting import check_coverage
            check_coverage(partial(ctx.worker, expect=(0, 1), timeout=REBUILD), ctx.reference)
        else:
            from core import check_frontend
            check_frontend()
    finally:
        os.chdir(previous)
        sys.path.pop(0)


def in_workspace(case, compiler, root):
    case(Comparison(compiler, root))


def cases(compiler):
    paths = [*sorted((FIXTURES / "positive").glob("*.pr")), *sorted((ROOT / "src").rglob("*.pr"))]
    suite = {f"surface/{path.relative_to(ROOT)}": partial(surface, path) for path in paths}
    suite.update({
        "lex_error": partial(diagnostic, "lex_error", "E7003"),
        "parse_error": partial(diagnostic, "parse_error", "E7100"),
        "missing_input": missing_input,
        "primitives": compare_primitives,
        "types/primitive_calls": partial(compare_inventory, CALLS),
        "types/double": partial(compare_function, FIXTURES / "positive/double.pr", ("double",)),
        "types/ask": partial(compare_function, FIXTURES / "positive/ask.pr", ("read",)),
        "types/Lexer": partial(compare_function, ROOT / "src/Frontend/Lexer.pr", ("tokenize",)),
    })
    modules = ROOT / "fixtures/modules"
    for file, name in [("Entry", "demo"), ("Pipe", "piped"), ("Where", "nested"),
                       ("Handle", "handled"), ("Use", "unwrap"), ("Cycle", "parity"),
                       ("Capture", "capture"), ("Request", "request")]:
        suite[f"types/{file}"] = partial(compare_function, modules / f"{file}.pr", (name,))
    for file in ["TokenEq", "UseTrees", "Aliases", "Local", "WireShape", "Instances", "GoodMap", "Ranked"]:
        suite[f"types/{file}"] = partial(compare_inventory, modules / f"{file}.pr")
    suite["type_error"] = type_error
    suite.update({f"reject/{name}": case for name, case in rejection_cases().items()})
    suite["coverage"] = partial(legacy, "coverage")
    suite["core"] = partial(legacy, "core")
    return {name: partial(in_workspace, case, compiler) for name, case in suite.items()}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    add_selection(parser)
    args = parser.parse_args(argv)
    compiler = Path(shutil.which(args.reference) or args.reference).resolve()
    scenarios(cases(compiler), args.cases, list_only=args.list)


if __name__ == "__main__":
    main()
