"""Keep the reference compiler outside the executable's runtime environment."""

from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from accounting import check_coverage, reference
from core import check_frontend

binary = Path("target/prism-in-prism").resolve()


def run(*args):
    with tempfile.TemporaryDirectory() as empty:
        return subprocess.run([binary, *args], cwd=empty, env={"PATH": empty},
                              text=True, capture_output=True)


fixtures = Path("tests")
reference_version = subprocess.check_output([sys.argv[1], "--version"], text=True).strip().split()[1]
candidate_version = Path("compiler-version").read_text().strip()
for path in [*sorted((fixtures / "positive").glob("*.pr")), *sorted(Path("src").rglob("*.pr"))]:
    result = run(path.resolve())
    if result.returncode:
        sys.exit(f"{path}: surface syntax failed {result.stderr}")
    expected = reference("surface-syntax", path)
    actual = json.loads(result.stdout)
    if expected.pop("compiler", None) != reference_version or actual.pop("compiler", None) != candidate_version:
        sys.exit(f"{path}: incorrect compiler version in surface syntax")
    if actual != expected:
        sys.exit(f"{path}: surface syntax mismatch {result.stderr}")
    print(f"{path}: surface syntax matches")

for name, expected in [("lex_error", "E7003"), ("parse_error", "E7100")]:
    path = (fixtures / "negative" / f"{name}.pr.in").resolve()
    first = reference("syntax-diagnostics", path)["diagnostics"][0]
    result = run(path)
    diagnostic = f"{path}: {expected} at bytes {first['span'][0]}..{first['span'][1]}\n"
    if (first["code"] != expected or result.returncode != 1 or result.stdout
            or result.stderr != diagnostic):
        sys.exit(f"{path}: expected {diagnostic!r}, got {result!r}")
    print(f"{path.name}: rejection matches")

if run().returncode != 1 or run("missing.pr").returncode != 1:
    sys.exit("expected failure for missing argument or file")


def compare_primitives(path):
    with tempfile.TemporaryDirectory() as folder:
        index = Path(folder) / "prism.json"
        subprocess.run([sys.argv[1], "index", path, "-o", index], check=True)
        builtins = json.loads(index.read_text())["builtins"]

    # The public index omits the interpolation helper and two nominal names
    # used in signatures. The checker installs fail as an effect operation.
    expected = Counter(["value\t__display\tforall a. (a) -> String",
                        "name\tArray", "name\tArena.Cell"])
    # Native terminal editing is provided by the successor runtime.
    expected["value\tprim_terminal_begin\t(String, String) -> Int ! {IO}"] += 1
    expected["value\tprim_terminal_finish\t(Int) -> Result(String, Int) ! {IO}"] += 1
    expected["value\tprim_terminal_read\t(String, String) -> Result(String, Int) ! {IO}"] += 1
    for item in builtins:
        name = item["name"]
        if name == "fail":
            assert item["signature"] == "forall a. () -> a"
        elif item["kind"] == "value":
            expected[f"value\t{name}\t{item['signature']}"] += 1
        else:
            expected[f"name\t{name}"] += 1

    result = run("--primitives")
    actual = Counter(result.stdout.splitlines())
    if result.returncode or actual != expected:
        sys.exit(f"primitive drift: missing {expected - actual}, unexpected {actual - expected}")
    print(f"primitive interface matches ({len(actual)} entries)")


# These first-order fixtures have no callback or explicit row parameter.
# Rust hides the fresh latent tail that the solver keeps for instantiation.
def compare_function(path, *names):
    types = subprocess.run([sys.argv[1], "dump", "types", path], text=True,
                           capture_output=True, check=True).stdout
    expected = sorted(line for line in types.splitlines() if line.partition(" : ")[0] in names)
    result = infer(path)
    actual = sorted(re.sub(r" \| r[0-9]+\}$", "}", line).removesuffix(" ! {}")
                    for line in result.stdout.splitlines())
    if result.returncode or len(expected) != len(names) or actual != expected:
        sys.exit(f"{path}: expected {expected!r}, got {result!r}")
    print(f"{path}: first-order type and effects match")


def infer(path):
    roots = ("--root", Path("src").resolve()) if path.is_relative_to("src") else ()
    return run("infer", "--lib", Path("../prism/lib").resolve(), *roots, path.resolve())


calls = Path("fixtures/primitive_calls.pr")
compare_primitives(calls)
compare_function(calls, *(item["name"] for item in reference("surface-syntax", calls)["items"]))
compare_function(fixtures / "positive/double.pr", "double")
compare_function(fixtures / "positive/ask.pr", "read")
compare_function(Path("src/Frontend/Lexer.pr"), "tokenize")
modules = Path("fixtures/modules")
for file, name in [("Entry", "demo"), ("Pipe", "piped"), ("Where", "nested"),
                   ("Handle", "handled"), ("Use", "unwrap"), ("Cycle", "parity"),
                   ("Capture", "capture"), ("Request", "request")]:
    compare_function(modules / f"{file}.pr", name)

for file in ["TokenEq", "UseTrees", "Aliases", "Local", "WireShape",
             "Instances", "GoodMap", "Ranked"]:
    path = modules / f"{file}.pr"
    functions = [item["name"] for item in reference("surface-syntax", path)["items"]
                 if item["kind"] == "fn"]
    compare_function(path, *functions)

bad = fixtures / "negative/type_error.pr.in"
oracle = subprocess.run([sys.argv[1], "check", bad], text=True, capture_output=True)
result = infer(bad)
if (not oracle.returncode or "E1022" not in oracle.stderr or result.returncode != 1
        or result.stdout or "wrong: type mismatch: expected Bool, got Int" not in result.stderr):
    sys.exit(f"{bad}: expected a type mismatch, got {result!r}")
print(f"{bad.name}: type rejection matches")


def reject_project(root, error, **deps):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Entry.pr"
        path.write_text(root + "\n")
        for name, text in deps.items():
            (path.parent / f"{name}.pr").write_text(text + "\n")
        result = infer(path)
        oracle = subprocess.run([sys.argv[1], "check", path], text=True, capture_output=True)
        if (not oracle.returncode or result.returncode != 1 or result.stdout
                or error not in re.sub(r"error(\[E\d+\]): ", r"\1 ", result.stderr)):
            sys.exit(f"{root}: expected {error!r}, got {result!r}, Rust {oracle!r}")
        print(f"{error}: rejection matches")


reject_project("fn f() =\n  let x = x\n  x", "unbound name x")
reject_project("fn plus(x : Int, y : Int) = x + y",
               "function plus in Entry clashes with method plus of class Num in the prelude")
# Classes, effects and operations are each known by one symbol, and methods,
# instance names and the entry's functions share one namespace.
WEIGH = "pub class Weigh(a)\n  weigh : (a) -> Int"
reject_project("class Weigh(a)\n  weigh : (a) -> Int\nclass Weigh(a)\n  heft : (a) -> Int",
               "class Weigh in Entry clashes with class Weigh in Entry")
reject_project("class Show(a)\n  render : (a) -> String",
               "class Show in Entry clashes with class Show in the prelude")
reject_project("import A\nimport B\nfn f() = 0",
               "method weigh of class Heft in B clashes with method weigh of class Weigh in A",
               A=WEIGH, B="pub class Heft(a)\n  weigh : (a) -> Int")
reject_project("import A (Weigh)\nimport B\ninstance intWeigh : Weigh(Int)\n  fn weigh(n) = n",
               "instance intWeigh in Entry clashes with instance intWeigh in B", A=WEIGH,
               B="import A (Weigh)\ninstance intWeigh : Weigh(Int)\n  fn weigh(n) = n + 1")
reject_project(WEIGH + "\ninstance one : Weigh(Int)\n  fn weigh(n) = n\nfn one() = 1",
               "function one in Entry clashes with instance one in Entry")
reject_project("import A (Weigh, weigh)\nfn f() = 0", "no public export A.weigh", A=WEIGH)
reject_project("effect Tick\n  tick() : Unit\neffect Tick\n  tock() : Unit",
               "effect Tick in Entry clashes with effect Tick in Entry")
reject_project("effect Mine\n  fail() : Unit",
               "operation fail of effect Mine in Entry clashes with operation fail of effect Fail in the compiler")
reject_project("fn f(x, x) = x", "duplicate binder x")
reject_project("import Absent\nfn f() = 0", "missing module Absent")
reject_project("import A (hidden)\nfn f() = 0", "no public export A.hidden",
               A="fn hidden() = 1")
reject_project("import A (x)\nimport B (x)\nfn f() = x()", "ambiguous name x",
               A="pub fn x() = 1", B="pub fn x() = 2")
reject_project("import A (x)\nfn f() = x()", "A.bad: type mismatch: expected Bool, got Int",
               A="pub fn x() = 1\nfn bad() : Bool = 0")
reject_project("fn f(x : Missing) = x", "unknown type or effect Missing")
reject_project("import A\nfn f(x : A.Secret) = x", "unknown type or effect A.Secret",
               A="type Secret = Secret(Int)")

reject_project("type Thing = Thing deriving (Serialize)", "unknown class in deriving: Serialize")
reject_project("type Marker = Marker\ntype Key = Key(Marker) deriving (Eq)\n"
               "fn same_key(x : Key, y : Key) = x == y", "cannot derive Eq for Key")
reject_project("type Marker = Marker\ntype Key(a) = Key(a) deriving (Eq)\n"
               "fn same_key(x : Key(Marker), y : Key(Marker)) = x == y",
               '[E3012] no instance for Eq')
reject_project("type Foo = Foo(Int) deriving (Ord)\nfn has_order(x : Foo, y : Foo) = x < y",
               '[E3012] no instance for Eq')
reject_project("import LeftSide as L\nimport RightSide as R\nfn same(x : R.Tag, y : R.Tag) = x == y",
               '[E3012] no instance for Eq',
               LeftSide="pub type Tag = LTag(Int) deriving (Eq)",
               RightSide="pub type Tag = RTag(Int)")
reject_project("fn negate(x : U64) = -x", '[E1015] Entry.negate: expected a signed operand, found U64')
reject_project("type Flag = Flag\ninstance eqFlag : Eq(Flag)\n  fn eq(x, y) = 42",
               "eqFlag.eq: type mismatch: expected Bool, got Int")
reject_project("import Dep (Flag)\nfn demo() = 1", "eqFlag.eq: type mismatch: expected Bool, got Int",
               Dep="pub type Flag = Flag\ninstance eqFlag : Eq(Flag)\n  fn eq(x, y) = 42")
reject_project("type Flag = Flag\ninstance eqFlag : Eq(Flag)\n"
               "  fn eq(x, y) = prim_args_count() == 0", "[E3006] eqFlag.eq: method effects {IO} exceed {}")
reject_project("type Box(a) = Box(a)\ninstance eqBox : Eq(Box(a))\n"
               "  fn eq(x, y) =\n    match (x, y) of\n      (Box(a), Box(b)) => a == b",
               '[E3012] eqBox.eq: no instance for Eq')
reject_project("class Measure(a)\n  size : (a) -> Int\n  cost : (a) -> Int\n"
               "instance measureInt : Measure(Int)\n  fn size(n) = n",
               "missing method measureInt.cost")
reject_project("type Res(a, b) = Bad(a) | Good(b)\ninstance mapRes : Functor(Res(a))\n"
               "  fn fmap(g, x) =\n    match x of\n      Bad(err) => Bad(g(err))\n"
               "      Good(v) => Good(g(v))", "[E1022] mapRes.fmap: type mismatch")
reject_project("import Data.List (map)\nclass Visit(f)\n"
               "  visit : ((a) -> b ! {| e}, f(a)) -> f(b) ! {| e}\n"
               "instance visitList : Visit(List)\n  fn visit(g, xs) =\n"
               "    let n = prim_args_count()\n    map(g, xs)", "[E3006] visitList.visit: method effects {IO} exceed {}")
reject_project("fn mismatch() = array_push(array_new(1, true), 42)", "[E1022]")
reject_project("fn no_io() : Int ! {} = prim_args_count()", "[E5004] Entry.no_io: incompatible rows {} and {IO}")
# A local binding takes two types only as a value that mentions no enclosing local.
reject_project("fn held(base : Int) : Int =\n  let pick = \\(x) -> if base > 0 then x else x\n"
               "  if pick(true) then pick(1) else 0", "[E1022]")
reject_project("fn same(x) = x\nfn made() : Int =\n  let e = same([])\n  let a = 1 :: e\n"
               "  let b = true :: e\n  0", "[E1022]")

check_coverage(run, reference)
check_frontend()
