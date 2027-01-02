"""Present the solver to v39 when it generates executable code.

The old entry handler treats a polymorphic operation as a word. A nested
variable in a result or argument tuple fails E7405. Name those two payloads
as type parameters and fix them at each use. The cells route also needs
the handler in its caller to retain the ambient row. Copy that body from
the pinned library so it cannot diverge into a second solver.
"""
from pathlib import Path
from tempfile import TemporaryDirectory

import seed


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"v39 solver projection expected {count} occurrences of {old!r}")
    return text.replace(old, new)


def section(text, start, end):
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"ambiguous v39 solver section {start!r} to {end!r}")
    return text[text.index(start):text.index(end, text.index(start))]


def effect(d):
    return f"Solve({d}, Option((Int, {d})), (Int, {d}))"


def control(text):
    text = replace(text, "pub effect Solve(d)", "pub effect Solve(d, r, w)")
    text = replace(text, "sv_find(Int) : Option((Int, d))", "sv_find(Int) : r")
    text = replace(text, "sv_assign(Int, d) : Unit", "sv_put(w) : Unit")
    for spaces in (6, 4):
        before = "\n" + " " * spaces
        text = replace(text, before + "sv_assign(x, desc) resume k =>",
                       before + "sv_put(pair) resume k =>" + before + "  let (x, desc) = pair")
    text = replace(text, "Solve(d) | _", "Solve(d) | e", 2)
    text = replace(text, ") : (a, UnionFind(Int, d)) =", ") : (a, UnionFind(Int, d)) ! {| e} =")
    text = replace(text, "}) : a =", "}) : a ! {| e} =")
    return text.replace("Solve(d)", effect("d")) + (
        f"\npub fn sv_assign(x : Int, desc : d) : Unit @ bounded_stack ! {{{effect('d')}}} = sv_put((x, desc))\n"
    )


def caller(text, lib):
    imports = section(lib, "import Data.PagedArray", "import Data.Result")
    slots = section(lib, "type Slot", "-- | Run `action` for its result")
    handler = section(lib, "  var slots", "    return result => result")
    text = replace(text, "import Control.Fresh", imports + "import Control.Fresh")
    text = replace(text, "Solve, eval_solve, sv_assign,", "Solve, sv_put, sv_assign,")
    text = replace(text, "-- | Run a checking", slots + "-- | Run a checking")
    text = replace(text, "TcFail | _}", "TcFail | e}", 2)
    text = replace(text, "Result(a, TcError) ! {| _} =", "Result(a, TcError) ! {| e} =", 2)
    return replace(text, "  handle eval_solve(combine, action) with\n", handler)


def annotations(text):
    for line in text.splitlines():
        if "Solve(Sol)" in line and '"' in line and not line.lstrip().startswith("--"):
            raise ValueError("ambiguous Solve annotation in v39 staging")
    return text.replace("Solve(Sol)", effect("Sol"))


def stage(src):
    with TemporaryDirectory() as tmp:
        lib = Path(tmp) / "lib"
        seed.sources("lib", lib)
        code = control((lib / "std/Control/Solve.pr").read_text())
    module = src / "Control/Solve.pr"
    module.parent.mkdir(exist_ok=True)
    with module.open("x") as file:
        file.write(code)
    solver = src / "Solve.pr"
    solver.write_text(caller(solver.read_text(), code))
    for path in [solver, *(src / "Infer").rglob("*.pr")]:
        text = path.read_text()
        if "Solve(Sol)" in text:
            path.write_text(annotations(text))
