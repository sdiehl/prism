"""The v2 namespace and object contracts shared with the legacy comparison."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from graph_roundtrip import CHANGED, SOURCE, historical, require, run

EDITED = CHANGED + r"""
fip fn through(x : Int) : Int = x
fbip fn same(x : Int) : Int = x
fn is_even_rec(x : Int) : Bool = if x == 0 then true else is_odd_rec(x - 1)
fn is_odd_rec(x : Int) : Bool = if x == 0 then false else is_even_rec(x - 1)
fn self_rec(x : Int) : Int = if x == 0 then 0 else self_rec(x - 1)
fn pair_up(x : Int) = (x, x)
fn split_up(x : Int) = let (a, b) = pair_up(x) in a + b
fn call_it(f : (Int) -> Int, x : Int) = f(x)
fn mention(x : Int) = call_it(\(y) -> y + 1, x)
fn greet() = println("λ")
"""
HELPERS = """fn bump(x : Int) = x + 1
pub fn extra() = bump(3)
"""
IMPORTED = "import Extra (extra)\n" + SOURCE.replace("x + 7", "x + extra()") + """
type Box(a) = Box(a)
fn id_open(x) = x
"""
PRIVATE = """type Box = Box(Int)
fn project(x : Box) = match x of { Box(n) => n }
pub fn extra() = project(Box(3))
"""
HANDLERS = """import Extra (extra)
effect Ask
  ask() : Int
fn request() : Int ! {Ask} = ask()
fn answer() = handle request() with { ask() resume k => k(4), return x => x }
fn implicit() = handle request() with { ask() resume k => k(4) }
fn main() = println(extra() + answer() + implicit())
"""

CASES = {
    "handlers": (HANDLERS, PRIVATE),
    "base": (SOURCE, None),
    "edited": (EDITED, None),
    "imports": (IMPORTED, HELPERS),
}


def identity(path):
    rows = (path / "index/names").read_text().splitlines()
    require(rows[0] == "prism-store-names\tv1", "unexpected name index")
    names = dict(row.split("\t") for row in rows[1:])
    require(len(names) == len(rows) - 1, "duplicate binding")
    payload = sha256()
    for address in sorted(set(names.values())):
        shard = path / "objects" / address[:2] / address[2:]
        payload.update(sha256(shard.read_bytes()).digest())
    return {"namespace": path.name, "names": names, "payload": payload.hexdigest()}


def check(driver):
    pins = json.loads(Path(__file__).with_name("store_pins.json").read_text())
    require(pins.keys() == CASES.keys(), "incomplete store pins")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        tool = historical(driver, root)
        for name, (program, helper) in CASES.items():
            folder = root / name
            folder.mkdir()
            entry = folder / "Graph.pr"
            entry.write_text(program)
            if helper:
                (folder / "Extra.pr").write_text(helper)
            generation = run(folder, tool, "store", "refresh", folder / "cache", entry)
            actual = identity(Path(generation.decode().strip()))
            expected = pins[name]
            delta = sorted(k for k in actual["names"].keys() | expected["names"].keys()
                           if actual["names"].get(k) != expected["names"].get(k))
            require(actual == expected, f"{name}: store identity mismatch, changed bindings {delta}, "
                    f"expected {expected['namespace']}, got {actual['namespace']}")
    print(f"{len(pins)} pinned store generations agree", flush=True)
