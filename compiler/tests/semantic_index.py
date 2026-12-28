"""Read the installed compiler's linked Core index without a reference store."""
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def read_index(image, source):
    worker = image / "bin/frontend"
    if worker.is_file():
        output = subprocess.check_output([
            worker, "semantic-index", "--lib", image / "lib", source,
        ], text=True)
    else:
        # Invoke the same private worker role used by the bootstrap driver.
        with TemporaryDirectory() as tmp:
            worker = Path(tmp) / "bin/frontend"
            worker.parent.mkdir()
            worker.symlink_to((image / "bin/prism").resolve())
            output = subprocess.check_output([worker, "semantic-index", source], text=True)
    header, *lines = output.splitlines()
    schema, root = header.split("\t")
    assert schema == "prism.core-index/1" and re.fullmatch("[0-9a-f]{64}", root)
    rows = {}
    for line in lines:
        key, address, body, *links = line.split("\t")
        assert key not in rows
        assert all(re.fullmatch("[0-9a-f]{64}", h) for h in (address, body))
        rows[key] = address, body, tuple(filter(None, links))
    assert list(rows) == sorted(rows) and "def main" in rows
    for key, (_, _, links) in rows.items():
        assert rows.keys() >= set(links), (key, set(links) - rows.keys())
    return root, rows


def exercise(image):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Program.pr"

        def sample(name, var, delta, prefix=""):
            path.write_text(prefix + f"""fn {name}({var} : Int) =
  if {var} == 0 then 0 else {name}({var} - 1) + {delta}
fn main() = println({name}(2))
""")
            return read_index(image, path)

        root, first = sample("step", "x", 1)
        assert (root, first) == sample("step", "x", 1)
        _, renamed = sample("count", "y", 1, "fn unused() = 7\n")
        assert first["def step"][:2] == renamed["def count"][:2]
        assert first["def main"][:2] == renamed["def main"][:2]
        other, changed = sample("step", "x", 2)
        assert root != other
        assert first["def main"][1] == changed["def main"][1]
        for key in ("def step", "def main"):
            assert first[key][0] != changed[key][0]
        path.write_text("""import Data.Foldable (length)
fn count(xs : f(a)) : Int given Foldable(f) = length(xs)
fn same(x : t, y : t) : Bool given Eq(t) = x == y
fn main() = println(same(count([1, 2]), 2))
""")
        _, typed = read_index(image, path)
        assert {"def count", "def same"} <= typed.keys()
        path.write_text(path.read_text().replace("f(a)", "g(b)").replace("Foldable(f)", "Foldable(g)"))
        _, fresh = read_index(image, path)
        assert typed["def count"] == fresh["def count"]

        # Both methods erase to the same dictionary layout and call. A
        # different class requirement must still invalidate the definition.
        path.write_text("""class First(a)
  left_value : (a) -> Bool
class Second(a)
  right_value : (a) -> Bool
fn choose(x : a) : Bool given First(a) = left_value(x)
fn main() = ()
""")
        _, left = read_index(image, path)
        path.write_text(path.read_text().replace("given First(a) = left_value", "given Second(a) = right_value"))
        _, right = read_index(image, path)
        assert left["def choose"][0] != right["def choose"][0]

        hidden = path.with_name("Hidden.pr")
        hidden.write_text("type Box = Box(Int)\npub fn wrap(n : Int) = Box(n)\n")
        path.write_text("""import Hidden (wrap)
effect Ask
  ask() : Int
fn request() : Int ! {Ask} = ask()
fn answer() = handle request() with { ask() resume k => k(4), return x => x }
fn main() = wrap(answer())
""")
        _, initial = read_index(image, path)
        assert {"data Hidden@Box", "op ask", "def Hidden.wrap"} <= initial.keys()
        path.write_text(path.read_text().replace("k(4)", "k(5)"))
        _, edited = read_index(image, path)
        assert initial["def request"] == edited["def request"]
        assert initial["def main"][0] != edited["def main"][0]
    for source in ("src/Main.pr", "src/Compiler.pr"):
        root, rows = read_index(image, source)
        print(source, root, len(rows), "closed entries")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve())
