from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from dupes import groups


def test_imports(compiler):
    with TemporaryDirectory() as tmp:
        src = Path(tmp)
        (src / "Shared.pr").write_text("pub fn inc(x : Int) = x + 1\n")
        for name in ("First", "Second"):
            (src / f"{name}.pr").write_text("import Shared (inc)\nfn main() = println(inc(2))\n")
        entries = ("First", "Second")
        # The two independent entry points are duplicates, the shared import isn't.
        expected = {"First.main\tSecond.main"}
        assert groups(compiler, src, entries)[0] == expected
        with (src / "Second.pr").open("a") as out:
            out.write("fn renamed(y : Int) = y + 1\n")
        assert groups(compiler, src, entries)[0] == expected | {"Second.renamed\tShared.inc"}


if __name__ == "__main__":
    test_imports(sys.argv[1])
