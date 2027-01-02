"""Run with PYTHONPATH=scripts python3 tests/browser.py SITE BROWSER."""
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from wasm_stack import in_browser, TESTS


def check(site, browser):
    expected = {"first": "42\n", "expression": "42\n", "edit": "edited 漢\n", "import": "17\n",
                "precompile": "", "never-run": "", "joined": "prepared\n",
                "repeat": "17\n", "dependency": "18\n", "pure": "42\n",
                "recursion": "0\n", "restart": "ok\n", "editor": "changed\n", "inline": "43\n"}
    passed = set()
    for row in in_browser(site, browser):
        print(row, flush=True)
        name = row["name"]
        if name == "error":
            good = row["code"] != 0 and "E1022" in row["stderr"] and "Main.pr:1:19" in row["stderr"]
        elif name == "cancel":
            good = row["code"] != 0 and row["stderr"] == "Cancelled"
        elif name == "timeout":
            good = row["code"] != 0 and row["stderr"] == "Execution timed out"
        else:
            good = row["code"] == 0 and not row["stderr"] and row["stdout"] == expected[name]
        if name in {"first", "import", "repeat", "dependency", "pure", "recursion"}:
            good = good and row.get("phase") == "execute" and row["cached"] == (name == "repeat")
        if name in {"precompile", "never-run"}:
            good = good and row.get("phase") == "compile" and not row["cached"]
        if name == "joined":
            good = good and row.get("phase") == "execute" and row["cached"]
        if good:
            passed.add(name)
    missing = expected.keys() | {"error", "cancel", "timeout"}
    assert not missing - passed, missing - passed


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        site = Path(tmp)
        for directory in ("pkg", "play"):
            shutil.copytree(Path(sys.argv[1]) / directory, site / directory)
        shutil.copy(TESTS / "editor.html", site / "stack.html")
        check(site, sys.argv[2])
        book = Path(sys.argv[1])
        if (book / "stdlib/path.html").is_file():
            for folder in ("stdlib", "packages", "theme"):
                shutil.copytree(book / folder, site / folder)
            for file in book.glob("*.js"):
                shutil.copy(file, site)
            shutil.copy(TESTS / "book.html", site / "stack.html")
            results = list(in_browser(site, sys.argv[2]))
            print(results, flush=True)
            assert len(results) == 16 and all(r["code"] == 0 for r in results), results
        if (book / "viewer/index.html").is_file():
            shutil.copytree(book / "viewer", site / "viewer")
            shutil.copy(TESTS / "viewer.html", site / "stack.html")
            results = list(in_browser(site, sys.argv[2]))
            print(results, flush=True)
            assert results == [{"name": "viewer navigation", "code": 0}], results
        if (book / "debug/index.html").is_file():
            shutil.copytree(book / "debug", site / "debug")
            shutil.copy(TESTS / "debug.html", site / "stack.html")
            results = list(in_browser(site, sys.argv[2]))
            print(results, flush=True)
            assert results == [{"name": "debugger replay", "code": 0}], results
