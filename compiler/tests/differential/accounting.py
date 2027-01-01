"""Cross-check coverage against a source inventory built outside the worker."""

from collections import Counter
from pathlib import Path
from shutil import copyfile, copytree
import json
import subprocess
import sys
from tempfile import TemporaryDirectory


def reference(phase, path):
    # Surface parsing depends only on these bytes. Avoid resolving the
    # compiler package and evaluating its manifest once per source file.
    if phase == "surface-syntax":
        with TemporaryDirectory() as folder:
            source = Path(folder) / path.name
            source.write_bytes(path.read_bytes())
            return json.loads(subprocess.check_output([sys.argv[1], "dump", phase, source]))
    return json.loads(subprocess.check_output([sys.argv[1], "dump", phase, path]))


def stage_sources(dest):
    # The worker, inventory and reference must see the same pinned packages.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
    try:
        from build import stage_reference
        stage_reference(dest)
        copyfile(Path(__file__).with_name("CoreWire.pr"), dest / "CoreWire.pr")
    finally:
        sys.path.pop(0)


# The successor generates a pair of walkers per reachable field shape.
# Pin the derivations independently of the worker's own inventory.
PLATE_SHAPES = {
    ("Core", "CoreType"): 4,
    ("Core", "Value"): 9,
    ("Core", "Comp"): 9,
    ("Lowered", "Action"): 3,
}
DERIVED_ORIGIN = 1 << 30


def inventory(entry, lib, reference, schemes=None):
    pending = [("<prelude>", lib / "prelude.pr"), (entry.stem, entry)]
    modules = set()
    bodies = Counter()
    headers = Counter()
    generated = Counter()
    while pending:
        owner, path = pending.pop()
        if owner in modules:
            continue
        modules.add(owner)
        for item in reference("surface-syntax", path)["items"]:
            kind = item["kind"]
            if kind == "import":
                name = ".".join(item["path"])
                rel = Path(*item["path"]).with_suffix(".pr")
                local = entry.parent / rel
                pending.append((name, local if local.exists() else lib / "std" / rel))
                continue
            key = (owner, item["name"], item["span"][0])
            if kind in {"fn", "const", "logic", "pattern"}:
                bodies[key] += 1
                if schemes is not None and kind != 'pattern':
                    schemes[owner + '.' + item['name']] += 1
            else:
                headers[key] += 1
            if kind == "data":
                for derive in item.get("deriving", []):
                    if derive["name"] == "Serialize":
                        instance = "serialize" + item["name"]
                        headers[owner, instance, derive["span"][0]] += 1
                        for method in ("encode", "decode"):
                            generated[owner, instance + "." + method] += 1
                        continue
                    if derive["name"] != "Plate":
                        continue
                    name = item["name"]
                    instance = "plate" + name
                    headers[owner, instance, derive["span"][0]] += 1
                    for method in ("children", "rebuild"):
                        generated[owner, instance + "." + method] += 1
                    generated[owner, "plate_take_" + name] += 1
                    for index in range(PLATE_SHAPES[owner, name]):
                        for role in ("kids", "fill"):
                            generated[owner, f"plate_{role}_{name}_{index}"] += 1
            if kind == "instance":
                for method in item["methods"]:
                    bodies[owner, item["name"] + "." + method["name"], method["span"][0]] += 1
    return modules, bodies, headers, generated


def check_report(run, reference, entry, lib):
    arguments = ("coverage", "--lib", lib.resolve(), entry.resolve())
    result = run(*arguments)
    if not result.stdout or result.stderr:
        raise AssertionError(result)
    again = run(*arguments)
    assert (again.returncode, again.stdout, again.stderr) == (result.returncode, result.stdout, result.stderr)
    modules, expected, expected_headers, generated = inventory(entry, lib, reference)
    details, _, _, summary = result.stdout.strip().split("\n\n")
    actual, headers = Counter(), Counter()
    counts = {name: Counter() for name in modules}
    for line in details.splitlines()[1:]:
        owner, name, offset, status, *reason = line.split("\t")
        if status == "header":
            headers[owner, name, int(offset)] += 1
            continue
        assert status in {"checked", "rejected", "skipped", "error"}, line
        if status != "checked":
            assert any(reason), line
        if status != "error" and int(offset) >= DERIVED_ORIGIN:
            assert status == "checked", line
            generated[owner, name] -= 1
        elif status != "error":
            actual[owner, name, int(offset)] += 1
        counts[owner][status] += 1
    assert not any(generated.values()), generated
    assert actual == expected, (expected - actual, actual - expected)
    assert headers == expected_headers, (expected_headers - headers, headers - expected_headers)
    totals = sum(counts.values(), Counter())
    counts["TOTAL"] = totals
    for line in summary.splitlines()[1:]:
        name, *numbers = line.split("\t")
        c = counts.pop(name)
        assert list(map(int, numbers)) == [
            c["checked"], c["rejected"], c["skipped"],
            c["checked"] + c["rejected"] + c["skipped"], c["error"],
        ], line
    assert not counts, counts
    incomplete = totals["rejected"] + totals["skipped"] + totals["error"] > 0
    assert result.returncode == int(incomplete), result.returncode
    print(f"{entry.name}: accounted for {sum(totals.values())} bodies in {len(modules)} modules")
    return result


def check_coverage(run, reference):
    with TemporaryDirectory() as root:
        folder = Path(root)
        lib = folder / "lib"
        (lib / "std").mkdir(parents=True)
        (lib / "prelude.pr").write_text("import Helpers (..)\nfn one() = 1\n")
        helpers = lib / "std/Helpers.pr"
        helpers.write_text("pub fn helper() = 1\n")
        dep = folder / "Dep.pr"
        dep.write_text("pub fn good() = one()\n")
        entry = folder / "Entry.pr"
        entry.write_text("import Dep (good)\nfn start() = good()\n")
        assert check_report(run, reference, entry, lib).returncode == 0
        # Strict checking stops at the first bad group. Coverage must keep
        # the good binding available to later groups across both failures.
        entry.write_text("fn first() : Bool = 1\nfn good() = 1\n"
                         "fn second() : Int = true\nfn after() = good()\n")
        strict = run("infer", "--lib", lib.resolve(), entry.resolve())
        assert strict.returncode == 1 and not strict.stdout
        assert "Entry.first:" in strict.stderr and "Entry.second:" not in strict.stderr
        mixed = check_report(run, reference, entry, lib)
        details = mixed.stdout.partition("\n\n")[0].splitlines()[1:]
        statuses = {name: status for owner, name, _, status, *_ in
                    (line.split("\t") for line in details) if owner == "Entry"}
        assert statuses == {"first": "rejected", "good": "checked",
                            "second": "rejected", "after": "checked"}, statuses
        # The graph sorts names, but the report preserves source order
        # within a recursive group and emits dependencies before their users.
        entry.write_text("fn z(n : Int) : Int = a(n)\n"
                         "fn caller(n : Int) = z(n)\n"
                         "fn a(n : Int) : Int = z(n)\n")
        recursive = run("infer", "--lib", lib.resolve(), entry.resolve())
        assert recursive.returncode == 0, recursive
        names = [line.partition(" : ")[0] for line in recursive.stdout.splitlines()]
        assert names == ["z", "a", "caller"], names
        entry.write_text("import Dep (good)\nfn start() = good()\n")
        helpers.write_text("pub fn helper() = 1\nfn blocked() = absent()\n")
        skipped = check_report(run, reference, entry, lib)
        assert skipped.returncode == 1 and "TOTAL\t4\t0\t1\t5\t0" in skipped.stdout
        helpers.write_text("pub fn helper() = 1\nfn broken() : Bool = 1\n")
        failed = check_report(run, reference, entry, lib)
        assert failed.returncode == 1 and "Helpers\tbroken" in failed.stdout
        dep.write_text("pub fn good() = one()\nfn bad() : Bool = 0\n")
        entry.write_text("import Dep (good)\nfn start() = good()\n"
                         "fn missing() = absent()\nfn after() = 1\n")
        failed = check_report(run, reference, entry, lib)
        assert "unbound name absent" in failed.stdout
        assert "TOTAL\t5\t3\t0\t8\t0" in failed.stdout
        (folder / "Nested").mkdir()
        (folder / "Nested/Types.pr").write_text("pub type Box = Box(Int)\n")
        entry.write_text("import Nested.Types\nfn echo_box(x : Nested.Types.Box) = x\n")
        helpers.write_text("pub fn helper() = 1\n")
        assert check_report(run, reference, entry, lib).returncode == 0
        entry.write_text("import Nested.Types (hidden)\n")
        invalid = check_report(run, reference, entry, lib)
        assert invalid.returncode == 1 and "no public export" in invalid.stdout
        entry.write_text("class Measure(a)\n  size : (a) -> Int\n"
                         "instance measureInt : Measure(Int)\n  fn size(n) = false\n")
        invalid = check_report(run, reference, entry, lib)
        assert invalid.returncode == 1 and "measureInt.size" in invalid.stdout
        assert "TOTAL\t2\t1\t0\t3\t0" in invalid.stdout
        entry.write_text("fn start() = 1\n")
        broken = ("class Measure(a)\n  size : (a) -> Int\n"
                  "instance measureInt : Measure(Int)\n  fn size(n) = false\n")
        for owner in [helpers, lib / "prelude.pr"]:
            owner.write_text(broken)
            invalid = check_report(run, reference, entry, lib)
            assert invalid.returncode == 1 and "measureInt.size" in invalid.stdout
            result = run("infer", "--lib", lib.resolve(), entry.resolve())
            assert result.returncode == 1 and "measureInt.size" in result.stderr, result

    # The worker sees only source files. The oracle inventories the same
    # snapshot separately and check_report compares two fresh processes.
    with TemporaryDirectory() as root:
        folder = Path(root)
        stage_sources(folder / "src")
        lib = folder / "lib"
        copytree("../prism/lib", lib)
        for entry in [folder / "src/Main.pr", folder / "src/CoreWire.pr"]:
            report = check_report(run, reference, entry, lib)
            assert report.returncode == 0, report.stdout.rsplit("\n\n", 1)[-1]
            parsed = run("parse", "--lib", lib, entry)
            summaries = report.stdout.strip().split("\n\n")[-1].splitlines()
            assert parsed.returncode == 0 and parsed.stdout == f"{len(summaries)-2} modules\n"
        with (folder / "src/Frontend/Lexer.pr").open("a") as lexer:
            lexer.write("\nfn invalid_dependency() : Bool = 42\n")
        broken = run("coverage", "--lib", lib, folder / "src/Main.pr")
        assert broken.returncode == 1 and any(
            line.startswith("Frontend.Lexer\tinvalid_dependency\t") and "\trejected\t" in line
            for line in broken.stdout.splitlines()
        ), broken.stderr
