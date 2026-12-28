"""Compare independent source inference with the checked Rust declarations."""
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from accounting import inventory, reference, stage_sources

ROOT = Path(__file__).resolve().parents[2]
RUST = ROOT.parent / "prism"
BINARY = ROOT / "target/prism-in-prism"
ORACLE = ROOT / "target/scheme-oracle"


def build_oracle():
    # Cargo supplies the actual artifact paths, including target overrides.
    output = subprocess.check_output(
        ["cargo", "build", "--locked", "--lib", "--no-default-features", "--release",
         "--message-format=json"], cwd=RUST, text=True)
    artifacts = [json.loads(line) for line in output.splitlines()]
    files = [Path(f) for a in artifacts if a["reason"] == "compiler-artifact"
             for f in a["filenames"]]
    deps = sorted({f.parent for f in files})
    library, = [f for f in files if f.name == "libprism.rlib"]
    subprocess.run(["rustc", "--edition=2021", "-O", "--extern", f"prism={library}",
                    *(f"-Ldependency={d}" for d in deps),
                    Path(__file__).resolve().with_name("schemes.rs"), "-o", ORACLE],
                   cwd=RUST, check=True)


def compare(path):
    lib = RUST / "lib"
    with TemporaryDirectory() as empty:
        packets = subprocess.check_output(
            [BINARY, "schemes", "--lib", lib, path.resolve()], cwd=empty,
            env={"PATH": empty}, text=True)

    expected = Counter()
    _, _, _, generated = inventory(path, lib, reference, expected)
    # Instance methods have no scheme packet. The remaining generated
    # helpers are private to this compiler and have no Rust counterpart.
    helpers = Counter(f"{owner}.{name}" for owner, name in generated if "." not in name)
    assert not helpers & expected
    expected.update(helpers)
    actual = Counter(line.partition("\t")[0] for line in packets.splitlines())
    if expected != actual:
        sys.exit(f"{path}: missing {expected - actual}, unexpected {actual - expected}")
    packets = "".join(line for line in packets.splitlines(keepends=True)
                      if line.partition("\t")[0] not in helpers)
    subprocess.run([ORACLE, path], input=packets, text=True, check=True)
    return dict(line.split("\t") for line in packets.splitlines())


def check_comparator():
    path = Path("fixtures/modules/Schemes.pr")
    records = compare(path)

    def test(name, packet, agrees):
        line = f"{name}\t{json.dumps(packet)}\n"
        result = subprocess.run([ORACLE, path], input=line, capture_output=True, text=True)
        if result.returncode != int(not agrees) or (not agrees and name not in result.stderr):
            raise AssertionError(result)

    name = "Schemes.same_first"
    packet = json.loads(records[name])
    packet[0].reverse()
    test(name, packet, True)
    body, goal = packet[2]["Tuple"]
    # Move the exact same predicate to a different quantified variable.
    goal["Con"][1][0] = body["Fun"][0][-1]
    test(name, packet, False)
    name = "Schemes.separate"
    packet = json.loads(records[name])
    function = packet[2]["Tuple"][0]["Fun"]
    # Keep both callback rows, but forward the other callback's tail.
    function[2] = function[0][1]["Fun"][2]
    test(name, packet, False)


def check_store_wire():
    files = json.loads((ROOT / "fixtures/store/snapshot.json").read_text())
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / "src", work / "src")
        client = work / "src/StoreWire.pr"
        shutil.copyfile(Path(__file__).with_name(client.name), client)
        tool = work / "roundtrip"
        # Rust still generates and decodes the independent reference objects.
        host = os.environ.get("PRISM_HOST")
        builder = [host, "build", "--backend-opt", "0"] if host else [sys.argv[1]]
        subprocess.run([*builder, client, "-o", tool], check=True, timeout=300)
        example = work / "all-tags"
        h = subprocess.check_output([ORACLE, example, "--store-example"], text=True).strip()
        files[f"objects/{h[:2]}/{h[2:]}"] = example.read_bytes().hex()
        count = 0
        for path, value in files.items():
            if not path.startswith("objects/"):
                continue
            address = "".join(path.split("/")[1:])
            original, rebuilt = work / "input", work / "output"
            original.write_bytes(bytes.fromhex(value))
            rebuilt.unlink(missing_ok=True)
            subprocess.run([tool, address, original, rebuilt], check=True, timeout=15)
            assert rebuilt.read_bytes() == original.read_bytes(), address
            subprocess.run([ORACLE, rebuilt, "--decode-store"], check=True, capture_output=True)
            count += 1
        assert count > 0
        print(f"{count} definitions re-encoded byte-for-byte and decoded in Rust")


def operator_cases(root):
    # Exercise both directions. Checking a literal against a concrete type
    # and selecting a class for an already concrete operand fail differently.
    (root / "Leaf.pr").write_text("pub fn get_value() = true\n")
    for i, operand in enumerate(("get_value()", "true", '"text"')):
        for j, op in enumerate(("+", "-", "*", "/", "%")):
            path = root / f"Arithmetic{i}{j}.pr"
            prefix = "import Leaf (get_value)\n" if i == 0 else ""
            path.write_text(f"{prefix}fn main() = {operand} {op} 1\n")
            yield path
    for i, expr in enumerate(("1 + true", '1 + "text"', "true == 1", "true < 1", "true + true")):
        path = root / f"Mixed{i}.pr"
        path.write_text(f"fn main() = {expr}\n")
        yield path


def certificate_cases(root):
    (root / "Leaf.pr").write_text('pub fn zero(x : Int) : Bool @ {bounded_stack, noalloc} = x == 0\n')
    body = """import Leaf (zero)
let limit : Int = 0
fn done(x : Int) : Bool @ {bounded_stack, noalloc} = zero(x) || x == limit
fn any_zero(xs : List(Int)) : Bool @ bounded_stack =
  match xs of
    [] => false
    n :: rest => done(n) || any_zero(rest)
fn copy(xs : List(Int)) : List(Int) @ bounded_stack =
  match xs of
    [] => []
    n :: rest => Cons(n, copy(rest))
fn main() = any_zero(copy([0]))
"""
    valid = root / "Accept.pr"
    valid.write_text(body)
    subprocess.run([sys.argv[1], "check", valid], check=True)
    if json.loads(subprocess.check_output([BINARY, "check-json", "--lib", RUST / "lib", valid])):
        sys.exit("valid imported cost and tail positions rejected")
    left = root / "Left.pr"
    left.write_text(body.replace("done(n) || any_zero(rest)", "any_zero(rest) || done(n)"))
    shadow = root / "Shadow.pr"
    shadow.write_text(body.replace("done(x : Int)", "done(x : Int, zero : (Int) -> Bool)")
                      .replace("done(n)", "done(n, zero)"))
    for path, code in [(left, "E6080"), (shadow, "E6076")]:
        ref = subprocess.run([sys.argv[1], "check", path], capture_output=True, text=True)
        actual = json.loads(subprocess.check_output([BINARY, "check-json", "--lib", RUST / "lib", path]))
        if not ref.returncode or code not in ref.stderr or [d["code"] for d in actual] != [code]:
            sys.exit(f"{path}: expected {code}, got {ref.stderr!r} and {actual!r}")


def check_diagnostics():
    with TemporaryDirectory() as root:
        compare_diagnostics(list(operator_cases(Path(root).resolve())))
    with TemporaryDirectory() as root:
        certificate_cases(Path(root).resolve())


def compare_diagnostics(generated):
    negatives = sorted(Path("tests/negative").glob("*error.pr.in"))
    rows = Path(__file__).with_name("certificate-codes.tsv").read_text().splitlines()[1:]
    certificates = {RUST / entry: code for entry, code in (row.split("\t") for row in rows)}
    for path in [*negatives, *certificates, *generated]:
        if path.name in {"lex_error.pr.in", "parse_error.pr.in"}:
            # The validated checker wraps lexer failures as parse failures.
            raw = subprocess.check_output([sys.argv[1], "dump", "syntax-diagnostics", path])
            first = json.loads(raw)["diagnostics"][0]
            lo, hi = first["span"]
            raw_error = f"{first['code']} at bytes {lo}..{hi}"
        else:
            raw_error = None
        expected = subprocess.check_output([ORACLE, path, "--diagnostic"], text=True).strip()
        with TemporaryDirectory() as empty:
            payload = subprocess.check_output(
                [BINARY, "check-json", "--lib", RUST / "lib", path.resolve()],
                cwd=empty, env={"PATH": empty}, text=True)
        diagnostic, = json.loads(payload)
        if raw_error:
            raw = subprocess.run([BINARY, path.resolve()], text=True, capture_output=True)
            if raw.returncode != 1 or raw.stderr != f"{path.resolve()}: {raw_error}\n":
                sys.exit(f"{path}: expected surface detail {raw_error!r}, got {raw!r}")
            if not diagnostic["message"] or "at bytes" in diagnostic["message"]:
                sys.exit(f"{path}: expected a readable diagnostic, got {diagnostic!r}")
        primary = diagnostic["primary"]
        actual = f"{diagnostic['code']} at bytes {primary['start']}..{primary['end']}"
        if (actual != expected or Path(primary["file"]) != path.resolve()
                or diagnostic["code"] != certificates.get(path, expected.split()[0])):
            sys.exit(f"{path}: expected {expected!r}, got {diagnostic!r}")
    print(f"{len(negatives) + len(certificates) + len(generated)} matching diagnostic codes and byte spans")


if __name__ == "__main__":
    build_oracle()
    check_comparator()
    check_store_wire()
    check_diagnostics()
    with TemporaryDirectory() as folder:
        sources = Path(folder) / "src"
        stage_sources(sources)
        for entry in ["CoreWire.pr", "Main.pr"]:
            compare(sources / entry)
