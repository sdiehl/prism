"""Run historical checker failures and the old syntax corpus on both installed CLIs."""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from retirement import digest, identity, run

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from faults import CASES, CHECKER


def probe(tool, files, entry, code):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, source in files.items():
            (root / name).write_bytes(source)
        p = run([tool, "check", entry], root)
        errors = sorted(set(re.findall(rb"\bE\d{4}\b", p.stderr)))
        expected = [code.encode()] if code else []
        if p.returncode != int(bool(code)) or errors != expected:
            raise ValueError((tool, entry, code, p.returncode, p.stderr[:600]))
        if any((root / name).read_bytes() != raw for name, raw in files.items()):
            raise ValueError(f"{entry} changed its input")
        return dict(status=p.returncode, code=code, stderr=digest(p.stderr))


def main(reference, successor, rust, output):
    syntax = sorted((rust / "tests/fixtures/syntax").glob("malformed*.pr"))
    if len(syntax) < 8:
        raise ValueError("incomplete syntax corpus")
    rows = {}

    def pair(entry, files, old, new):
        rows[entry] = dict(inputs={k: digest(v) for k, v in files.items()},
                           reference=probe(reference, files, entry, old),
                           installed=probe(successor, files, entry, new))

    for path in syntax:
        pair(path.name, {path.name: path.read_bytes()}, "E7100", "E7100")
    bad = b"fn bad(r) =\n  let User { name } = r?\n  name\n"
    pair("LetPattern.pr", {"LetPattern.pr": bad}, "E7100", "E7100")
    for name, code in [*CHECKER.items(), ("CheckerControl", None)]:
        names = [name]
        if name == "ImportedStack":
            names.append("Slow")
        if name in ("ImportedCallback", "QualifiedCallback"):
            names.append("Demand")
        if name == "CheckerControl":
            names.append("Safe")
        files = {f"{x}.pr": (CASES / f"{x}.pr.in").read_bytes() for x in names}
        # Pin the historical result independently. None requires a successful
        # v39 check with no error codes. The successor still has to reject
        # the same source with the exact code from CHECKER.
        old = {
            "PartialOnce": None,
            "RepeatField": None,
            "EscapePattern": None,
            "ScopeReturn": "E6053",
            "ScopeHelper": None,
            "ScopeStored": "E6052",
            "ScopeThrown": "E6052",
            "ScopeWhere": "E6053",
            "ScopePattern": "E6053",
            "ScopeScalar": "E6053",
            "ScopeFacts": "E6053",
            "UnhandledMain": None,
            "FakeClock": None,
            "NullableOpen": None,
            "NullableField": None,
            "OnceUnrestricted": "E1998",
            "ResidualRow": "E9997",
            "PipeStack": None,
            "AliasedCallback": "E6087",
            "RepeatedField": "E9996",
        }.get(name, code)
        pair(f"{name}.pr", files, old, code)
    # Observe both the binding and the generated wildcard fallback without
    # depending on the reference parser's private AST representation.
    fallback = b"""fn f(o : Option(Int)) : Int =
  let Some(x) = o else 0
  x + 1
fn main() =
  println(f(None))
  println(f(Some(5)))
"""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "Fallback.pr").write_bytes(fallback)
        for tool in (reference, successor):
            result = run([tool, "run", "Fallback.pr"], root)
            if result.returncode or result.stdout.removesuffix(b"=> ()\n") != b"0\n6\n":
                raise ValueError((tool, result.returncode, result.stdout, result.stderr[:300]))
    output.write_text(json.dumps(dict(fallback=digest(fallback), reference=identity(reference), installed=identity(successor),
                                      cases=rows), indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} paired checks passed, including a source-level duplicate-field rejection")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
