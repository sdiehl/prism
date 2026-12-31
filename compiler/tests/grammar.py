"""Check the book's EBNF and operator table with the self-hosted surface parser."""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def surface(frontend, path):
    return json.loads(subprocess.check_output([frontend, path], timeout=60))["items"]


def vocabulary(frontend, grammar, spec):
    anchors = re.findall(r"\(\* ANCHOR: (\w+) \*\)", grammar)
    ends = re.findall(r"\(\* ANCHOR_END: (\w+) \*\)", grammar)
    includes = re.findall(r"{{#include ../../models/grammar\.ebnf:(\w+)}}", spec)
    assert anchors and anchors == ends == includes, (anchors, ends, includes)
    # Parse the actual keyword declarations rather than keeping another list.
    lexer = surface(frontend, ROOT / "lib/std/Syntax/Lex/Vocabulary.pr")
    words = {item["name"]: {word["value"] for word in item["body"]["items"]}
             for item in lexer if item.get("name") in ("lx_lower_keywords", "lx_upper_keywords")}
    lower, upper = words["lx_lower_keywords"], words["lx_upper_keywords"]
    table = spec.split("### 3.2 Keywords")[1].split("A second set")[0]
    reserved = set(re.findall(r"`(\w+)`", table))
    assert reserved == lower, reserved ^ lower
    scalars = spec.split("The built-in type names")[1].split("are also reserved")[0]
    assert set(re.findall(r"`(\w+)`", scalars)) == upper
    terminals = set(re.findall(r'"(\w+)"', grammar))
    missing = (lower | upper) - terminals
    assert not missing, missing
    assert {"Shape", "finally", "0b", "0x"} <= terminals
    return len(lower | upper)


def without_spans(value):
    if isinstance(value, list):
        return [without_spans(x) for x in value]
    if isinstance(value, dict):
        return {k: without_spans(v) for k, v in value.items() if k != "span"}
    return value


def grouping(frontend, path, grammar, spec):
    table = spec.split("### 4.1 Operator Precedence")[1].split("\n\nThe list operator")[0]
    operators = {}
    for level, cells, assoc in re.findall(r"^\| (\d+) +\| (.*?) +\| (left|right|none) +\|", table, re.M):
        if int(level) < 13:
            for op in re.findall(r"`([^`]+)`", cells):
                operators[op.replace("\\|", "|")] = (int(level), assoc)
    binary = re.search(r"^binop\s+->.*(?:\n[ \t]+\|.*)*", grammar, re.M)[0]
    power = re.search(r"^powexpr .*", grammar, re.M)[0]
    documented = set(re.findall(r'"([^"]+)"', binary + power))
    assert operators.keys() == documented, operators.keys() ^ documented
    pairs = [("-a ^ b", "-(a ^ b)"), ("a ^ -b", "a ^ (-b)"), ("-a * b", "(-a) * b")]
    for a, (level, assoc) in operators.items():
        for b, (other, _) in operators.items():
            expr = f"x {a} y {b} z"
            if level == other and assoc == "none":
                path.write_text(f"fn example() = {expr}\n")
                p = subprocess.run([frontend, path], capture_output=True, timeout=30)
                assert p.returncode == 1 and b"E7100" in p.stderr, (expr, p)
                continue
            left = level > other or (level == other and assoc == "left")
            pairs.append((expr, f"(x {a} y) {b} z" if left else f"x {a} (y {b} z)"))
    # Compare actual trees with explicitly parenthesized trees, including
    # operators that elaborate into distinct nodes such as pipe and cons.
    path.write_text("".join(f"fn example{i}_{j}() = {expr}\n"
                            for i, pair in enumerate(pairs) for j, expr in enumerate(pair)))
    items = surface(frontend, path)
    assert len(items) == len(pairs) * 2
    for i, pair in enumerate(pairs):
        lhs, rhs = items[2*i:2*i+2]
        assert without_spans(lhs["body"]) == without_spans(rhs["body"]), pair
    return len(operators) ** 2 + 3


def check(frontend):
    grammar = (ROOT / "models/grammar.ebnf").read_text()
    spec = (ROOT / "docs/src/spec.md").read_text()
    grammar = re.sub(r"--[^\n]*", "", grammar)
    words = vocabulary(frontend, grammar, spec)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.pr"
        count = grouping(frontend, path, grammar, spec)
        path.write_text("""type Grid(s : Shape) = Grid(Tensor(Float, {i: 2, j: n | s}))
fbip(2) fn identity(x) = x
fn literal() = 0x1_fi64
fn binary() = 0b1010_0110u64
fn cleanup() = handle 1 with { return x => x, finally => () }
""")
        grid, budget, literal, binary, cleanup = surface(frontend, path)
        assert grid["param_kinds"] == ["shape"]
        shape = grid["ctors"][0]["args"][0]["args"][1]
        assert shape["kind"] == "shape" and shape["row"]["tail"] == "s"
        assert [axis["name"] for axis in shape["row"]["labels"]] == ["i", "j"]
        assert budget["fip"] == "fbip(2)"
        for item, value, suffix in [(literal, "31", "i64"), (binary, "166", "u64")]:
            assert item["body"]["value"] == value and item["body"]["suffix"] == suffix
        assert [arm["kind"] for arm in cleanup["body"]["arms"]] == ["return", "finally"]
    print(f"Grammar matched {words} keywords and {count} operator cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("grammar checks require assertions")
    check(Path(sys.argv[1]).absolute())
