"""Inventory printed LLVM differences without asserting semantic equivalence."""
from collections import Counter
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from regression import PACKAGE
from native_matrix import checked_pair, digest

SYMBOL = re.compile(r'@([\w.$-]+)\(')
LOCAL = re.compile(r'%[\w.$-]+')
LABEL = re.compile(r'([\w.$-]+):$')


@dataclass
class Module:
    headers: list = field(default_factory=list)
    declarations: set = field(default_factory=set)
    globals: list = field(default_factory=list)
    signatures: dict = field(default_factory=dict)
    functions: dict = field(default_factory=dict)
    attributes: list = field(default_factory=list)


def body(signature, lines):
    # Only rename local SSA values and block labels. Retain types, literal
    # operands, branch targets, argument order and external symbol spellings.
    ids = {}

    def local(m):
        return '%' + str(ids.setdefault(m[0], len(ids)))

    signature = LOCAL.sub(local, signature)
    blocks = [[]]
    for raw in lines:
        line = raw.partition(';')[0].strip()
        if not line:
            continue
        if line == '}':
            return signature, blocks
        if match := LABEL.fullmatch(line):
            blocks.append([LOCAL.sub(local, '%' + match[1]) + ':'])
        else:
            blocks[-1].append(LOCAL.sub(local, line))
    raise ValueError("unterminated definition")


def module(text):
    result = Module()
    lines = iter(text.splitlines())
    for line in lines:
        if not line or line.startswith(';'):
            continue
        if line.startswith('define '):
            name = SYMBOL.search(line)[1]
            if name in result.functions:
                raise ValueError(f"duplicate definition {name}")
            result.signatures[name], result.functions[name] = body(line, lines)
        elif line.startswith('declare '):
            result.declarations.add(line)
        elif line.startswith(('target ', 'source_filename')):
            result.headers.append(line)
        elif line.startswith('@'):
            result.globals.append(line)
        else:
            result.attributes.append(line)
    if not result.functions:
        raise ValueError("no functions")
    return result


def partition(names):
    groups = Counter()
    for n in names:
        if n.startswith("prismfn_ZslowerZd"):
            groups["effect_support"] += 1
        elif n.startswith("prismfn_"):
            groups["functions"] += 1
        else:
            groups["helpers"] += 1
    return groups


def calls(blocks):
    return Counter(match[1] for block in blocks for line in block
                   for match in SYMBOL.finditer(line) if match[1].startswith("prism_"))


def inputs(text, parsed):
    """Describe actual emitted inputs, including helpers absent from the other side."""
    runtime = Counter()
    for blocks in parsed.functions.values():
        runtime.update(calls(blocks))
    return dict(sha256=digest(text.encode()), headers=parsed.headers,
                runtime=dict(runtime), body_lines=sum(len(b) for body in parsed.functions.values()
                                                       for b in body))


def differences(left, right):
    return {k: right.get(k, 0) - left.get(k, 0) for k in sorted(left.keys() | right.keys())
            if left.get(k, 0) != right.get(k, 0)}


def compare(left, right):
    a, b = module(left), module(right)
    common = sorted(a.functions.keys() & b.functions.keys())
    changed = [n for n in common if a.functions[n] != b.functions[n]]
    runtime = [n for n in changed if calls(a.functions[n]) != calls(b.functions[n])]
    control = [n for n in changed if len(a.functions[n]) != len(b.functions[n])]
    only_a = sorted(a.functions.keys() - b.functions.keys())
    only_b = sorted(b.functions.keys() - a.functions.keys())
    flags = [key for key in ("headers", "declarations", "globals", "attributes")
             if getattr(a, key) != getattr(b, key)]
    if only_a or only_b:
        flags.append("definition_set")
    signatures = [n for n in common if a.signatures[n] != b.signatures[n]]
    if signatures:
        flags.append("signatures")
    if changed:
        flags.append("shared_definitions")
    if left != right:
        flags.append("raw")
    rust, prism = inputs(left, a), inputs(right, b)
    return dict(inputs={"rust": rust, "prism": prism},
                helper_delta=differences(rust["runtime"], prism["runtime"]),
                differences=flags, shared=len(common), changed=changed, signatures=signatures,
                runtime_calls=runtime, block_counts=control,
                rust_only=partition(only_a), prism_only=partition(only_b),
                rust_symbols=only_a, prism_symbols=only_b), a, b


def audit(tool, directory):
    counts = Counter()
    rows = {}
    examples = []
    for path in sorted(directory.glob("*.rust.ll")):
        name = path.name.removesuffix(".rust.ll")
        checked_pair(directory, name)
        other = directory / f"{name}.prism.ll"
        for file in (path, other):
            subprocess.run([os.environ.get("LLVM_AS", "llvm-as"), file, "-o", os.devnull],
                           check=True, timeout=60)
        row, a, b = compare(path.read_text(), other.read_text())
        rows[name] = row
        counts.update(row["differences"])
        if row["changed"]:
            key = row["changed"][0]
            examples.append((name, key, a.functions[key], b.functions[key]))
    if not rows or set(rows) != {p.name.removesuffix(".prism.ll") for p in directory.glob("*.prism.ll")}:
        raise ValueError("incomplete LLVM pairs")
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "pairs.json"
        for start in range(0, len(examples), 8):
            batch = examples[start:start + 8]
            source.write_text(json.dumps([e[2:] for e in batch]))
            paths = json.loads(subprocess.check_output([tool, source], timeout=60))
            for (name, key, left, right), indexes in zip(batch, paths, strict=True):
                if not indexes:
                    raise ValueError(f"missing structural difference in {name}")
                rows[name]["first_change"] = dict(symbol=key, path=indexes,
                    rust=at(left, indexes), prism=at(right, indexes))
    print(len(rows), "modules", dict(counts))
    print(sum(r["shared"] for r in rows.values()), "shared definitions,",
          sum(len(r["changed"]) for r in rows.values()), "changed")
    for kind in ("runtime_calls", "block_counts"):
        print(sum(len(r[kind]) for r in rows.values()), kind, "differ")
    delta = Counter()
    for row in rows.values():
        delta.update(row["helper_delta"])
    print("Static call sites, Prism minus Rust (including private helpers)")
    for name, n in sorted(delta.items(), key=lambda item: -abs(item[1]))[:12]:
        print(f"{name}: {n:+d}")
    (directory / "llvm-audit.json").write_text(json.dumps(rows, indent=2, sort_keys=True) + "\n")


def at(tree, indexes):
    for i in indexes:
        if i >= len(tree):
            return None
        tree = tree[i]
    return tree


if __name__ == "__main__":
    reference, output = map(Path, sys.argv[1:])
    tool = output.absolute() / "ir-diff"
    subprocess.run([reference, PACKAGE / "tools/IrDiff.pr", "-o", tool], check=True)
    audit(tool, output)
