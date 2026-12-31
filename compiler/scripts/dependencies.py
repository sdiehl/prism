"""Inventory Rust handover dependencies. Static findings require review."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TOKEN = re.compile(r"(?<![\w-])(?:cargo|rustc|rustup|core-native|RUST|PRISM_HOST|"
                   r"COMPILER|stage0|\.\./prism\b|\{\{(?:checkout|compiler)\}\}|"
                   r"seed\.verify|prism-cli|prism-core)(?![\w-])")
RECIPE = re.compile(r"^([a-z][\w-]*)[^:]*:(?![=])\s*(.*)$")
SCRIPTS = re.compile(r"(?:scripts|tests|benches)/[\w./-]+\.(?:py|sh)")


def category(file, line):
    if file.startswith("src/") or file == "scripts/prism":
        return "installed-review"
    if "core-native" in line:
        return "compatibility-bridge"
    if file == "scripts/rebuild.py":
        return "host-monitor"
    if file == "scripts/candidate.py" or file.startswith(".github/"):
        return "qualification"
    if file.startswith(("tests/", "benches/")) or file in (
            "scripts/native_matrix.py", "scripts/qualification.py", "scripts/regression.py"):
        return "reference-or-measurement"
    if "checkout" in line or "RUST" in line:
        return "sibling-checkout"
    return "seed-or-build"


def justfiles(root):
    return sorted((root.parent / "dev/just/compiler").glob("*.just"))


def findings(root):
    inputs = [*justfiles(root), root / "scripts/prism"]
    for folder in ("src", "scripts", "tests", "benches", ".github/workflows"):
        inputs.extend(p for p in (root / folder).rglob("*")
                      if p.suffix in (".py", ".sh", ".pr", ".yml", ".yaml"))
    for path in sorted(inputs):
        file = path.relative_to(root if path.is_relative_to(root) else root.parent).as_posix()
        if path.name == "dependencies.py":
            continue
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if line.lstrip().startswith(("#", "--")):
                continue
            hits = sorted(set(TOKEN.findall(line)))
            if hits:
                yield dict(file=file, line=number, matches=hits, text=line.strip(),
                           category=category(file, line))


def recipes(text):
    graph = {}
    current = None
    for line in text.splitlines():
        m = RECIPE.match(line)
        if m:
            current, needs = m.groups()
            graph[current] = (needs.split(), [])
        elif current and line.startswith(" "):
            graph[current][1].append(line)
    return graph


def audit(root):
    hits = list(findings(root))
    graph = recipes("\n".join(path.read_text() for path in justfiles(root)))
    rows = {}
    for name in sorted(graph):
        queue, visited, tools, files = [name], set(), set(), set()
        while queue:
            node = queue.pop()
            if node in visited or node not in graph:
                continue
            visited.add(node)
            needs, lines = graph[node]
            queue.extend(needs)
            body = "\n".join(lines)
            queue.extend(re.findall(r"\bjust ([\w-]+)", body))
            tools.update(TOKEN.findall(body))
            files.update(SCRIPTS.findall(body))
        rows[name] = dict(recipes=sorted(visited), tools=sorted(tools), scripts=sorted(files),
                          script_findings=sorted({r["category"] for r in hits if r["file"] in files}))
    return dict(schema="prism.dependencies/1", categories=Counter(r["category"] for r in hits),
                recipes=rows, findings=hits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = audit(ROOT)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["categories"])
