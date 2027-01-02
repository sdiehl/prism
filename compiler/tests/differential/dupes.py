"""Compare compiler-authored definitions by their full namespace digests."""
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys

BASELINE = Path(__file__).with_suffix(".tsv")
FUNCTION = re.compile(r"^(?:(?:pub|total|partial|f(?:b)?ip(?:\(\d+\))?) )*fn (\w+)\b")


def declarations(src):
    locations = {}
    for path in sorted(src.rglob("*.pr")):
        if not path.resolve().is_relative_to(src.resolve()):
            continue
        module = ".".join(path.relative_to(src).with_suffix("").parts)
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if found := FUNCTION.match(line):
                locations[module + "." + found[1]] = f"{path}:{number}"
    return locations


def groups(compiler, src, entries, *, authored=None, pin=False):
    locations = declarations(authored or src)
    own, other = defaultdict(set), defaultdict(set)
    for entry in entries:
        result = subprocess.check_output([compiler, "dump", "namespace", src / (entry + ".pr")])
        count = 0
        for definition in json.loads(result)["defs"]:
            key = definition["hash"]
            if not re.fullmatch("[0-9a-f]{64}", key):
                raise ValueError("expected a full behaviour hash")
            name = definition["meta"]["name"]
            symbol = name.replace("@", ".") if "." in name or "@" in name else entry + "." + name
            if symbol in locations:
                own[key].add(symbol)
                count += 1
            elif "." in name and "$" not in name:
                other[key].add(name)
        if not count:
            raise ValueError(f"no authored functions found for {entry}")
    for key in sorted(own.keys() & other.keys()):
        print("dependency match", sorted(own[key]), sorted(other[key]))
    groups = set()
    for digest, names in own.items():
        if len(names) > 1:
            row = "\t".join(sorted(names))
            groups.add(f"{digest}\t{row}" if pin else row)
    return groups, locations


def main():
    # The staged imports include compatibility modules and vendor sources.
    authored = Path(__file__).resolve().parents[2] / "src"
    found, locations = groups(sys.argv[1], Path("src"), ("Main", "Compiler", "Driver"), authored=authored, pin=True)
    expected = set(BASELINE.read_text().splitlines())
    for group in sorted(found - expected):
        print("duplicate", *(f"{name} ({locations[name]})" for name in group.split("\t")[1:]))
    for group in sorted(expected - found):
        print("stale exception", group)
    print(f"{len(found)} exact duplicate groups")
    return found != expected


if __name__ == "__main__":
    sys.exit(main())
