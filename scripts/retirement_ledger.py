"""Inventory the six integration binaries without crediting unproved replacements.

Source markers include macro templates. The nextest list, when supplied, records
actual expanded test IDs separately, including ignored and host-specific tests.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

TESTS = Path(__file__).resolve().parents[1] / "tests"
PIN = TESTS / "toolchain/retained.tsv"
SUITES = {
    "frontend": "diagnostics, parser and formatter laws, scope and row soundness",
    "compiler": "solver and verifier invariants, optimization engagement, incremental caches",
    "native": "ABI, allocation, ownership, leaks and cross-tier execution",
    "differential": "effect ordering, replay, suspension and deterministic scheduling",
    "snapshots": "pipeline structure, artifact identity and pinned interpreter outputs",
    "tooling": "CLI contracts, package resolution, store interoperability and lineage",
}


def inventory(binary):
    root = TESTS / f"{binary}.rs"
    modules = re.findall(r'#\[path = "(.*?)"\]', root.read_text())
    files = {}
    cases = []
    for path in [root, *(TESTS / module for module in modules)]:
        key = path.relative_to(TESTS).as_posix()
        text = path.read_text()
        files[key] = sha256(text.encode()).hexdigest()
        for marker in re.finditer(r"(?m)^[ \t]*#\[test\]", text):
            name = re.search(r"\bfn\s+(\$?\w+)", text[marker.end():])[1]
            cases.append(dict(file=key, line=text.count("\n", 0, marker.start()) + 1, name=name))
    return dict(obligation=SUITES[binary], disposition="retain", sources=files, declarations=cases)


def expanded(document, binary):
    tests = document["rust-suites"]["prism::" + binary]["testcases"]
    if not tests:
        raise ValueError(f"{binary}: no discovered cases")
    return {name: dict(ignored=case["ignored"], filter=case["filter-match"]["status"])
            for name, case in sorted(tests.items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--nextest", type=Path)
    parser.add_argument("--review", action="store_true", help="print proposed inventory for review")
    args = parser.parse_args()
    suites = {name: inventory(name) for name in SUITES}
    rows = []
    for name, suite in suites.items():
        fingerprint = sha256(json.dumps(suite["sources"], sort_keys=True).encode()).hexdigest()
        rows.append(f"{name}\t{len(suite['declarations'])}\t{fingerprint}\n")
    if args.nextest:
        document = json.loads(args.nextest.read_text())
        for name, suite in suites.items():
            suite["expanded"] = expanded(document, name)
    args.receipt.write_text(json.dumps(suites, indent=2) + "\n")
    if args.review:
        print("".join(rows), end="")
    elif "".join(rows) != PIN.read_text():
        raise SystemExit("Rust obligations changed. Review the receipt and tests/toolchain/retained.tsv.")


if __name__ == "__main__":
    main()
