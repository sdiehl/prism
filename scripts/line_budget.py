"""Check physical Rust lines in the working tree against reviewed ceilings."""

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BUDGET = Path("scripts/rust_lines.tsv")
LOWERING = "crates/prism-core/src/core/typed/effect_lower"
HEADER = """# Physical lines in tracked Rust sources, including comments and blank lines.
# prism covers the root package except tests. Module rows overlap their crate.
# Run just budget to check or just budget-ratchet to adopt reductions.
# Review increases and new rows explicitly in this file.
# subtree\tlines
"""


def tracked_rust():
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "*.rs"], cwd=ROOT)
    return [Path(p.decode()) for p in paths.split(b"\0") if p]


def groups(path):
    parts = path.parts
    if parts[0] == "tests":
        yield "tests"
    elif parts[0] in ("crates", "tools"):
        yield "/".join(parts[:2])
        if parts[:3] == ("crates", "prism-cli", "src"):
            yield "/".join(parts[:4]).removesuffix(".rs")
        if path.is_relative_to(LOWERING) or path == Path(LOWERING + ".rs"):
            yield LOWERING
    elif parts[0] == "src":
        # prism-compiler's library root is src/lib.rs. The public facade
        # and browser bindings remain in the root package.
        module = parts[1].removesuffix(".rs")
        yield "prism" if module in ("facade", "wasm") else "crates/prism-compiler"
        yield "src/" + module
    else:
        yield "prism"


def counts(root, paths):
    totals = Counter()
    for path in paths:
        if (
            {"generated", "fixtures"}.intersection(path.parts)
            or path.name in ("fixtures.rs", "generated.rs")
            or path.name.endswith(".generated.rs")
        ):
            continue
        try:
            data = (root / path).read_bytes()
        except FileNotFoundError:  # Tracked deletion awaiting staging.
            continue
        if data.lstrip().startswith((b"// @generated", b"// AUTO-GENERATED")):
            continue
        lines = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        for group in groups(path):
            totals[group] += lines
    return totals


def render(totals):
    return HEADER + "".join(f"{key}\t{totals[key]}\n" for key in sorted(totals))


def read_limits(file):
    limits = {}
    for number, line in enumerate(file.read_text().splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        key, _, value = line.partition("\t")
        if not key or key in limits or not value.isdecimal():
            raise ValueError(
                f"{file}:{number} invalid or duplicate budget row {line!r}"
            )
        limits[key] = int(value)
    return limits


def check(file, totals, ratchet):
    limits = read_limits(file)
    failures = []
    for key, actual in sorted(totals.items()):
        if key not in limits:
            failures.append(f"{key} has no budget ({actual} lines)")
        elif actual > limits[key]:
            failures.append(
                f"{key} uses {actual} of {limits[key]} (+{actual - limits[key]})"
            )
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        print(
            f"Reduce the code or explicitly update {file} in this change.",
            file=sys.stderr,
        )
        return 1
    if ratchet and limits != totals:
        file.write_text(render(totals))
        print(f"Lowered budgets in {file}")
    elif limits.keys() - totals.keys():
        print("Obsolete rows:", *sorted(limits.keys() - totals.keys()), file=sys.stderr)
        print("Run just budget-ratchet to remove them.", file=sys.stderr)
        return 1
    print(f"Rust line budgets passed for {len(totals)} groups")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ratchet", action="store_true", help="adopt reductions only")
    args = parser.parse_args()
    try:
        sys.exit(check(ROOT / BUDGET, counts(ROOT, tracked_rust()), args.ratchet))
    except (ValueError, OSError) as error:
        sys.exit(str(error))
