"""Check default effect lowering against the reviewed program inventory.

Regenerate with python3 scripts/effect_inventory.py --write after a release
build. Review the diff, including changes to case membership and rejections.
"""

import argparse
import difflib
import hashlib
import os
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tomllib

GOLDEN = Path("tests/effect_inventory.tsv")
HEADER = "# program\tsha256\tstrategy\n"
TIMEOUT_SECONDS = 180
MAX_WORKERS = 8
ENTRY = re.compile(r'\bentry = "([^"]+)"')

# Negative cleanup fixtures pin front-end rejections separately from lowerings.
REJECTIONS = {
    Path("tests/fixtures/language/finally") / f"{name}.pr": code
    for name, code in {
        "answers_int": "E1022",
        "sees_continuation": "E2000",
        "sees_return_binder": "E2000",
        "resumes_twice": "E6088",
        "cleanup_quits": "E6089",
        "cleanup_quits_through_a_call": "E6089",
        "two_cleanups": "E6090",
    }.items()
}


def programs():
    cases = {
        Path(line.split("\t")[0]): Path(".")
        for line in Path("tests/cost_manifest.txt").read_text().splitlines()
        if line and not line.startswith("#")
    }
    for pattern in (
        "examples/**/*.pr",
        "tests/fixtures/tier_cross/*.pr",
        "tests/fixtures/tier_equiv/*.pr",
        "tests/fixtures/language/finally/*.pr",
        "tests/fixtures/language/handled_tail.pr",
        "tests/fixtures/language/multishot/state_placement.pr",
        "tests/fixtures/language/recursion/scheme_effects.pr",
        "tests/fixtures/parser/self_parse.pr",
        "tests/stdlib_fixtures/analysis_laws.pr",
        "tests/stdlib_fixtures/collection_laws.pr",
        "tests/stdlib_fixtures/guest_language.pr",
        "tests/stdlib_fixtures/recursion_laws.pr",
        "tests/stdlib_fixtures/scopes.pr",
        "tests/stdlib_fixtures/traversal.pr",
        "tests/stdlib_fixtures/unification.pr",
    ):
        cases.update((path, Path(".")) for path in Path(".").glob(pattern))
    for root in (Path("packages"), Path("examples")):
        for manifest in root.glob("*/prism.toml"):
            entry = tomllib.loads(manifest.read_text()).get("bin", {}).get("entry")
            if entry:
                cases[manifest.parent / entry] = manifest.parent
        for manifest in root.glob("*/prism.pr"):
            entry = ENTRY.search(manifest.read_text())
            if entry:
                cases[manifest.parent / entry[1]] = manifest.parent
    return sorted(cases.items(), key=lambda item: item[0].as_posix())


def classify(binary, case):
    path, root = case
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env["PRISM_COMPILER_CACHE"] = "0"

    def dump():
        return subprocess.run(
            [binary, "dump", "effect-plan", root if root != Path(".") else path],
            env=env,
            timeout=TIMEOUT_SECONDS,
            capture_output=True,
            text=True,
        )

    result = dump()
    rejection = REJECTIONS.get(path)
    if rejection and result.returncode and f"[{rejection}]" in result.stderr:
        return f"{path}\t{digest}\trejected-{rejection}\n"
    if rejection or result.returncode:
        raise RuntimeError(f"{path}: {result.stderr[:500]}")
    rows = dict(
        line.split(maxsplit=1)
        for line in result.stdout.splitlines()
        if line.startswith("strategy ")
    )
    return f"{path}\t{digest}\t{rows['strategy']}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("target/release/prism"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve()
    rows = []
    errors = []
    with ThreadPoolExecutor(max_workers=min(MAX_WORKERS, os.cpu_count() or 1)) as pool:
        jobs = [pool.submit(classify, binary, case) for case in programs()]
        for job in jobs:
            try:
                rows.append(job.result())
            except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
                errors.append(str(error))
    if errors:
        sys.exit("\n".join(errors))
    actual = HEADER + "".join(rows)
    if args.write:
        GOLDEN.write_text(actual)
        print(f"Wrote {len(rows)} programs to {GOLDEN}")
        return
    expected = GOLDEN.read_text()
    if expected != actual:
        sys.exit(
            "".join(
                difflib.unified_diff(
                    expected.splitlines(True),
                    actual.splitlines(True),
                    fromfile=str(GOLDEN),
                    tofile="current",
                )
            )
        )
    print(f"Checked {len(rows)} programs")


if __name__ == "__main__":
    main()
