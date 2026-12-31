"""Inventory first diagnostics. A later elaboration refusal is a separate verdict."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess

import rejection
import structured


def run(*args):
    return subprocess.run(args, text=True, capture_output=True,
                          timeout=rejection.DEADLINE_SECONDS)


def compare(path):
    reference = run(structured.ORACLE, path, "--diagnostic")
    reference.check_returncode()
    expected = reference.stdout.strip()
    result = run(structured.BINARY, "check-json", "--lib", structured.RUST / "lib", path)
    result.check_returncode()
    errors = json.loads(result.stdout)
    entry = str(path.relative_to(structured.RUST)) if path.is_relative_to(structured.RUST) else None
    if entry in rejection.UNHANDLED:
        effect, lo, hi = rejection.UNHANDLED[entry]
        if (expected != "accepted" or len(errors) != 1
                or errors[0]["message"] != f"unhandled effect {effect} in main"):
            raise ValueError(f"{entry}: unexpected diagnostic change: {expected}, {errors}")
        expected = f"E5004 at bytes {lo}..{hi}"
    if expected == "accepted" and not errors:
        return expected
    actual, kind = "-", "missing"
    if errors:
        error = errors[0]
        actual = error["code"]
        span = error["primary"]
        if (expected.endswith("outside entry") and not span
                and actual == expected.split()[0]):
            return "code_only"
        if span:
            actual += f" at bytes {span['start']}..{span['end']}"
        if actual == expected and span and span["file"] == str(path):
            return "unhandled" if entry in rejection.UNHANDLED else "match"
        kind = "span" if actual.split()[0] == expected.split()[0] else "code"
    return (kind, str(path.relative_to(structured.RUST.parent)), expected, actual)


def audit():
    paths = sorted(path for folder in rejection.FOLDERS
                   for path in (structured.RUST / folder).glob("*.pr"))
    for case, verdict in (("Unsafe", "match"), ("Escape", "match"), ("Measure", "accepted")):
        actual = compare(structured.ROOT / "fixtures/language" / (case + ".pr"))
        if actual != verdict:
            raise SystemExit(f"{case}: expected {verdict}, got {actual}")
    counts = Counter()
    with ThreadPoolExecutor(rejection.WORKERS) as workers:
        for result in workers.map(compare, paths):
            if isinstance(result, tuple):
                print(*result, sep="\t")
                result = result[0]
            counts[result] += 1
    print(json.dumps(counts, sort_keys=True))
    unexpected = counts.keys() - {"match", "accepted", "code_only", "unhandled"}
    if counts["unhandled"] != len(rejection.UNHANDLED):
        raise SystemExit("incomplete unhandled effect audit")
    if not counts["match"] or counts["code_only"] > 1 or unexpected:
        raise SystemExit(1)


if __name__ == "__main__":
    structured.build_oracle()
    audit()
