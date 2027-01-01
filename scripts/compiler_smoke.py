"""Run the release-sensitive checks with the candidate compiler alone."""
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

import behavior
import fixture_contracts

ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT / "compiler"
sys.path.insert(0, str(COMPILER / "tests/differential"))
import store_pins


def effects(driver):
    # Keep acceptance independent of the diagnostic inventory. A changed
    # expectation there must not silently turn a positive into a refusal.
    for name in ("masked_ask", "foreign_pair", "reified_separate_handlers",
                 "reified_stream_consumer", "stored_resume_consumer"):
        path = ROOT / "tests/fixtures/tier_cross" / (name + ".pr")
        result = behavior.check(driver, path, {})
        if result != "pass":
            raise ValueError(f"{name}: {result}")
    negatives = {row["file"]: row for row in behavior.records("negative/cases")}
    for name in ("tests/cases/errors_unhandled.pr", "tests/fixtures/language/finally/unhandled.pr",
                 "tests/cases/mask_doubled_underflow.pr", "tests/cases/mask_in_lambda.pr"):
        case = negatives[name]
        if case["code"] != "E5004":
            raise ValueError(f"{name}: expected an unhandled effect contract")
        result = behavior.check(driver, ROOT / name, case)
        if result != "pass":
            raise ValueError(f"{name}: {result}")
    fixtures = fixture_contracts.inventory(behavior.records("toolchain/templates"))
    for name in ("flat_lu", "nested_lu"):
        path = ROOT / "tests/cases/perf" / (name + ".pr")
        result = fixture_contracts.exercise(driver, path, fixtures[path])
        if result != "pass":
            raise ValueError(f"{name}: {result}")


def self_check(driver):
    for entry in ("src/Main.pr", "src/Compiler.pr"):
        result = subprocess.run([driver, "check", "--no-cache", entry], cwd=COMPILER,
                                capture_output=True, timeout=300)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout + result.stderr)
            result.check_returncode()


def report(message):
    print(message, flush=True)
    if path := os.getenv("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as out:
            print(f"- {message}", file=out)


def main(driver):
    start = monotonic()
    try:
        for name, check in (("Pinned store identities", store_pins.check),
                            ("Effect contracts", effects), ("Compiler self-check", self_check)):
            then = monotonic()
            try:
                check(driver)
            except Exception:
                report(f"{name} failed in {monotonic() - then:.1f}s")
                raise
            report(f"{name} passed in {monotonic() - then:.1f}s")
    finally:
        report(f"Total compiler smoke time {monotonic() - start:.1f}s")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
