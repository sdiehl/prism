"""Reject custom thread stacks and prevent new stack-growth dependencies."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
HARNESS = "tests/support/stack_gate.rs"
SOURCES = ("*.rs", "*.toml", "*.py", "*.sh", "*.just", "justfile", "*.yml", "*.yaml")
OVERRIDE = re.compile(r"\bstack_size\s*\(|\bRUST_MIN_STACK\b")
GROWTH = re.compile(r"\b(?:stacker|on_core_stack)\b")


def violations(path, source):
    if path != HARNESS and OVERRIDE.search(source):
        yield f"{path}: explicit stack sizes belong in {HARNESS}"
    if GROWTH.search(source):
        yield f"{path}: compiler walks must use bounded stack space"


def main():
    files = subprocess.check_output(
        [
            "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
            "--", "Cargo.lock", *SOURCES,
        ],
        cwd=ROOT,
    )
    errors = []
    for path in files.decode().split("\0"):
        file = ROOT / path
        if file.is_file() and file != Path(__file__).resolve():
            source = file.read_text(encoding="utf-8")
            errors.extend(violations(path, source))
    for error in errors:
        print(error, file=sys.stderr)
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
