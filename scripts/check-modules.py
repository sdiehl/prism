"""Check the module budget before the candidate compiler is available."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 1000
SOURCES = ("compiler/src", "lib/std", "packages/refract/src")
# A change to a ceiling needs review alongside the code or grammar change.
CEILINGS = {
    "compiler/src/Core/Evaluate.pr": 1197,
    # Unboxed layouts and the shared free-meta/rigid-name traversal use
    # the solver's private types and are checked together by Lean extraction.
    "compiler/src/Solve.pr": 1187,
    "packages/refract/src/Refract/Parser.pr": 2279,
    "packages/refract/src/Refract/Prism/Parser.pr": 25173,
}
ALLOW = re.compile(r"^\s*-- lint: allow-file\([^)]*\bL0110\b")


def problems():
    for source in SOURCES:
        for path in sorted((ROOT / source).rglob("*.pr")):
            name = path.relative_to(ROOT).as_posix()
            lines = path.read_text().splitlines()
            pragma = next((i for i, line in enumerate(lines) if ALLOW.match(line)), None)
            if pragma is None:
                if len(lines) > LIMIT:
                    yield f"{name}: L0110 module has {len(lines)} lines (limit {LIMIT})"
                continue
            if name not in CEILINGS:
                yield f"{name}: unreviewed L0110 exemption"
            elif len(lines) > CEILINGS[name]:
                yield f"{name}: grew to {len(lines)} lines (reviewed {CEILINGS[name]})"
            elif len(lines) <= LIMIT:
                yield f"{name}: remove the unused L0110 exemption"
            reason = next((s.strip() for s in reversed(lines[:pragma]) if s.strip()), "")
            if not reason.startswith("-- ") or reason.startswith("-- lint:"):
                yield f"{name}: explain the L0110 exemption above the pragma"


if __name__ == "__main__":
    errors = list(problems())
    if errors:
        sys.exit("\n".join(errors))
