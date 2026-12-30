#!/usr/bin/env python3
"""Reject placeholder markers in the self-hosted compiler."""

from __future__ import annotations

import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
MARKER = re.compile(r"\b(?:FIXME|XXX)\b|\b(?:todo|unimplemented)\s*[!(]")


def main() -> int:
    matches = 0
    sources = sorted((ROOT / "compiler/src").rglob("*.pr"))
    if not sources:
        raise RuntimeError("no compiler modules found")
    for path in sources:
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if MARKER.search(line):
                print(f"{path.relative_to(ROOT)}:{number}:{line}")
                matches += 1
    if matches:
        print(f"stub markers found: {matches}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
