#!/usr/bin/env python3
"""Check the install URLs and prismup manifest against the compiler version."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
want = (root / "compiler/compiler-version").read_text().strip()
if not re.fullmatch(r"[0-9]+[.][0-9]+[.][0-9]+", want):
    sys.exit("invalid compiler/compiler-version")

manifest = []
self_hosted = set()
for row in (root / "scripts" / "versions.txt").read_text().splitlines():
    if not re.fullmatch(r"[0-9]+[.][0-9]+[.][0-9]+(?:[ \t]+self-hosted)?", row):
        sys.exit(f"invalid release entry: {row}")
    number, *flags = row.split()
    if flags:
        self_hosted.add(number)
    if any(str(int(part)) != part for part in number.split(".")):
        sys.exit(f"noncanonical release version: {number}")
    manifest.append(number)
if len(set(manifest)) != len(manifest):
    sys.exit("duplicate version in scripts/versions.txt")
if want not in self_hosted:
    sys.exit(f"scripts/versions.txt lacks {want} self-hosted")
if manifest != sorted(manifest, key=lambda v: [int(p) for p in v.split(".")]):
    sys.exit("scripts/versions.txt is not in ascending version order")

readme = (root / "README.md").read_text()
refs = re.findall(r"releases/download/v(\d+\.\d+\.\d+)", readme)
refs += re.findall(r"prism[-_](\d+\.\d+\.\d+)", readme)
if not refs:
    # The install path is the unversioned curl|sh installer; nothing to drift.
    print(f"README.md has no versioned install URLs; nothing to check ({want})")
    sys.exit(0)

bad = sorted({v for v in refs if v != want})
if bad:
    sys.exit(f"README.md references {bad} but compiler/compiler-version is {want}; bump the README install commands")
print(f"README.md version references match compiler/compiler-version ({want})")
