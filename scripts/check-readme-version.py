#!/usr/bin/env python3
"""Fail if README.md's prism version references don't match Cargo.toml,
or if scripts/versions.txt (the manifest prismup reads) lacks that version."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
cargo = (root / "Cargo.toml").read_text()
pkg = re.search(r"\[package\](.*?)(\n\[|\Z)", cargo, re.S)
m = re.search(r'(?m)^\s*version\s*=\s*"([^"]+)"', pkg.group(1)) if pkg else None
if not m:
    sys.exit("could not find [package] version in Cargo.toml")
want = m.group(1)

manifest = []
for row in (root / "scripts" / "versions.txt").read_text().splitlines():
    if not re.fullmatch(r"[0-9]+[.][0-9]+[.][0-9]+(?:[ \t]+self-hosted)?", row):
        sys.exit(f"invalid release entry: {row}")
    number = row.split()[0]
    if any(str(int(part)) != part for part in number.split(".")):
        sys.exit(f"noncanonical release version: {number}")
    manifest.append(number)
if len(set(manifest)) != len(manifest):
    sys.exit("duplicate version in scripts/versions.txt")
if want not in manifest:
    sys.exit(f"scripts/versions.txt lacks {want}; append it so prismup can see the release")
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
    sys.exit(f"README.md references {bad} but Cargo.toml is {want}; bump the README install commands")
print(f"README.md version references match Cargo.toml ({want})")
