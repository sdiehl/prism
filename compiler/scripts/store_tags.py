"""Regenerate semantic tags in numeric wire order from the reference tables."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / "prism/crates/prism-core/src/core/builtins.rs"


def tags(table):
    body = SOURCE.read_text().split(f"\n{table}! {{")[1].split("\n}")[0]
    rows = re.findall(r'^    \w+ \S+ "(\w+)" (\d+)', body, re.M)
    entries = {int(n): tag for tag, n in rows}
    if not entries or sorted(entries) != list(range(len(rows))):
        raise ValueError(f"non-contiguous wire ids in {table}")
    # Native extensions are appended after the frozen reference wire ids.
    suffix = ["ForeignCall", "WaitUntil"] if table == "builtins" else []
    return ",".join([entries[i] for i in range(len(entries))] + suffix)


if __name__ == "__main__":
    text = """-- | Wire order from the reference builtin registry. Refresh with scripts/store_tags.py.
import Data.String (split)

let separator = 44
"""
    for var, table in [("float_tags", "float_ops"), ("builtin_tags", "builtins")]:
        text += f'\n-- | Hash tokens indexed by {table} wire id.\npub let {var} =\n  split(\n      separator,\n      "{tags(table)}",\n    )\n'
    target = ROOT / "src/Store/Tags.pr"
    if "--check" in sys.argv:
        if target.read_text() != text:
            sys.exit("Stale store tags. Run python3 scripts/store_tags.py")
    else:
        target.write_text(text)
