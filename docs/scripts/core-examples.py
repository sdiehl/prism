"""Refresh or verify the file-backed Core tabs in the compiler chapter."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
CHAPTER = ROOT / "docs/src/compiler.md"
# Each tab shows only the definitions discussed in the surrounding text.
SELECTION = {
    "compose_sugar": "main",
    "range_sugar": "main",
    "comp_sugar": "main",
    "record_update_sugar": "main",
    "lens_derive": "x_of with_x y_of with_y",
    "default_sugar": "main",
    "trycatch_sugar": "lookup main",
    "transact_sugar": "attempt",
    "optchain_sugar": "zip_of",
    "with_sugar": "main",
    "pattern_syn_sugar": "view@OnXAxis make@OnXAxis describe",
    "pathupdate_sugar": "main",
    "deriving_sugar": "main",
    "eff_state": "tick counter run_counter",
    "var_fib": "fib_iter",
    "lower_unwrap": "unwrap",
    "lower_sumto": "sumto",
    "lower_adder": "adder",
    "lower_reuse": "bump",
}


def render(frontend, name):
    text = subprocess.check_output(
        [frontend, "readable-core", "--opt", "0", "--lib", "lib", f"docs/examples/{name}.pr"],
        cwd=ROOT, text=True, timeout=120)
    functions = {}
    for block in re.split(r"\n\n(?=fn )", text.rstrip()):
        header = re.match(r"fn ([^(]+)\(", block)
        if not header or header[1] in functions:
            raise ValueError(f"{name}: unexpected Core header {block[:80]!r}")
        functions[header[1]] = block
    return "\n\n".join(functions[key] for key in SELECTION[name].split())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontend", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source = CHAPTER.read_text()
    changed = []
    seen = set()

    def refresh(match):
        tabs = match[0]
        path = re.search(r"{{#include ../examples/(\w+)\.pr}}", tabs)
        if not path or '{{#tab name="Core" }}' not in tabs:
            return tabs
        name = path[1]
        if name in seen:
            raise ValueError(f"duplicate example {name}")
        seen.add(name)
        prefix, contents = tabs.split('{{#tab name="Core" }}\n\n```text\n')
        old, suffix = contents.split("\n```", 1)
        new = render(args.frontend.absolute(), name)
        if old != new:
            changed.append(name)
        return prefix + '{{#tab name="Core" }}\n\n```text\n' + new + "\n```" + suffix

    result = re.sub(r"{{#tabs }}.*?{{#endtabs }}", refresh, source, flags=re.S)
    if missing := SELECTION.keys() - seen:
        raise ValueError(f"missing Core tabs: {sorted(missing)}")
    if changed and not args.write:
        raise SystemExit(f"stale Core tabs: {', '.join(changed)}; rerun {__file__} {args.frontend} --write")
    if changed:
        CHAPTER.write_text(result)
    print(f"Checked {len(seen)} Core examples, updated {len(changed)}")


if __name__ == "__main__":
    main()
