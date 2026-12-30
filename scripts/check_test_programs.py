#!/usr/bin/env python3
"""Check the Prism fixture inventory or legacy Rust inline test programs."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Product examples are displayed by the CLI. The other production templates
# assemble a driver around user code. Match literals so new tests in the same
# module are still checked.
PRODUCT_EXAMPLES = Path("crates/prism-cli/src/cli/explain")
ALLOWLIST = {
    "src/docs/doctest.rs": r"import {module} (..)\n\n{code}",
    "src/wasm/mod.rs": r"{kernel}\nfn main() = print({expr})\n",
    # Expected CLI diff, including the +/- markers.
    "tests/cli_docs/project.rs": (
        r"  Logic.answer\n    - fn answer() : Int = 1\n    + fn answer() : Int = 2"
    ),
    # Raw Rust literals normalize CRLF. The lexer needs both bytes and tabs.
    "crates/prism-syntax/src/lex/mod.rs": r"  fn main() =\r\n\t\tlet x = 1 in x\r\n",
}

# Consume whole tokens so quotes in comments, character literals and raw
# strings (including formatter expectations) cannot start a cooked string.
TOKEN = re.compile(
    r'//[^\n]*|/\*|(?:b|c)?r(?P<hashes>#*)".*?"(?P=hashes)'
    r"""|'(?:\\.|[^'\\])'|(?P<string>"(?:\\.|[^"\\])*")""",
    re.DOTALL,
)
BLOCK = re.compile(r"/\*|\*/")
# Look for source syntax, not arbitrary multi-line output or diagnostics.
PRISM = re.compile(
    r"\bfn\s+\w+\s*[(<]|\b(?:effect|class|type|newtype|alias|stable|error|import)\s+[A-Z]"
    r"|^\s*(?:instance|match|handle|let|var|test|module|import)\s+\w"
    r"|^\s*(?:if .+ then|(?:print|println)\()"
    r"|^\s*--(?:\s|\|)|^\s*(?:return\s+\w+|.+\bresume\s+\w+)\s*=>",
    re.MULTILINE,
)


def violations(path, text):
    if PRODUCT_EXAMPLES in path.parents:
        return
    pos = 0
    while token := TOKEN.search(text, pos):
        pos = token.end()
        if token[0] == "/*":
            depth = 1
            for delimiter in BLOCK.finditer(text, pos):
                depth += 1 if delimiter[0] == "/*" else -1
                if not depth:
                    pos = delimiter.end()
                    break
        elif token["string"]:
            value = token[0][1:-1]
            if value == ALLOWLIST.get(path.as_posix()):
                continue
            # An escaped backslash followed by n is literal text.
            escaped = value.replace(r"\\", "")
            if escaped.count(r"\n") >= 2 and PRISM.search(escaped.replace(r"\n", "\n")):
                yield text.count("\n", 0, token.start()) + 1


def main():
    failed = False
    seen = False
    for directory in ("tests", "src", "crates"):
        for source in sorted((ROOT / directory).rglob("*.rs")):
            seen = True
            path = source.relative_to(ROOT)
            for line in violations(path, source.read_text()):
                print(f"{path}:{line}: escaped multiline Prism input. "
                      "Use a raw multiline string for short or formatter cases, "
                      "or include_str! from tests/fixtures/ for long or shared programs.",
                      file=sys.stderr)
                failed = True
    if not seen:
        from behavior import inventory
        cases = inventory()
        print(f"Checked {len(cases)} behavior entries and template coverage")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
