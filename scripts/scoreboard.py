#!/usr/bin/env python3
"""The compaction scoreboard: what each component costs on each side.

Regenerates `docs/internal/SCOREBOARD.md` from the sources themselves, so the
size half of the ledger cannot drift from the tree. `--check` reproduces the
file and fails if the committed copy differs, the way the Standard Library
Reference is checked.

Two halves, with different standing:

- Size is computed here, from the files named below, under one counting rule.
  It is deterministic, so CI checks it.
- Cost is measured with `just lexperf` on a developer machine and recorded here
  by hand, carrying the date and the machine. It is not reproducible on another
  host, so CI does not check it.

A pair is listed whether or not it flattered the claim. A threshold that failed
stays on the board as failed, and a threshold that stopped describing its module
is retired in writing, because a threshold quietly dropped is a threshold gamed.
"""

import argparse
import re
import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPORT = ROOT / "docs" / "internal" / "SCOREBOARD.md"

# The line-comment marker per language. One rule, three suffixes; see `count`.
MARKERS = {".rs": "//", ".lalrpop": "//", ".pr": "--"}


def count(patterns):
    """`(raw, code, [paths])` over every file matching `patterns`.

    The counting rule, defined once and applied to both sides: a line is code
    when its stripped form is non-empty and does not begin with its language's
    line-comment marker. Raw is every line.
    """
    raw = code = 0
    paths = []
    for pattern in patterns:
        matches = sorted(ROOT.glob(pattern))
        if not matches:
            sys.exit(f"scoreboard: no file matches {pattern}")
        for path in matches:
            paths.append(path.relative_to(ROOT).as_posix())
            marker = MARKERS[path.suffix]
            for line in path.read_text().splitlines():
                raw += 1
                bare = line.strip()
                if bare and not bare.startswith(marker):
                    code += 1
    return raw, code, paths


def checker_verdict(ratio):
    coverage = ROOT / "tests/fixtures/bootstrap/coverage.tsv"
    rows = [
        line.split("\t")
        for line in coverage.read_text().splitlines()
        if line.startswith("lib/std/")
    ]
    declarations = sum(int(row[1]) for row in rows)
    dictionaries = sum(int(row[4]) for row in rows)
    return (
        f"recorded at {ratio:.2f} across {declarations} functions and constants in"
        f" {len(rows)} standard library modules. The parity tests compare bindings,"
        f" schemes, constraints and {dictionaries} dictionary arguments. The Prism"
        " count includes types and artifact decoding. The Rust count covers inference"
    )


# The lint package's rule codes, one `pub let fd_lNNNN` constant per rule in its
# findings module, so the count is read from the rules rather than typed here.
LINT_FINDINGS = ROOT / "packages" / "lint" / "src" / "Findings.pr"
LINT_RULE = re.compile(r"^pub let fd_l\d{4} ", re.MULTILINE)


def lint_rule_count():
    return len(LINT_RULE.findall(LINT_FINDINGS.read_text()))


class Row:
    """One pre-registered component pair.

    `verdict` receives the code-line ratio, or `None` when a side is missing and
    there is nothing to divide. `cost` says where that pair stands on the cost
    half, since a pair nobody has timed and a pair that is free are different
    claims and must not render the same.
    """

    def __init__(self, name, rust, prism, threshold, verdict, cost):
        self.name = name
        self.rust = rust
        self.prism = prism
        self.threshold = threshold
        self.verdict = verdict
        self.cost = cost


# The ratio the Prism parser has to beat to count as evidence. Registered before
# that parser exists, which is the only thing separating a threshold from a
# description of whatever ends up getting built.
PARSER_RATIO = 0.5

# The ratio the Prism checker has to beat once its coverage reaches the whole
# language. Registered while it checks a first-order subset, for the same
# reason the parser's number was registered before that parser existed.
CHECKER_RATIO = 0.5

ROWS = [
    Row(
        name="lexer and layout",
        rust=["crates/prism-syntax/src/lex/*.rs"],
        prism=["lib/std/Syntax/Lex.pr", "lib/std/Syntax/Lex/*.pr", "lib/std/Syntax/Layout.pr"],
        threshold="control, recorded rather than judged",
        verdict=lambda ratio: (
            f"recorded at {ratio:.2f}. The Prism side was deliberately written to"
            " track the Rust side token for token so the two can be diffed, so"
            " what this row measures is that decision and not the language"
        ),
        cost="measured, in the table above",
    ),
    Row(
        name="parser",
        rust=[
            "crates/prism-syntax/src/grammar.lalrpop",
            "crates/prism-syntax/src/sugar.rs",
        ],
        prism=[
            "lib/std/Syntax/Parse.pr",
            "lib/std/Syntax/Parse/*.pr",
            "lib/std/Syntax/Parse/Expr/*.pr",
        ],
        threshold=f"ratio {PARSER_RATIO:.2f} or lower",
        verdict=lambda ratio: (
            "registered and unmet. The Prism parser is not written, so this is"
            " neither passed nor failed; the number it has to beat is on the"
            " board first so it cannot be set afterwards"
            if ratio is None
            else f"{'met' if ratio <= PARSER_RATIO else 'FAILED'} at {ratio:.2f}."
            " The pre-registered bet was that the library floor had absorbed the"
            " plumbing. The first judgment decomposed the gap into three named"
            " causes, and the two that were compiler work have landed: the"
            " sequencing rewrite and the `let ... else` early-return binding"
            " form, which the parser now uses throughout. Rewriting the parser"
            " onto them removed 1,002 code lines, fourteen percent, while the"
            " same release grew the Rust side by 279 lines of new surface"
            " syntax, so the ratio fell from 4.31 at v0.17.0. It has since risen"
            " from 3.21, and the cause is worth naming because it is not a"
            " regression in the language: closing the last four gaps between the"
            " two parsers put 288 code lines onto the shadow and none onto the"
            " oracle, which already derived those productions. Coverage catching"
            " up moves this row the unfavorable way by construction, which is"
            " what a board measuring lines rather than capability will do. The"
            " residual gap stands on the remaining cause, that the generated"
            " side never pays line by line for the productions its tables"
            " derive. No further compiler work is pre-registered against this"
            " row; it stays failed rather than re-excused, and the rise is"
            " recorded rather than netted against the earlier fall"
        ),
        cost="measured, in the table above, from the one run that table"
        " transcribes; the duplicate receipt that backed the earlier reading of"
        " this layer was not repeated, so these rates carry a single receipt",
    ),
    Row(
        name="surface AST",
        rust=["crates/prism-syntax/src/ast.rs"],
        prism=["lib/std/Syntax/Ast.pr"],
        threshold="not evidence for the claim",
        verdict=lambda ratio: (
            f"not evidence at {ratio:.2f}. The Rust file carries derives and"
            " hand-written trait impls alongside the declarations and the Prism"
            " file carries declarations only, so most of the gap is a difference"
            " in what the two files hold. It becomes a comparison when the impls"
            " are separated out, and it stays on the board unseparated so that"
            " the favorable number is not quotable on its own"
        ),
        cost="declarations, so nothing executes and there is no cost to report",
    ),
    Row(
        name="syntax codecs",
        rust=[],
        prism=["lib/std/Syntax/Codec.pr", "lib/std/Syntax/Codec/*.pr"],
        threshold="derivable from the schema rather than written",
        verdict=lambda _ratio: (
            "FALSIFIED. Under the pinned wire schema the encoders and decoders"
            " were written out by hand, one arm per constructor, which is the"
            " finding this row exists to record. There is no Rust counterpart to"
            " divide by because that side is derived and occupies no lines, and"
            " that asymmetry is exactly the gap"
        ),
        cost="executes, but no paired driver runs the same bytes through both"
        " sides, so the ratio is unmeasured rather than favorable",
    ),
    Row(
        name="lint",
        rust=[],
        prism=[
            "packages/lint/src/Findings.pr",
            "packages/lint/src/Limits.pr",
            "packages/lint/src/Lint.pr",
            "packages/lint/src/Pragma.pr",
            "packages/lint/src/Rules.pr",
        ],
        threshold="size published, not judged",
        verdict=lambda _ratio: (
            f"recorded with {lint_rule_count()} rules. The house-style linter"
            " exists only in Prism, so there is no Rust side to divide by; the row"
            " is here so the package's growth per rule stays public. Its own"
            " tests are left out of the count"
        ),
        cost="runs in the interpreter on every `prism lint`; no native build of"
        " the package has been timed against it, so the cost is unmeasured",
    ),
    Row(
        name="checker",
        rust=["src/tc/*.rs", "src/tc/infer/*.rs"],
        prism=["packages/tc/src/Tc.pr", "packages/tc/src/Bootstrap.pr"],
        threshold=f"ratio {CHECKER_RATIO:.2f} or lower at full coverage",
        verdict=checker_verdict,
        cost="on 2026-12-20 the 31 modules took 6.686 billion retired"
        " instructions in the native worker and 9.184 billion in Rust"
        " (0.73×, ratio of totals). Each module starts a fresh process."
        " Rust reads source, loads the full prelude and calls `check_on_in`."
        " Prism reads prepared packets and emits facts. Packet generation,"
        " compilation and report comparison are excluded. This measures"
        " different entry points. An empty Rust input alone costs 276.3 million"
        " instructions. Reading and decoding the same packets separately"
        " costs 5.402 billion (81% of worker cost). Subtracting these controls"
        " gives roughly 2.1×. This estimate includes work outside inference."
        " Native checks of left-associated sums passed at depths"
        " 8, 32, 64 and 128. The resolved syntax decoder rejected 256 and"
        " 512 at its JSON nesting limit before inference",
    ),
]

# Cost readings, transcribed by hand from one `just lexperf` run. Machine
# dependent, hence the provenance line and hence CI leaving this half alone.
COST_PROVENANCE = (
    "Measured 2026-12-18, all three layers in one `just lexperf` run, on an Apple"
    " M5 running macOS 26.3.1, release profile, the Prism side compiled to a native"
    " binary. The absolute rates belong to that machine and to whatever else it"
    " was doing; the wall-clock ratio carries across hosts only roughly. The two"
    " instruction columns are billions of instructions retired by one whole run"
    " at the row's size, launch included, and `insn` is their ratio: that count"
    " barely moves between runs, so it is the figure to compare one reading with"
    " the next. `just lexperf` reprints all of it. Each class climbs a doubling"
    " ladder until the Prism side crosses two seconds, so a row is measured at"
    " whatever size that ladder reached and the `at KiB` column carries it: the"
    " peak and instruction columns compare to each other within a row and to"
    " nothing across rows."
)

# Transcribed verbatim from the harness, ratios included rather than recomputed:
# the rates here are already rounded for printing, so dividing them back out
# would quietly disagree with the tool this table claims to be a copy of.
# workload, layer, size reached, Rust MB/s, Prism MB/s, ratio, the two peaks,
# the two instruction counts in billions, and their ratio.
COST_ROWS = [
    ("stdlib", "raw", "4096", "164.0", "14.937", "11x", "132.8M", "164.3M", "0.438", "4.101", "9.4x"),
    ("example", "raw", "4095", "122.5", "11.399", "11x", "135.6M", "233.2M", "0.578", "6.552", "11.3x"),
    ("flat", "raw", "4096", "61.4", "7.209", "9x", "186.6M", "328.1M", "0.810", "8.049", "9.9x"),
    ("comments", "raw", "4096", "400.2", "102.514", "4x", "30.0M", "15.5M", "0.145", "0.510", "3.5x"),
    ("nesting", "raw", "4096", "48.0", "5.491", "9x", "476.8M", "871.8M", "1.117", "16.239", "14.5x"),
    ("interp", "raw", "4096", "39.7", "1.969", "20x", "173.3M", "307.9M", "2.067", "34.047", "16.5x"),
    ("corpus", "raw", "1419", "85.5", "11.533", "7x", "39.5M", "56.9M", "0.162", "1.439", "8.9x"),
    ("stdlib", "layout", "4096", "30.5", "9.041", "3x", "214.5M", "254.7M", "1.096", "7.851", "7.2x"),
    ("example", "layout", "4095", "34.9", "5.976", "6x", "201.5M", "373.6M", "1.528", "12.004", "7.9x"),
    ("flat", "layout", "4096", "29.1", "4.690", "6x", "276.5M", "519.2M", "2.146", "16.217", "7.6x"),
    ("comments", "layout", "4096", "348.9", "95.640", "4x", "30.2M", "15.6M", "0.170", "0.508", "3.0x"),
    ("nesting", "layout", "4096", "12.7", "2.090", "6x", "711.0M", "1338.9M", "4.272", "35.841", "8.4x"),
    ("interp", "layout", "2048", "18.6", "0.629", "30x", "131.4M", "241.1M", "1.678", "20.805", "12.4x"),
    ("corpus", "layout", "1419", "28.6", "4.474", "6x", "67.3M", "87.3M", "0.383", "2.716", "7.1x"),
    ("stdlib", "parse", "4109", "6.7", "1.612", "4x", "298.9M", "283.2M", "2.809", "14.484", "5.2x"),
    ("example", "parse", "2056", "6.6", "1.023", "6x", "167.6M", "213.3M", "2.081", "11.045", "5.3x"),
    ("flat", "parse", "2048", "4.3", "0.813", "5x", "297.6M", "308.4M", "2.742", "15.011", "5.5x"),
    ("comments", "parse", "4096", "299.3", "71.978", "4x", "32.4M", "16.0M", "0.182", "0.729", "4.0x"),
    ("nesting", "parse", "512", "1.0", "0.250", "4x", "95.7M", "178.8M", "2.050", "11.055", "5.4x"),
    ("interp", "parse", "1024", "4.0", "0.323", "12x", "134.6M", "158.7M", "1.818", "14.197", "7.8x"),
    ("corpus", "parse", "1419", "8.2", "1.071", "8x", "96.1M", "96.7M", "0.958", "4.886", "5.1x"),
]

QUALIFICATION_ROWS = [
    ("stdlib", "raw", "4,194,486", "684,176", "435,428,122", "4,056,926,191", "9.317x", "fail"),
    ("example", "raw", "4,194,299", "1,004,372", "564,287,432", "5,642,741,042", "10.000x", "fail"),
    ("flat", "raw", "4,194,335", "1,472,185", "769,714,410", "8,107,622,785", "10.533x", "fail"),
    ("comments", "raw", "4,194,322", "0", "144,289,047", "511,474,615", "3.545x", "fail"),
    ("nesting", "raw", "4,195,200", "4,142,880", "976,846,685", "16,356,801,045", "16.744x", "fail"),
    ("interp", "raw", "4,194,309", "1,342,155", "2,157,803,274", "8,696,695,916", "4.030x", "fail"),
    ("stdlib", "layout", "4,194,486", "772,283", "1,074,461,441", "7,183,387,952", "6.686x", "fail"),
    ("example", "layout", "4,194,299", "1,142,929", "1,547,664,185", "10,286,798,727", "6.647x", "fail"),
    ("flat", "layout", "4,194,335", "1,585,431", "2,125,817,308", "14,939,278,427", "7.028x", "fail"),
    ("comments", "layout", "4,194,322", "0", "169,174,216", "510,571,984", "3.018x", "fail"),
    ("nesting", "layout", "4,195,200", "4,146,991", "4,027,868,425", "32,470,437,559", "8.061x", "fail"),
    ("interp", "layout", "4,194,309", "1,431,633", "3,376,455,307", "14,756,118,171", "4.370x", "fail"),
]

COST_NOTES = [
    "All twelve token counts agreed on 2026-12-20. 0 of 12 instruction"
    " ratios met the 3× limit. Ratios of totals were 8.59× raw and"
    " 6.50× through layout. The gate uses unrounded ratios.",
    "On 4 MiB of interpolation, sharing the token accumulator and lookup"
    " tables across holes cut raw allocations from 62.7 million cells to"
    " 13.0 million. Applying layout as tokens arrive cut the combined"
    " count from 75.2 million to 22.7 million. Cell decrements fell from"
    " 207.7 million to 43.8 million raw and from 258.0 million to"
    " 81.1 million through layout.",
    "The corpus row concatenates 117 committed modules. These timings"
    " overlapped other test runs. Treat wall time as indicative. The"
    " instruction counts include launch and file I/O. Layout includes"
    " lexing and parsing includes both. On the same standard-library inputs,"
    " runtime changes reduced Prism instructions by 5.4% for raw lexing,"
    " 14.0% through layout and 24.3% through parsing.",
    "The native runtime still owns the largest measured costs. On complete"
    " standard-library units, named heap operations took 32.3% of raw samples"
    " and 27.5% through layout. Reference counting and final release took"
    " 12.1% and 17.3% in that earlier profile.",
    "The native syntax worker matched Rust on 118 files in both orders."
    " Each session returned 75,904,010 bytes of raw tokens, trivia, layout"
    " and canonical syntax. Peak resident sizes were 415 and 424 MiB."
    " Both sessions rejected six invalid frames and recovered. Both entry"
    " points reproduced the five lexical rejection codes. The separate"
    " diagnostic harness matched caret offsets, messages and incompleteness."
    " Rebuilding through the verified token streams reproduced all eight"
    " artifacts for the lexer, layout, parser and worker. Rust still checks"
    " those streams, supplies trivia to the mixed compiler and parses them.",
    "The rebuilt worker took 5.8 ms to start. Exporting tokens for"
    " `Syntax.Lex` took 435 ms on its first request and a median 461 ms"
    " over the next five. Host file writes and reads took a median 0.51 ms"
    " for 41,041 request bytes and 1,353,306 reply bytes. The totals also"
    " include the worker’s JSON codec and file I/O. Peak RSS was 58 MiB.",
    "For the standard library, nested brackets and interpolation, doubling"
    " raw and layout inputs from 2 to 4 MiB changed retired instructions"
    " per byte by at most 1.3%. The input ladder and qualification use"
    " different processes. The general benchmark can stop at a smaller size"
    " when it reaches its two-second budget.",
    "On 2026-12-17, `just coreprobe` captured verified Core entering the"
    " first late simplifier. A native Prism worker used binding tags and"
    " lexically resolved use IDs to select dead lets in one sweep. Rust kept"
    " the typed tree, checked the edits against its free-variable query and"
    " replayed them. The fixture, Data.List, Tc and Bootstrap agreed on 1, 6,"
    " 30 and 39 removals respectively. Verification succeeded and the full"
    " typed trees matched after simplification and inlining.",
    "Before reusing definitions, five release runs gave median capture, rebuild"
    " and verification times of 3.97, 13.13 and 45.54 ms for Bootstrap."
    " Encoding 11,365 bindings and 11,572 use edges took 6.9 µs and produced"
    " 57,661 bytes. Launch and file load took 1.29 ms. The worker allocated"
    " 47 cells (128,664 bytes) with no leaks in a separate one-sweep run."
    " Verification here checks the reconstructed input and is not the cost"
    " of the dead-let rule itself.",
    "For each run, take the median of five 500-sweep batches per mode."
    " Subtract the load-only median and divide by 500. Across runs the"
    " median native Prism sweep took 143 µs on Bootstrap, 34 µs on Data.List"
    " and 15 µs on Tc. Rust processing the same bytes took 12.1, 2.4 and"
    " 1.1 µs respectively. These are projected workloads, not full-pass"
    " speed ratios. The small fixture is dominated by launch noise.",
    "With four byte reads per word, decoding and marking uses took 88% of worker"
    " instructions after subtracting launch and file load. A four-second"
    " sample of `target/coreprobe target/coreprobe-bootstrap.bin rewrite 30000`"
    " put 804 of 3,423 worker samples in word decoding, 655 in buffer reads"
    " and 482 in integer multiplication. LLVM and MLIR returned identical"
    " edit lists.",
    "For production timings, temporarily time each typed pass and its"
    " independent verification separately in the release compiler. Take"
    " medians of three runs of `PRISM_COMPILER_CACHE=0 prism dump lowered"
    " --opt-stats -O2` per input, summing all invocations within each run."
    " Against `2ae9c6fc`, Bootstrap simplification fell from 285 to 175 ms,"
    " inlining from 98 to 72 ms, and all pass bodies from 750 to 619 ms."
    " Verification across those boundaries remained expensive at 733 and"
    " 723 ms. The corresponding pass body totals fell from 579 to 522 ms"
    " on lexbench and 78 to 67 ms on Data.List. All three lowered dumps"
    " matched byte for byte.",
    "The packed little-endian load replaced four byte reads and three"
    " arbitrary-precision multiplications per use ID. On the same Bootstrap"
    " frame, subtracting load-only instructions from a 500-sweep rewrite"
    " batch measured with `/usr/bin/time -l` gave 1.886 billion instructions"
    " before and 926 million after, a 51% reduction. LLVM and MLIR emitted"
    " the same 39 edits with zero leaks.",
    "Repeating the five-run protocol with the packed worker and replay"
    " restricted to edited definitions gave Bootstrap medians of 3.49 ms"
    " for capture, 0.60 ms for replay and 43.70 ms for verification."
    " The harness clones a reference tree outside the timed sections."
    " The median Prism sweep took 72.5 µs on Bootstrap, 17.3 µs on Data.List"
    " and 8.2 µs on Tc. Rust took 12.1, 2.2 and 1.0 µs respectively.",
    "A follow-up release profile showed repeated type cloning in substitution"
    " and local variable verification. Consuming substituted types and borrowing"
    " unchanged local witnesses reduced aggregate verification from 723 to"
    " 555 ms on Bootstrap, 455 to 361 ms on lexbench and 172 to 161 ms on"
    " Data.List. The three lowered dumps stayed byte-identical.",
]

# Thresholds that stopped describing their module. Retired in writing, never
# deleted, since a board only means something if leaving it requires a sentence.
# Public items each crate leaves undocumented, transcribed from one
# `just docs-debt` run. Hand-recorded like the cost half: the count is
# deterministic but a full check, too slow for the pre-commit hook.
DOCS_DEBT_PROVENANCE = (
    "Measured 2026-10-05 with `just docs-debt` (rustc 1.96.0): every library"
    " checked with `-W missing_docs`, one count per warning. The lint is not in"
    " the workspace table, because the pre-commit clippy run denies every"
    " warning and a warn-level `missing_docs` would block each commit until the"
    " debt reached zero. This is the baseline the next release ratchets: a count"
    " may fall, and a rise is a regression to explain."
)

DOCS_DEBT_ROWS = [
    ("prism", 746),
    ("prism-common", 16),
    ("prism-core", 556),
    ("prism-lineage", 268),
    ("prism-native", 112),
    ("prism-store", 6),
    ("prism-syntax", 1584),
]

RETIREMENTS = [
    (
        "`Syntax.Walk` under 60 lines once the arm table is derived",
        "Moot rather than failed. The module grew to cover more sorts, and it"
        " keeps one hand-written layer for a reason that is documented at the"
        " definition: a derived instance on the spanned wrapper yields no"
        " children, one at the unwrapped sort loses the spans, and the instance"
        " that would be correct sits at an instantiation `deriving` cannot"
        " currently name. The premise of the threshold no longer describes the"
        " module, so the number is withdrawn rather than quietly missed.",
    ),
]

BANNER = "<!-- Generated by scripts/scoreboard.py. Run `just scoreboard` to regenerate. -->"

# Matches the markdown width in dprint.json, so the committed file reads the way
# the hand-written docs beside it do.
WIDTH = 80


def wrap(text, **kwargs):
    """Wrap to `WIDTH`, never inside a word.

    Hyphens and long words are kept whole because the text is full of paths in
    backticks, and a code span split across two lines is no longer a code span.
    """
    return textwrap.wrap(
        text, WIDTH, break_long_words=False, break_on_hyphens=False, **kwargs
    )


def para(text):
    """One prose paragraph, wrapped."""
    return wrap(text)


def bullet(text):
    """One list item, wrapped and hung under its marker."""
    return wrap(text, initial_indent="- ", subsequent_indent="  ")


def table(header, aligns, rows):
    """A markdown table with padded cells, so the committed file reads as text.

    `aligns` is one character per column, `r` for right and anything else left.
    """
    widths = [max(len(cell) for cell in col) for col in zip(header, *rows)]

    def line(cells):
        padded = [
            cell.rjust(width) if align == "r" else cell.ljust(width)
            for cell, width, align in zip(cells, widths, aligns)
        ]
        return "| " + " | ".join(padded) + " |"

    rule = [
        "-" * (width - 1) + ":" if align == "r" else "-" * width
        for width, align in zip(widths, aligns)
    ]
    return [line(header), line(rule), *(line(row) for row in rows)]


def cell(side, index):
    """One count, or `none` where a pair has no file on that side at all."""
    return f"{side[index]:,}" if side else "none"


def size_section():
    rows = []
    ratios = {}
    for row in ROWS:
        rust = count(row.rust) if row.rust else None
        prism = count(row.prism) if row.prism else None
        ratio = prism[1] / rust[1] if rust and prism and rust[1] else None
        ratios[row.name] = ratio
        rows.append(
            [
                row.name,
                cell(rust, 0),
                cell(rust, 1),
                cell(prism, 0),
                cell(prism, 1),
                "n/a" if ratio is None else f"{ratio:.2f}",
            ]
        )
    header = ["component", "Rust raw", "Rust code", "Prism raw", "Prism code", "ratio"]
    return table(header, "lrrrrr", rows), ratios


def sources_section():
    out = []
    for row in ROWS:
        sides = []
        for label, patterns in (("Rust", row.rust), ("Prism", row.prism)):
            if patterns:
                sides.append(f"{label} `{'`, `'.join(count(patterns)[2])}`")
            else:
                sides.append(f"{label} none")
        out += bullet(f"**{row.name}**: {'; '.join(sides)}.")
    return out


def cost_table():
    header = [
        "workload",
        "layer",
        "at KiB",
        "Rust MB/s",
        "Prism MB/s",
        "ratio",
        "Rust peak",
        "Prism peak",
        "Rust Ginsn",
        "Prism Ginsn",
        "insn",
    ]
    return table(header, "llrrrrrrrrr", [list(row) for row in COST_ROWS])


def docs_debt_table():
    rows = [[name, f"{n:,}"] for name, n in DOCS_DEBT_ROWS]
    rows.append(["total", f"{sum(n for _, n in DOCS_DEBT_ROWS):,}"])
    return table(["crate", "undocumented"], "lr", rows)


def render():
    size, ratios = size_section()
    lines = [
        "# Compaction scoreboard",
        "",
        BANNER,
        "",
        *para(
            "The claim on trial is that a compiler component written in Prism is"
            " smaller than the same component written in Rust. This file is the"
            " ledger. Every pair that was registered appears here, including the"
            " ones that went the wrong way, because a board you are free to leave"
            " selectively measures nothing."
        ),
        "",
        "## Counting rule",
        "",
        *para(
            "One rule, applied to both sides. A line is **code** when, after"
            " stripping the surrounding whitespace, it is non-empty and does not"
            " begin with its language's line-comment marker: `//` for Rust and for"
            " the grammar, `--` for Prism. **Raw** is every line. The rule keeps a"
            " comment trailing a code line and does not understand Rust block"
            " comments. It is crude deliberately. What matters is that it is the"
            " same rule on both sides, not that it is the fairest available rule"
            " for either one."
        ),
        "",
        *para(
            "The `ratio` column is Prism code lines over Rust code lines. Below"
            " 1.00 is compaction, above it is not."
        ),
        "",
        "## Size",
        "",
        *size,
        "",
        "What each row counts:",
        "",
        *sources_section(),
        "",
        "## Verdicts",
        "",
    ]
    for row in ROWS:
        lines += bullet(
            f"**{row.name}**, threshold {row.threshold}:"
            f" {row.verdict(ratios[row.name])}."
        )
    lines += [
        "",
        "## Cost",
        "",
        *para(
            "Agreement is never reported without cost. A component that matches"
            " its Rust counterpart line for line and runs orders of magnitude"
            " slower has not replaced it, and a scoreboard printing only the"
            " flattering half of that pair is advertising. The size half above is"
            " computed from the tree and checked by CI. This half is not: it is"
            " measured by hand and carries its provenance instead."
        ),
        "",
        *para(COST_PROVENANCE),
        "",
        *cost_table(),
        "",
        "### Lexer and layout qualification",
        "",
        *para(
            "The independent `just bootstrap-perf --qualify` run uses every class at"
            " the largest input size from the frozen corpus at `cd110efef00d`."
            " Each row must match Rust's count and use at most three times its"
            " retired instructions. Both single-shot binaries read the file and"
            " print the count. The host uses rustc 1.100.0 and clang 22.1.8"
            " on arm64, with release binaries, the default Core optimization"
            " level and LLVM at `-O2`. Rust remains authoritative."
        ),
        "",
        *table(
            ["workload", "layer", "bytes", "tokens", "Rust insn", "Prism insn", "ratio", "gate"],
            "llrrrrrl",
            QUALIFICATION_ROWS,
        ),
        "",
    ]
    for note in COST_NOTES:
        lines += [*para(note), ""]
    lines += ["Where the other pairs stand on cost:", ""]
    for row in ROWS:
        lines += bullet(f"**{row.name}**: {row.cost}.")
    lines += [
        "",
        "## Documentation debt",
        "",
        *para(DOCS_DEBT_PROVENANCE),
        "",
        *docs_debt_table(),
    ]
    lines += ["", "## Retirements", ""]
    for name, why in RETIREMENTS:
        lines += bullet(f"{name}. {why}")
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Regenerate the compaction scoreboard.")
    ap.add_argument(
        "--check",
        action="store_true",
        help="fail if the committed report differs from a freshly generated one",
    )
    args = ap.parse_args()
    fresh = render()
    rel = REPORT.relative_to(ROOT)
    if not args.check:
        REPORT.write_text(fresh)
        print(f"wrote {rel}")
        return
    if not REPORT.exists():
        sys.exit(f"{rel} is missing; run `just scoreboard`")
    if REPORT.read_text() == fresh:
        print(f"{rel} is current")
        return
    subprocess.run(
        ["git", "--no-pager", "diff", "--no-index", "--", str(rel), "-"],
        cwd=ROOT,
        input=fresh,
        text=True,
        check=False,
    )
    sys.exit(f"{rel} is stale; run `just scoreboard`")


if __name__ == "__main__":
    main()
