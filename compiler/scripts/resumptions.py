"""Closed, deterministic handler laws with independent traces and controls."""
from pathlib import Path

from regression import PRISM


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"review resumption law precondition {before!r}")
    return text.replace(before, after)


def cases():
    root = PRISM / "tests/fixtures/tier_cross"

    def load(kind):
        return (root / f"cleanup_resume_{kind}.pr").read_text()

    bare = load("stored")
    original = b"0\n1\n42\n"

    def store(expr):
        return replace_once(bare, "=> More(k)", "=> " + expr)

    # Each wrapper is pure, invokes k once inside run, and leaves the
    # unrelated finally in scope. The changed answer must remain visible.
    yield "Bare", bare, original
    yield "Eta", store(r"More(\(answer) -> k(answer))"), original
    yield "Identity", store("More(id(k))"), original
    yield "Tuple", load("tuple"), original
    record = store("let h = Hold { call = k } in More(h.call)")
    yield "Record", replace_once(record, "type Step =", "type Hold = Hold { call: (Int) -> Step }\n\ntype Step ="), original
    bridge = replace_once(load("bridge"), "  let n =\n    handle build", "  println(0)\n  let n =\n    handle build")
    yield "Bridge", bridge, original
    yield "Changed", replace_once(bare, "k(42)", "k(43)"), b"0\n1\n43\n"

    # The closure closes over the first bias. Shadowing after capture
    # must never retarget it. Change the captured value as a control.
    capture = store(r"let bias = 2 in let f = \(a) -> k(a + bias - 2) in let bias = 3 in More(f)")
    yield "Shadow", capture, original
    yield "CaptureChanged", replace_once(capture, "bias = 2", "bias = 4"), b"0\n1\n44\n"

    # Change import order without reading a clock or varying the input.
    time = "import Time (nanos_per_sec)\n"
    maybe = "import Data.Maybe (unwrap_or)\n"
    clock = replace_once(bare, "k(42)", "k(unwrap_or(nanos_per_sec(), Some(42)))")
    yield "Imports", time + maybe + clock, original
    yield "ReverseImports", maybe + time + clock, original

    # Only two is forwarded. The non-tail return adjustment must run once.
    fixtures = PRISM / "tests/cases/run"
    partial = (fixtures / "handler_partial_forward.pr").read_text()
    yield "Forward", partial, b"31\n"
    yield "ForwardChanged", replace_once(partial, "x + 18", "x + 19"), b"32\n"

    # Clause and finalizer observe the same mutable cell. The abandoned
    # continuation must clean up after the write and before main returns.
    discard = (fixtures / "cleanup_outer_abort.pr").read_text()
    yield "Discard", discard, b"clause 1\ncleanup 1\n17\n"
    yield "DiscardChanged", replace_once(discard, "counter + 1", "counter + 2"), b"clause 2\ncleanup 2\n17\n"

    # The outer clause sees a request through two delimiters. Both paths
    # owe both finalizers in stack order, but only a resume executes + 1.
    nested = """effect Stop
  stop() : Int

fn protected() =
  handle (handle stop() + 1 with {
      return x => x,
      finally => println("inner")
    }) with
    return y => y
    finally => println("outer")

fn main() =
  let answer =
    handle protected() with
      stop() resume k => 41
      return x => x
  println(answer)
"""
    yield "NestedDiscard", nested, b"inner\nouter\n41\n"
    yield "NestedResume", replace_once(nested, "=> 41", "=> k(41)"), b"inner\nouter\n42\n"

    # Two effects cross the innermost mutable cell handler. Each Tick
    # contributes 100 and the two reads yield 5 each.
    crossing = (fixtures / "var_under_handlers.pr").read_text()
    yield "Crossing", crossing, b"215\n"
    yield "CrossingChanged", replace_once(crossing, "k(5)", "k(6)"), b"218\n"


def programs(directory: Path):
    for name, text, _ in cases():
        file = directory / f"Resume{name}.pr"
        file.write_text(text)
        yield file


def check_controls(rows):
    expected = {"Resume" + name: trace for name, _, trace in cases()}
    if rows.keys() != expected.keys():
        raise ValueError(f"resumption case mismatch: {expected.keys() ^ rows.keys()}")
    for name, row in rows.items():
        if row.get("status") != 0 or row["stdout"] != expected[name].hex():
            raise ValueError(f"{name} violated the cleanup law: {row}")
