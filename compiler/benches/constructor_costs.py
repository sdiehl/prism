"""Isolate the consumers in ConstructorLoops without changing their definitions."""

from pathlib import Path


def probes(output: Path, fixture: Path):
    definitions, main = fixture.read_text().split("fn main() =\n")
    pure, handler = main.split("  let paths =\n")
    setup, _ = pure.split("  println(show(climb(ys)))")
    effect = "  let paths =\n" + handler
    path_length, end = effect.split("  println(show(paths))")
    if end.strip():
        raise ValueError("review the multishot fixture suffix")
    cases = {
        "Pure": pure,
        "Paths": effect,
        "PathLength": path_length + "  println(show(length(paths)))\n",
        "Render": "  println(show([[11, 12], [11, 22], [21, 12], [21, 22]]))\n",
        "Spine": setup + "  println(show(climb(ys)))\n",
        "Observed": setup + "  println(show(repeated(xs)))\n",
        "Flat": "  println(show([1, 2, 3, 4]))\n",
    }
    yield fixture
    for name, body in cases.items():
        source = output / f"Constructor{name}.pr"
        source.write_text(definitions + "fn main() =\n" + body)
        yield source
