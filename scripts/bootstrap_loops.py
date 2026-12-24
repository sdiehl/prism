"""Generate matching numeric workloads from the native allocation fixtures."""

import re
from pathlib import Path

FIXTURES = Path("tests/cases/perf")
WRITES = 300_000
SIZES = (100, 10_000)
ORDER = 100
NESTED_ORDER = 40
INNER = 1_000_000


def replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"benchmark fixture changed at {old!r}")
    return source.replace(old, new)


def buffers():
    template = (FIXTURES / "buffer_write.pr").read_text()
    for size in SIZES:
        yield f"buffer-{size}", replace(
            template, "__N__, 300", f"{size}, {WRITES}"
        ), size


def counted(source):
    """Convert only the decomposition loops, keeping input preparation fixed."""
    setup, body = source.split("fn lu(")
    loop = r"^( *)(?:var )?([ijk]) := (.+)\n\1while \2 < (.+) do$"
    body, headers = re.subn(loop, r"\1for \2 in srange(\3, \4) do", body, flags=re.M)
    body, steps = re.subn(r"^ +[ijk] \+= 1\n", "", body, flags=re.M)
    if headers != 6 or steps != headers or "while " in body:
        raise ValueError("flat LU loop structure changed")
    return setup + "fn lu(" + body


def gallery_lu(template):
    """Exercise the playground algorithm with exactly the flat fixture's input."""
    example = Path("examples/lu.pr").read_text().split("fn row(")[0]
    setup = template[template.index("fn matrix("):template.index("fn identity_perm(")]
    main = template[template.index("fn main()"):]
    setup = replace(setup, f"grid({ORDER}, {ORDER}, 0.0)", "zeros(n, n)")
    main = replace(main, "lu(a, n)", "lu(a)")
    return example + setup + main


def lu():
    template = (FIXTURES / "flat_lu.pr").read_text()
    plain = replace(template, "throw Singular(j)", "()")
    start = template.index("      k := j")
    end = template.index("      i += 1", start)
    loop = template[start:end]
    helper = "fn update(a : Square, i, j, n, f) =\n  var u := a\n"
    helper += "\n".join(line[4:] for line in loop.splitlines()).replace(
        "k :=", "var k :="
    )
    helper += "\n  u\n\n"
    hoisted = replace(template, loop, "      u := update(u, i, j, n, f)\n")
    yield "lu-helper", replace(hoisted, "fn lu(", helper + "fn lu("), ORDER
    yield "lu-throw", template, ORDER
    yield "lu-direct", plain, ORDER
    yield "lu-for", counted(template), ORDER
    yield "lu-matrix", gallery_lu(template), ORDER
    small = replace(plain, f"let n = {ORDER}", f"let n = {NESTED_ORDER}")
    small = replace(small, f"y: {ORDER}, x: {ORDER}", f"y: {NESTED_ORDER}, x: {NESTED_ORDER}")
    small = small.replace(f"grid({ORDER}, {ORDER},", f"grid({NESTED_ORDER}, {NESTED_ORDER},")
    yield "lu-small", small, NESTED_ORDER
    yield "lu-nested", (FIXTURES / "nested_lu.pr").read_text(), NESTED_ORDER


def kernels():
    # One pivot row and one target row. The input is constant, so replacing
    # reads with their known value preserves the printed check element.
    source = (FIXTURES / "lu_update.pr").read_text()
    source = replace(source, "__N__", str(INNER))
    yield "indexed", source
    offsets = replace(source, "i * n + k", "base + k")
    offsets = replace(offsets, "j * n + k", "pivot + k")
    offsets = replace(
        offsets, "  var k", "  let base = i * n\n  let pivot = j * n\n  var k"
    )
    yield "offsets", offsets
    yield "constant-reads", replace(
        replace(source, "tbuf_get(u, pos)", "init"), "tbuf_get(u, j * n + k)", "init"
    )
