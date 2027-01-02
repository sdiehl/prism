"""Exercise the profile package and compare the loop with explicit state passing."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from rebuild import counters, digest

ROOT = HERE.parents[1]
PACKAGE = ROOT / "packages/compiler-profile"
SOURCE = HERE.parent / "tests/faults/replay/FloatBuffer.pr.in"
SIZES = (100, 200, 400, 800)
MIB = 1024 * 1024


def programs():
    original = SOURCE.read_text()
    assert "  while k < n do" in original and "fill(1000)" in original
    loop = original.replace("fn main() = println(fill(1000))",
                            "fn main() =\n  let n = read_int()\n  println(fill(n))")
    assert "let n = read_int()" in loop
    yield "loop", loop, "1"
    yield "recursive", """fn fill(a, k : Int, n : Int) =
  if k < n then fill(tbuf_set(a, k, 1.0), k + 1, n) else tbuf_get(a, 0)

fn main() =
  let n = read_int()
  println(fill(tbuf_new(n, 0.0), 0, n))
""", "1"
    yield "hoisted", loop.replace("  while", "  let one = 1.0\n  while").replace("k, 1.0", "k, one"), "1"
    yield "external", loop.replace("fill(n : Int)", "fill(n : Int, initial)").replace(
        ":= tbuf_new(n, 0.0)", ":= initial").replace("fill(n)", "fill(n, tbuf_new(n, 0.0))"), "1"
    # The original buffer must survive the first store, then the fresh
    # copy can travel alone. A shared destructive update would print 2.
    alias = loop.replace("  var a := tbuf_new(n, 0.0)",
                         "  let old = tbuf_new(n, 0.0)\n  var a := old")
    alias = alias.replace("tbuf_get(a, 0)", "tbuf_get(a, 0) + tbuf_get(old, 0)")
    assert "var a := old" in alias and "tbuf_get(old, 0)" in alias
    yield "alias", alias, "1"
    read = loop.replace("    a := tbuf_set(a, k, 1.0)\n", "")
    assert "tbuf_set" not in read
    yield "read", read, "0"
    yield "counter", read.replace("  var a := tbuf_new(n, 0.0)\n", "").replace(
        "tbuf_get(a, 0)", "to_float(k)"), None


def audit(run, binary, runtime):
    # Only the diagnostic copy of the IR is changed. Keep counters and timings separate.
    ir = binary.with_suffix(".ll").read_text()
    setter = next((op for op in ("prism_tbuf_set_bits", "prism_tbuf_set_owned", "prism_tbuf_set")
                   if f"call i64 @{op}(" in ir), None)
    if setter is None:
        raise ValueError("store call absent, update the copy probe")
    source = binary.with_suffix(".observed.ll")
    source.write_text(ir.replace(f"@{setter}(", "@observed_set("))
    exe = binary.with_suffix(".observed")
    run(os.getenv("PRISM_CC", "clang"), "-Wno-override-module", "-O2", source,
        f"-Dprism_tbuf_set={setter}", HERE / "buffer_probe.c", runtime / "libprism_rt.a", runtime / "libprism_libm.a",
        "-lm", "-pthread", "-o", exe)
    p = run(exe, stdin=b"1000\n")
    assert p.stdout == b"1\n", p
    match = re.fullmatch(rb"(\d+) calls (\d+) copies\n", p.stderr)
    assert match and int(match[1]) == 1000, p
    return int(match[2])


def numeric_loops(run, driver, work, flags):
    # Check the actual IO exit, a tuple exit and a live alias on both routes.
    totals = {}
    for name, answer in (("update", b"2000\n"), ("shared", b"2000\n1000\n"),
                         ("shared_kernel", b"2000\n1000\n"), ("dot", b"3000\n"),
                         ("words", b"-7\n77\n"),
                         ("boundary", b"2\n-1.5\n2\n12\n6\n"),
                         ("collections", b"old\nnew\nold\n2\nabc\naxc!ok\n4\n9\n-5\n11\n")):
        exe = work / name
        run(driver, "build", HERE / "numeric" / f"{name}.pr", "-O2", *flags, "-o", exe)
        p = run(exe, stdin=b"1000\n", extra=dict(PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1",
                                                 PRISM_CHECK_LEAKS="1"))
        if p.stdout != answer or b"0 cells leaked" not in p.stderr:
            raise ValueError((name, flags, p.stdout, p.stderr))
        log = exe.with_suffix(".stats")
        log.write_bytes(p.stderr)
        totals[name] = counters(log)
    if not flags:
        for name, counts in totals.items():
            if counts["allocated_bytes"] > 24000 or counts["cells"] > 100:
                raise ValueError((name, "loop allocation budget exceeded", counts))
        for name in ("update", "shared", "shared_kernel"):
            if totals[name]["rc_inc"] > 1200:
                raise ValueError((name, "extra retain per store", totals[name]))
    return totals


def exercise(driver, work, full, require_linear):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_") or k == "PRISM_CC"}
    env.update(HOME=str(work), XDG_CACHE_HOME="")

    def run(*args, stdin=None, extra=None, reject=False):
        p = subprocess.run(args, cwd=work, env=dict(env, **(extra or {})),
                           capture_output=True, input=stdin, timeout=120)
        if bool(p.returncode) != reject:
            raise ValueError((args, p.returncode, p.stderr[:900]))
        return p

    profile = work / "profile"
    library = dict(PRISM_LIB=str(ROOT / "lib"))
    run(driver, "test", PACKAGE / "tests/Laws.pr", extra=library)
    run(driver, "build", PACKAGE / "src/Main.pr", "-o", profile, extra=library)
    report = dict(compiler=digest(driver), fixture=digest(SOURCE), routes={})
    for route, flags in [("default", []), ("general", ["--general"])]:
        rows = report["routes"][route] = {}
        if require_linear:
            rows["numeric"] = numeric_loops(run, driver, work, flags)
        smoke = {"loop", "recursive"}
        if require_linear:
            smoke.add("hoisted")
        for name, text, answer in programs():
            if not full and name not in smoke:
                continue
            binary = work / f"{route}-{name}"
            source = binary.with_suffix(".pr")
            source.write_text(text)
            run(driver, "build", source, "-O2", "--save-temps", *flags, "-o", binary)
            if answer:
                rows[name] = json.loads(run(profile, "growth", binary, answer, *map(str, SIZES)).stdout)
            else:
                rows[name] = {}
            stats = dict(PRISM_ALLOC_STATS="1", PRISM_RC_STATS="1", PRISM_CHECK_LEAKS="1")
            p = run(binary, stdin=b"1000\n", extra=stats)
            assert p.stdout == (answer or "1000").encode() + b"\n", p
            log = binary.with_suffix(".stats")
            log.write_bytes(p.stderr)
            rows[name]["at_1000"] = counters(log)
            if full and answer == "1":
                runtime = next(work.glob(".cache/prism/embedded/*/runtime"), driver.parents[1] / "runtime")
                rows[name]["copies"] = audit(run, binary, runtime)
        # Preserve the answer and cap growth, allowing future improvements.
        for name in ("loop", "recursive"):
            samples = rows[name]["samples"]
            assert [p["input"] for p in samples] == list(SIZES)
            for sample in samples:
                n = sample["input"]
                copies = 0 if name == "recursive" and not flags else 1
                assert sample["bytes"] <= copies * 8 * n * n + 7000 * n + 10000, sample
                assert sample["cells"] <= 180 * n + 200, sample
    fast = report["routes"]["default"]
    if require_linear:
        for name in ("loop", "hoisted"):
            for sample in fast[name]["samples"]:
                n = sample["input"]
                assert sample["bytes"] <= 100 * n + 5000, sample
                assert sample["cells"] <= 3 * n + 100, sample
                assert sample["rc_inc"] <= 5 * n + 200, sample
        # A loop-invariant float needs only one box, regardless of trip count.
        assert fast["hoisted"]["at_1000"]["cells"] <= 100
        if full:
            assert fast["loop"]["copies"] == 0
            assert fast["hoisted"]["copies"] == 0
            assert fast["alias"]["copies"] <= 1
            assert fast["counter"]["at_1000"]["cells"] <= 100
    # An optimized loop may no longer reproduce the excess. In that case
    # exercise the reducer on the same program using the general route.
    left = work / "default-recursive"
    base = fast["recursive"]["at_1000"]["allocated_bytes"]
    route = "default" if fast["loop"]["at_1000"]["allocated_bytes"] - base >= MIB else "general"
    right = work / f"{route}-loop"
    blocked = run(profile, "reduce-bytes", left, right, "wrong", "1000", str(MIB), reject=True)
    assert blocked.stderr == b"wrong answer\n", blocked
    gap = report["routes"][route]["loop"]["at_1000"]["allocated_bytes"] - base
    if gap >= MIB:
        reduced = json.loads(run(profile, "reduce-bytes", left, right, "1", "1000", str(MIB)).stdout)
        assert 0 < reduced["input"] <= 1000 and reduced["unknown"] == 0, reduced
        report["excess_mib"] = dict(reduced, route=route, baseline="default-recursive")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--full", action="store_true", help="also count copies and measure controls")
    parser.add_argument("--require-linear", action="store_true", help="require the optimized loop budget")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        print(json.dumps(exercise(args.driver.absolute(), Path(tmp).resolve(), args.full, args.require_linear), indent=2))
