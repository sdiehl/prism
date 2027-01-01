"""Exercise the installed verifier with Z3, adverse solvers and the Rust corpus."""
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def verdicts(result):
    """Extract unsuccessful definitions without counting repeated solver queries."""
    output = result.stdout + "\n" + result.stderr
    codes = re.findall(r"\[(E80\d\d)\]", output)
    if codes:
        return {"diagnostic": codes[0]}
    if not result.returncode:
        assert ": verified" in output, result
        return {}
    failures = {}
    for line in output.splitlines():
        match = re.match(r"^\s*(?:Main\.)?(\w+)[^:]*: (pending|refuted|counterexample)\b", line)
        if match:
            name, kind = match.groups()
            failures[name] = "pending" if kind == "pending" else "refuted"
    assert failures, result
    return failures


def exercise(image, work):
    env = dict(os.environ, HOME=str(work), PRISM_HOME=str(image))
    for key in ("PRISM_FRONTEND", "PRISM_LIB"):
        env.pop(key, None)

    def run(src, *args):
        (work / "Main.pr").write_text(src)
        return subprocess.run([image / "bin/prism", "verify", *args, "Main.pr"],
                              cwd=work, env=env, text=True, capture_output=True, timeout=30)

    inc = """fn inc(x : Int) : Int
  requires x >= 0
  ensures |r| r > x
  ensures |r| r >= 0
  = x + 1
"""
    valid = run(inc)
    assert valid.returncode == 0 and valid.stdout.count("verified") == 2, valid
    invalid = run(inc.replace("r > x", "r > 100"))
    assert invalid.returncode != 0 and "refuted" in invalid.stderr, invalid
    unsupported = run(inc.replace("x + 1", "x * x"))
    assert unsupported.returncode != 0 and "unsupported" in unsupported.stderr, unsupported
    assert run("fn plain(x : Int) : Int = x\n").returncode == 0
    logic = """logic fn between(x : Int, y : Int) : Bool = x <= y
logic fn nonnegative(n : Int) : Bool = between(0, n)
fn absolute(x : Int) : Int
  ensures |r| nonnegative(r)
  = if x < 0 then -x else x
"""
    ok = run(logic)
    assert ok.returncode == 0 and "verified" in ok.stdout, ok
    bad = run(logic.replace("between(0, n)", "between(n, 0)"))
    assert bad.returncode and "refuted" in bad.stderr, bad
    recursive_logic = run("logic fn circular(x : Int) : Int = circular(x)\n")
    assert recursive_logic.returncode, recursive_logic

    callee = "fn positive(x : Int) : Int requires x > 0 = x\n"
    safe = "fn caller(x : Int) : Int = if x > 0 then positive(x) else 0\n"
    unsafe = "fn bad() : Int = positive(0)\n"
    for definitions in (callee, "import Helper (positive)\n"):
        (work / "Helper.pr").write_text("pub " + callee)
        good = run(definitions + safe)
        assert good.returncode == 0 and "call preconditions" in good.stdout, good
        failed = run(definitions + safe + unsafe)
        assert failed.returncode and "refuted" in failed.stderr, failed
    escape = run(callee + "fn escape() = positive\n")
    assert escape.returncode and "pending" in escape.stderr, escape
    shadow = run(callee + """fn caller(x : Int) : Int requires x > 0 =
  let x = 0
  positive(x)
""")
    assert shadow.returncode, shadow

    bare = run("total fn bad(n : Int) : Int = bad(n)\n")
    assert bare.returncode and "pending" in bare.stderr and "bad" in bare.stderr, bare

    overloaded = """type Token = Token
fn spin(n : Int) : Bool = spin(n)
instance eqToken : Eq(Token)
  fn eq(_a, _b) = spin(0)
fn same(a : Token, b : Token) : Bool = a == b
fn indirect() : Bool = same(Token, Token)
fn hidden() : Bool = Token == Token
total fn ranked(n : Int) : Bool requires n >= 0 decreases n = """
    for body in ("Token == Token", "indirect()", "hidden()"):
        result = run(overloaded + body + "\n")
        assert result.returncode and "pending" in result.stderr, result

    primitive = run("""fn same(a : Int, b : Int) : Bool = a == b
total fn ranked(n : Int) : Bool requires n >= 0 decreases n = same(n, 0)
""")
    assert primitive.returncode == 0 and "ranking entry: verified" in primitive.stdout, primitive
    mixed = run("total fn bare(n : Int) : Int ensures |r| r == n = n\n")
    assert mixed.returncode and "pending" in mixed.stderr and "ensures 1: verified" in mixed.stdout, mixed

    countdown = """total fn down(n : Int) : Int
  requires n >= 0
  decreases n
  = if n == 0 then 0 else if n == 1 then down(n - 1) else down(n - 2)
"""
    ranked = run(countdown)
    assert ranked.returncode == 0 and ranked.stdout.count("ranking") == 5, ranked
    for change in ("n + 1", "n", "n - 3"):
        broken = run(countdown.replace("n - 2", change))
        assert broken.returncode, broken
    negative = run(countdown.replace("requires n >= 0", "requires n >= -1"))
    assert negative.returncode and "ranking entry" in negative.stderr, negative
    spin = run("fn spin(x : Int) : Int = spin(x)\n" + countdown.replace("down(n - 2)", "spin(n)"))
    assert spin.returncode and "pending" in spin.stderr, spin
    hidden = run(countdown.split("  =")[0] + """  =
    let n = n + 1
    if n == 0 then 0 else down(n - 1)
""")
    assert hidden.returncode, hidden

    independent = run("""total fn identity(n : Int) : Int
  ensures |r| r == n
  decreases n
  = n
""")
    assert independent.returncode and "pending" in independent.stderr, independent
    assert "ensures 1: verified" in independent.stdout, independent
    partial = run("""fn divide(x : Int) : Int = 1 / x
total fn broken(n : Int) : Int requires n >= 0 decreases n = divide(n)
""")
    assert partial.returncode and "pending" in partial.stderr, partial
    invalid_measure = run(countdown.replace("decreases n", "decreases n > 0"))
    assert invalid_measure.returncode, invalid_measure
    bad_domain = run("""fn positive(x : Int) : Int requires x > 0 = x
total fn caller(x : Int) : Int requires x >= 0 decreases x = positive(x)
""")
    assert bad_domain.returncode and "call preconditions" in bad_domain.stderr, bad_domain

    fake = work / "solver"
    fake.write_text("#!/bin/sh\ncat > query\necho unknown\n")
    fake.chmod(0o755)
    unknown = run(inc, "--solver", fake)
    assert unknown.returncode != 0 and "inconclusive" in unknown.stderr, unknown
    assert (work / "query").read_text() == """(set-logic QF_LIA)
(declare-const x0 Int)
(assert (>= x0 0))
(assert (not (> (+ x0 1) x0)))
(check-sat)
"""
    # Repeated uses must not duplicate the whole previous expression.
    # A failing regression still fits comfortably in memory at depth 12.
    def doubling(depth, *, guarded):
        body = "  let x = x + x\n" * depth
        if guarded:
            return (callee + "fn twice(x : Int) : Int =\n" + body
                    + "  if x > 0 then positive(x) else 1\n")
        return ("fn twice(x : Int) : Int requires x > 0 ensures |r| r > x =\n"
                + body + "  x\n")

    def query_size(src):
        query = work / "query"
        query.unlink(missing_ok=True)
        result = run(src, "--solver", fake)
        assert result.returncode and "inconclusive" in result.stderr, result
        return query.stat().st_size

    for guarded in (False, True):
        small = query_size(doubling(6, guarded=guarded))
        program = doubling(12, guarded=guarded)
        large = query_size(program)
        assert large <= 3 * small, (small, large)
        proved = run(program)
        label = "call preconditions" if guarded else "ensures 1"
        assert proved.returncode == 0 and label in proved.stdout, proved
        if guarded:
            wrong = run(program.replace("if x > 0", "if x >= 0"))
            assert wrong.returncode and "refuted" in wrong.stderr, wrong
    nested = """logic fn diff(x : Int, y : Int) : Int = let x = x + 1 in x - y
fn outer(x : Int) : Int ensures |r| diff(r, x) == 2 =
  let y = x + 1
  y
"""
    ok = run(nested)
    assert ok.returncode == 0 and "verified" in ok.stdout, ok
    wrong = run(nested.replace("diff(r, x)", "diff(x, r)"))
    assert wrong.returncode and "refuted" in wrong.stderr, wrong

    first = run(inc, "--solvers", f"z3,{fake}")
    assert first.returncode == 0, first
    split = run(inc, "--solvers", f"z3,{fake}", "--require-agreement")
    assert split.returncode != 0 and not split.stdout, split
    failed = run(inc, "--solver", "/usr/bin/false")
    assert failed.returncode != 0, failed

    fake.write_text("#!/bin/sh\ncat >/dev/null\necho sat\n")
    disagreement = run(inc, "--solvers", f"z3,{fake}", "--require-agreement")
    assert disagreement.returncode and "disagreement" in disagreement.stderr, disagreement
    fake.write_text("#!/bin/sh\ncat >/dev/null\necho unsat\necho sat\n")
    contradictory = run(inc, "--solver", fake)
    assert contradictory.returncode and "inconclusive" in contradictory.stderr, contradictory

    if len(sys.argv) > 2:
        reference = Path(sys.argv[2]).resolve()
        cases = Path(sys.argv[3]).resolve()
        fixtures = sorted(cases.glob("*.pr"))
        assert len(fixtures) >= 9, cases
        for case in fixtures:
            candidate = run(case.read_text())
            oracle = subprocess.run([reference, "verify", "Main.pr"], env=env,
                                    cwd=work, text=True, capture_output=True, timeout=60)
            assert oracle.returncode in (0, 1), (case, oracle)
            assert candidate.returncode == oracle.returncode, (case, candidate, oracle)
            expected, actual = verdicts(oracle), verdicts(candidate)
            # Rust leaves the shadowed argument pending. Resolving the local
            # binding makes the false requirement 0 > 0 directly refutable.
            if case.stem == "call_requires" and expected.get("shadow") == "pending":
                expected["shadow"] = "refuted"
            assert actual == expected, (case, actual, expected)
        print(f"solver corpus agreed on {len(fixtures)} files")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
    print("solver checks passed")
