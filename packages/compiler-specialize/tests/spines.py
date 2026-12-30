"""Compile all prefix depths. Exercise dynamic recursion, returns and faults."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from projection import PACKAGE, observe
from workload import project, replay, report_rows

MAIN = """
fn make(n : Int, xs : Guest) : Guest =
  if n == 0 then xs else make(n - 1, C0(1, xs))

fn main() =
  let [raw] = args() else exit(2)
  let Some(n) = parse_int(raw) else exit(2)
  let xs =
    if n < 0 then C3(Empty)
    elif n == 0 then Empty
    else make(n, C1(2, C2(C3(Empty))))
  println(show(residual(xs, -2)))
"""


FIXED = """
fn main() =
  let xs = if args() == ["0"] then C0(C2(C1(Empty))) else C1(Empty)
  match residual(xs, 0) of
    None => println("missing")
    Some(v) => println(show(v))
"""

LIVE = """
fn sample(n : Int) =
  let dead = C2(C5(Empty))
  if n == 0 then dead
  elif n == 1 then C1(dead)
  elif n == 2 then C5(Empty)
  else C4(n, C3(C4(n, dead)))

fn main() =
  let [raw] = args() else exit(2)
  let Some(n) = parse_int(raw) else exit(2)
  let answer =
    handle residual(sample(n), 0) with
      read_key(key) resume k =>
        println("read {key}")
        k(if key < 0 then None else Some(key + 1))
      return v => v
  match answer of
    None => println("missing")
    Some(v) => println(show(v))
"""


def check_trace(cmd, n, expected):
    if n == 2:
        # A fatal key must not be forwarded, or lose earlier output.
        p = subprocess.run(cmd, capture_output=True, timeout=10)
        if (p.returncode, p.stdout, p.stderr) != (1, expected, b"fatal: division by zero\n"):
            raise ValueError(p)
    elif observe(*cmd) != expected:
        raise ValueError((cmd, expected))


def builds(prism, root, path, full):
    binary = root / "probe"
    for backend in ("llvm", "native"):
        for opt in ([0, 1, 2] if full else [2]):
            for route in ([], ["--general"]):
                subprocess.run([prism, "build", path, "--backend", backend,
                                f"-O{opt}", *route, "-o", binary], check=True, timeout=120)
                yield binary, backend, opt, route


def handlers(prism, root, full):
    generator = root / "handlers"
    subprocess.run([prism, "build", PACKAGE / "examples/Handlers.pr", "-o", generator],
                   check=True, timeout=180)
    trials = 0
    for mode, main, cases in [
        ("fixed", FIXED, {0: b"42\n", 1: b"missing\n"}),
        ("live", LIVE, {0: b"42\n42\n", 1: b"42\nmissing\n", 2: b"42\n",
                        5: b"42\n42\n42\n", 9: b"42\nmissing\n",
                        8: b"42\nread 8\n9\nread 8\n9\n", -1: b"42\nread -1\nmissing\n"}),
    ]:
        module = observe(generator, mode)
        if (b"read_key" in module) != (mode == "live") or b"C0(rest) => walk(rest, 42)" not in module:
            raise ValueError(module)
        for n, expected in cases.items():
            check_trace([generator, mode, "run", str(n)], n, expected)
        path = root / "Main.pr"
        path.write_bytes(module + main.encode())
        for binary, backend, opt, route in builds(prism, root, path, full):
            for n, expected in cases.items():
                check_trace([binary, str(n)], n, expected)
                trials += 1
    print(f"{trials} handler observations matched", flush=True)


RECORDED = """
fn cells(raw : List(String)) : Guest =
  match raw of
    [] => Empty
    s :: more =>
      let rest = cells(more)
      if s == "stop" then C2(rest)
      elif s == "fixed" then C3(rest)
      else
        let Some(n) = parse_int(s) else exit(2)
        C0(n, C1(rest))

fn main() =
  let xs = cells(args())
  let value = ENTRY
  match value of
    Completed(i, answer) => println("done {i} {show(answer)}")
    Mismatch(i, a, b) => println("mismatch {i} {a} {b}")
    Exhausted(i, n) => println("exhausted {i} {n}")
"""
FORWARD = """
    handle replay(xs, 0) with
      read_live(n) resume k =>
        println("live {n}")
        k(if n < 0 then None else Some(n + 1))
      return v => v"""


def recordings(prism, root, full):
    generator = root / "recorded"
    subprocess.run([prism, "build", PACKAGE / "examples/Recorded.pr", "-o", generator],
                   check=True, timeout=180)
    trials = 0
    for mode, suffix in [
        ("empty", None),
        ("closed", "56\nexhausted 3 1"),
        ("open", "56\nlive 1\n2\nlive 2\n3\ndone 3 Some(3)"),
        ("miss", "done 3 None"),
    ]:
        module = observe(generator, mode)
        closed = mode in ("empty", "closed")
        if (b"read_live" in module) == closed:
            raise ValueError(module)
        cases = {
            "8": "exhausted 0 8",
            "fixed stop": "done 0 Some(1)",
        } if mode == "empty" else {
            "stop 8": "done 0 Some(0)",
            "8 stop 1": "12\ndone 1 Some(12)",
            "fixed 8 5 8": "12\n1\n34\ndone 2 Some(34)",
            "7": "mismatch 0 8 7",
            "8 6": "12\nmismatch 1 8 6",
            "8 8 8": "12\n34\nmismatch 2 6 8",
            "8 8 6 1 2": "12\n34\n" + suffix,
        }
        if mode == "open":
            cases["8 8 6 -1 2"] = "12\n34\n56\nlive -1\ndone 3 None"
        for inputs, result in cases.items():
            if observe(generator, mode, *inputs.split()) != (result + "\n").encode():
                raise ValueError((mode, inputs, result))
        main = RECORDED.replace("ENTRY", "replay(xs, 0)" if closed else FORWARD)
        path = root / "Main.pr"
        path.write_bytes(module + main.encode())
        for binary, backend, opt, route in builds(prism, root, path, full):
            for inputs, result in cases.items():
                actual = observe(binary, *inputs.split())
                if actual != (result + "\n").encode():
                    raise ValueError((mode, backend, opt, route, inputs, result, actual))
                trials += 1
    print(f"{trials} recorded executions matched", flush=True)


def qualify(prism, root, full):
    recordings(prism, root, full)
    handlers(prism, root, full)
    generator = root / "spines"
    subprocess.run([prism, "build", PACKAGE / "examples/Spines.pr", "-o", generator],
                   check=True, timeout=180)
    trials = 0
    for depth in range(3):
        module = observe(generator, str(depth))
        if (module.count(b"fn step") != depth or
                (b"C1(3, xs)" in module) != (depth < 2) or
                (b"C0(5, " in module) != (depth == 0)):
            raise ValueError((depth, module))
        path = root / "Main.pr"
        path.write_bytes(module + MAIN.encode())
        binary = root / "probe"
        for backend in ("llvm", "native"):
            for opt in ([0, 1, 2] if full else [2]):
                for route in ([], ["--general"]) if full else ([],):
                    subprocess.run([prism, "build", path, "--backend", backend,
                                    f"-O{opt}", *route, "-o", binary], check=True, timeout=120)
                    for n in (-1, 0, 1, 11, 100000):
                        # (-2 + 5) * 3, then n additions, doubling and early return.
                        expected = None if n < 0 else b"9\n" if n == 0 else f"{(9 + n) * 2}\n".encode()
                        actual = observe(binary, str(n))
                        if actual != expected:
                            raise ValueError((depth, backend, opt, route, n, expected, actual))
                        trials += 1
    print(f"{trials} recursive executions matched", flush=True)
    sites = [{"kind": kind, "words": words} for kind, words in
             [("alloc", 0), ("alloc_closure", 3), ("reuse_alloc", 5), ("reuse_alloc", 7)]]
    rows = list(project(sites, ["0 0", "11 0", "17 13", "99 99"]))
    for site, (tag, _, calls, hits, _) in zip(sites, rows, strict=True):
        site.update(calls=calls, reused=hits, fresh=calls-hits, misses=calls-hits if tag == 2 else 0)
    report = dict(format="prism-bootstrap-sites-v1", sites=sites,
                  totals=dict(fresh=15, reused=112, misses=4))
    if report_rows(report) != rows:
        raise ValueError("profile changed during projection")
    report["totals"]["fresh"] += 1
    try:
        report_rows(report)
    except ValueError:
        pass
    else:
        raise ValueError("accepted corrupt profile")
    result = replay(prism, root, rows, 1)
    if result["fresh_bytes"] != 784:
        raise ValueError(result)
    print("Allocation replay matched zero, fresh, partial and complete reuse")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        qualify(args.prism.resolve(), Path(tmp), args.full)
