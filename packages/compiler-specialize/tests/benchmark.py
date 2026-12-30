"""Paired, in-process throughput and end-to-end cost of guest specialization."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from projection import CASES, PACKAGE
from certificates import TAGS

# Same driver and result handling on every path. Keep results observable,
# vary the dynamic input and keep the warmup outside the measured interval.
DRIVER = r"""
fn batch(n : Int, acc : Int, f : (Int) -> Result(Int, String)) : Int ! {IO} =
  if n == 0 then
    acc
  else
    let x = n % 1024 - OFFSET
    let Ok(y) = f(x) else exit(1)
    batch(n - 1, acc + y, f)

fn main() =
  let [label, raw] = args() else exit(2)
  let Some(n) = parse_int(raw) else exit(2)
  SETUP
  let warm = batch(4096, 0, f)
  let start = prim_mono_now()
  let total = batch(n, 0, f)
  let elapsed = prim_mono_now() - start
  println("{warm} {total} {elapsed}")
"""
INTERPRET = """import Compiler.Specialize.Interpret (bind_inputs)
import Fixtures (fixture)
"""
SETUP = """let Some((e, facts)) = fixture(label) else exit(1)
  let Ok(f) = bind_inputs(e, facts) else exit(1)"""
DIRECT = "let f = \\(x) -> Ok(residual(x))"


def execute(*args, stats=False):
    env = os.environ.copy()
    for key in ("PRISM_ALLOC_STATS", "PRISM_CHECK_LEAKS"):
        env.pop(key, None)
    if stats:
        env.update(PRISM_ALLOC_STATS="1", PRISM_CHECK_LEAKS="1")
    begin = perf_counter_ns()
    p = subprocess.run(args, capture_output=True, text=True, env=env, timeout=180)
    elapsed = perf_counter_ns() - begin
    if p.returncode or (stats and "prism: 0 cells leaked" not in p.stderr):
        raise RuntimeError((args, p.returncode, p.stderr, p.stdout))
    return p.stdout, elapsed, p.stderr


def compile_program(prism, source, out):
    return execute(prism, "build", source, "--backend", "llvm", "-O2",
                   "--backend-opt", "2", "-o", out)[1]


def report(values):
    mid = median(values)
    return dict(median=mid, mad=median(abs(x - mid) for x in values), samples=values)


def allocation(binary, name, n):
    stats = execute(binary, name, str(n), stats=True)[2]
    return [int(re.search(r"prism: (\d+) " + unit, stats)[1])
            for unit in ("cells allocated", "cell bytes allocated")]


def visits(e, x, env):
    """Independent semantic dispatch count, never part of timed code."""
    tag = e["$"]
    if tag == "Num":
        return e["_0"], 1
    if tag == "Input":
        return x, 1
    if tag == "Slot":
        return env[e["_0"]], 1
    if tag == "Bind":
        v, a = visits(e["_1"], x, env)
        w, b = visits(e["_2"], x, {**env, e["_0"]: v})
        return w, 1 + a + b
    if tag == "IfLess":
        l, a = visits(e["_0"], x, env)
        r, b = visits(e["_1"], x, env)
        v, c = visits(e["_2" if l < r else "_3"], x, env)
        return v, 1 + a + b + c
    l, a = visits(e["_1"], x, env)
    r, b = visits(e["_2"], x, env)
    op = e["_0"]["$"]
    if op in ("Divide", "Remainder"):
        q = abs(l) // abs(r) * (-1 if (l < 0) != (r < 0) else 1)
        value = q if op == "Divide" else l - q * r
    else:
        value = {"Plus": l + r, "Minus": l - r, "Times": l * r}[op]
    return value, 1 + a + b


def literal(node):
    if type(node) is int:
        return str(node)
    tag = node["$"]
    if tag not in TAGS:
        raise ValueError(tag)
    args = [literal(node[f"_{i}"]) for i in range(len(node) - 1)]
    return tag + ("(" + ", ".join(args) + ")" if args else "")


def fixed_program(tree, facts, driver):
    # Give ordinary O2 the same constants directly, without our partial evaluator.
    bindings = ", ".join(f"({literal(k)}, {literal(v)})" for k, v in facts)
    setup = f"let Ok(f) = bind_inputs({literal(tree)}, [{bindings}]) else exit(1)"
    return ("import Compiler.Specialize (..)\nimport Compiler.Specialize.Interpret (bind_inputs)\n"
            + driver.replace("SETUP", setup))


def measure(prism, root, guest, name, rounds, count):
    (tree, facts), artifact = json.loads(execute(guest, name, "certificate")[0])
    offset = 0 if name == "guard" else 512
    cycle = [visits(tree, i - offset, dict(facts)) for i in range(1024)]
    total = sum(v for v, _ in cycle)
    expected = (4 * total, count // 1024 * total)
    source = artifact["source"]
    phases = []
    for _ in range(rounds):
        generated, elapsed, _ = execute(guest, name, "measure")
        times, text = generated.split("\n", 1)
        if text != source:
            raise ValueError("unstable output")
        phases.append([*map(int, times.split()), elapsed])
    driver = DRIVER.replace("OFFSET", str(offset))
    hand = f"pub fn residual(x : Int) : Int = {CASES[name][0]}\n"
    variants = {"interpreter": INTERPRET + driver.replace("SETUP", SETUP),
                "fixed": fixed_program(tree, facts, driver),
                "residual": source + driver.replace("SETUP", DIRECT),
                "hand": hand + driver.replace("SETUP", DIRECT)}
    files = {}
    for key, code in variants.items():
        path = root / "examples" / (key.title() + ".pr")
        path.write_text(code.replace("[label, raw]", "[_label, raw]") if key != "interpreter" else code)
        files[key] = path
    # Charge rechecking the actual emitted module, without a benchmark driver.
    module = root / "examples/Generated.pr"
    module.write_text(source)
    checks = [execute(prism, "check", module)[1] for _ in range(3)]
    compile_times = {key: [] for key in files}
    order = list(files)
    for i in range(3):
        for key in order[i:] + order[:i]:
            compile_times[key].append(compile_program(prism, files[key], root / key))
    # Populate caches with the unmodified module before changing a constant.
    edited = root / "examples" / "Edit.pr"
    edited.write_text(variants["residual"])
    reuse = [prism, "build", edited, "--backend", "llvm", "-O2", "--backend-opt", "2",
             "--reuse-core", root / ("core-" + name), "-o", root / "edit"]
    execute(*reuse)
    warm_build = execute(*reuse)[1]
    edited.write_text(variants["residual"].replace("4096", "4097"))
    edit_build = execute(*reuse)[1]
    samples = {key: [] for key in files}
    for i in range(rounds):
        for key in order if i % 2 == 0 else reversed(order):
            output = execute(root / key, name, str(count))[0]
            warm, checksum, elapsed = map(int, output.split())
            if (warm, checksum) != expected or elapsed <= 0:
                raise ValueError((name, key, warm, checksum, expected, elapsed))
            samples[key].append(elapsed / count)
    costs = {}
    for key, path in files.items():
        binary = root / key
        before = allocation(binary, name, 0)
        after = allocation(binary, name, count)
        cells, size = [(b - a) / count for a, b in zip(before, after)]
        costs[key] = dict(ns_per_input=report(samples[key]), cells=cells, bytes=size,
                          executable_bytes=binary.stat().st_size, compile_ns=report(compile_times[key]))
    delta = report([a - b for a, b in zip(samples["interpreter"], samples["residual"])])
    # A preinstalled interpreter costs no build. Charge the entire generated
    # build, recheck and producer process (including validation and startup).
    upfront = report([row[2] + checks[i % 3] + compile_times["residual"][i % 3]
                      for i, row in enumerate(phases)])
    payoff = None
    if delta["median"] > 3 * delta["mad"] and min(delta["samples"]) > 0:
        payoff = math.ceil(upfront["median"] / delta["median"])
    print(name, {k: round(v["ns_per_input"]["median"], 2) for k, v in costs.items()},
          "break-even", payoff, flush=True)
    return dict(costs=costs, warm_build_ns=warm_build, harness_edit_ns=edit_build,
                source_bytes=len(source.encode()),
                trace_bytes=len(json.dumps(artifact["trace"], separators=(",", ":")).encode()),
                guest_nodes_per_input=sum(d for _, d in cycle) / len(cycle),
                specialize_ns=report([r[0] for r in phases]), verify_ns=report([r[1] for r in phases]),
                generation_process_ns=report([r[2] for r in phases]), check_ns=report(checks),
                upfront_ns=upfront, saved_ns=delta, break_even=payoff)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--cycles", type=int, default=64)
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    if args.rounds < 3 or args.cycles < 1:
        parser.error("need at least three rounds and one cycle")
    prism = args.prism.resolve()
    count = args.cycles * 1024
    version = execute(prism, "--version")[0].strip()
    results = dict(platform=platform.platform(), compiler=version, inputs=count,
                   driver_sha256=hashlib.sha256(prism.read_bytes()).hexdigest(), cases={})
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for sub in ("src", "examples"):
            shutil.copytree(PACKAGE / sub, root / sub)
        shutil.copy(PACKAGE / "prism.pr", root)
        guest = root / "guest"
        results["producer_build_ns"] = compile_program(prism, root / "examples/Guest.pr", guest)
        for key in [args.case] if args.case else CASES:
            results["cases"][key] = measure(prism, root, guest, key, args.rounds, count)
            args.output.write_text(json.dumps(results, indent=2) + "\n")
