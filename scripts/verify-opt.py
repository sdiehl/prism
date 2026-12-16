"""Exercise every late optimization round on library modules and examples."""

import argparse
import os
import re
import subprocess
import tempfile
import time
import tomllib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PRISM = Path("target/release/prism")
LIBRARY = Path("lib/std")
EXAMPLES = Path("examples")
PASSES = {"Simplify", "Inline", "Cse"}
FIELDS = {"valid", "invalid", "unsupported", "limited", "infrastructure", "cached", "changed", "changed_valid"}


def compile_one(path, verify):
    args = [PRISM, "dump", "lowered", "-O2", path]
    if verify:
        args.append("--verify-opt")
    start = time.perf_counter()
    env = dict(os.environ, PRISM_COMPILER_CACHE="0")
    env.pop("PRISM_VERIFY_OPT", None)
    proc = subprocess.run(
        args, stderr=subprocess.PIPE, stdout=subprocess.DEVNULL, text=True,
        env=env,
    )
    elapsed = time.perf_counter() - start
    if proc.returncode:
        raise RuntimeError(f"{path} failed\n{proc.stderr}")
    reports = defaultdict(Counter)
    for line in proc.stderr.splitlines():
        if line.startswith("verify-opt-skip "):
            prefix, reason = line.split(" reason=", 1)
            fields = dict(token.split("=") for token in prefix.split()[1:])
            reports[fields["pass"]][reason] += int(fields["count"])
        if line.startswith("verify-opt "):
            fields = dict(token.split("=") for token in line.split()[1:])
            name = fields.pop("pass")
            if fields.keys() != FIELDS:
                raise RuntimeError(f"{path} malformed report {line}")
            reports[name].update({k: int(v) for k, v in fields.items()})
    if reports.keys() != (PASSES if verify else set()):
        raise RuntimeError(f"{path} unexpected validation passes {list(reports)}")
    return reports, elapsed


def check(item):
    path, measure, reverse = item
    baseline = 0
    if measure and not reverse:
        _, baseline = compile_one(path, False)
    reports, elapsed = compile_one(path, True)
    if measure and reverse:
        _, baseline = compile_one(path, False)
    return reports, baseline, elapsed


def corpus(label, paths, measure):
    totals = defaultdict(Counter)
    baseline = elapsed = 0
    work = [(path, measure, index % 2) for index, path in enumerate(paths)]
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        for reports, off, on in pool.map(check, work):
            for name, counts in reports.items():
                totals[name].update(counts)
            baseline += off
            elapsed += on
    print(f"{label} ({len(paths)} inputs)", flush=True)
    if measure:
        print(f"Sum of compile times off={baseline:.2f}s on={elapsed:.2f}s")
    for name, counts in sorted(totals.items()):
        print(name, *(f"{k}={counts[k]}" for k in sorted(FIELDS)), flush=True)
        reasons = sorted(counts.keys() - FIELDS)
        if sum(counts[r] for r in reasons) != counts["unsupported"]:
            raise RuntimeError(f"{label} incomplete unsupported breakdown in {name}")
        for reason in reasons:
            print(f"  {reason}: {counts[reason]}")
        if counts["changed_valid"] > min(counts["changed"], counts["valid"]):
            raise RuntimeError(f"{label} inconsistent changed counts in {name}")
        if not counts["valid"] or counts["invalid"] or counts["infrastructure"]:
            raise RuntimeError(f"{label} failed validation in {name}")


def bind_program(size, channel):
    """Keep the answer equal to the block size, including after a resumption."""
    increments = "".join(f"  let x{i} = x{i - 1} + 1\n" for i in range(1, size))
    last = f"x{size - 1}"
    if channel == "pure":
        return f"fn main() =\n  let x0 = 1\n{increments}  println({last})\n"
    if channel == "writer":
        body = "  tell(1)\n" * size
        return f"""effect Writer
  tell(Int) : Unit

fn emit() : Unit ! {{Writer}} =
{body}
fn run_block() =
  let f =
    handle emit() with
      tell(n) resume k => \\(s) -> k(())(s + n)
      return _r => \\(s) -> s
  f(0)

fn main() = println(run_block())
"""
    if channel == "state":
        return f"""effect State
  get() : Int
  put(Int) : Unit

fn update() : Int ! {{State}} =
  let x0 = get()
{increments}  put({last})
  get()

fn run_block() =
  let f =
    handle update() with
      get() resume k => \\(s) -> k(s)(s)
      put(n) resume k => \\(_s) -> k(())(n)
      return r => \\(_s) -> r
  f(1)

fn main() = println(run_block())
"""
    if channel == "abort":
        return f"""effect Stop
  never stop(Int) : Int

fn work(n) : Int ! {{Stop}} =
  let x0 = n
{increments}  stop({last})

fn run_block(n) =
  handle work(n) with
    never stop(code) => code
    return _r => 0

fn main() = println(run_block(1))
"""
    clause = {"reader": "k(env)", "resume": "k(env - 1) + 1"}[channel]
    return f"""effect Reader
  ask() : Int

fn read() : Int ! {{Reader}} =
  let x0 = ask()
{increments}  {last}

fn with_env(env) =
  handle read() with
    ask() resume k => {clause}
    return r => r

fn main() = println(with_env(1))
"""


def check_bind_work(directory):
    """Doubling the block must stay below quadratic growth, independent of CPU speed."""
    path = Path(directory) / "binds.pr"
    for channel in ("pure", "reader", "state", "writer", "abort", "resume"):
        phase = "opt.late" if channel == "pure" else "lower.effects"
        counts = []
        for size in (256, 512):
            path.write_text(bind_program(size, channel))
            run = subprocess.run(
                [PRISM, "run", "--no-compiler-cache", "--time-compile", path],
                capture_output=True, text=True, check=True,
            )
            visits = re.search(rf"phase\s+{re.escape(phase)}\s+.*core_visits=(\d+)", run.stderr)
            if not visits or run.stdout.splitlines()[0] != str(size):
                raise RuntimeError(f"{channel} missing {phase} measurement or wrong output for {size} binds")
            counts.append(int(visits[1]))
        if not 0 < counts[1] < 3 * counts[0]:
            raise RuntimeError(f"{channel} {phase} work grew too quickly: {counts}")
        print(channel, phase, "visits", counts, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure", action="store_true", help="also time unchecked library builds")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check_bind_work(directory)
        # With no main, lowering retains the imported module and its dependencies.
        modules = []
        for source in sorted(LIBRARY.rglob("*.pr")):
            name = ".".join(source.relative_to(LIBRARY).with_suffix("").parts)
            driver = Path(directory) / f"{name}.pr"
            driver.write_text(f"import {name}\n")
            modules.append(driver)
        corpus("stdlib", modules, args.measure)
        # A combined library must keep unrelated handlers independent.
        # Reversing the imports also varies operation and fresh binder order.
        combined = []
        for order, drivers in (("forward", modules), ("reverse", reversed(modules))):
            path = Path(directory) / f"combined-{order}.pr"
            path.write_text("".join(driver.read_text() for driver in drivers))
            combined.append(path)
        corpus("combined stdlib", combined, False)
    manifest = tomllib.loads((EXAMPLES / "manifest.toml").read_text())
    corpus("examples", [EXAMPLES / row["path"] for row in manifest["example"]], False)


if __name__ == "__main__":
    main()
