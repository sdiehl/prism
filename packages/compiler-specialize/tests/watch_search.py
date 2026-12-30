"""Search a fixed set of magnitude checks using the installed watch driver."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns as clock

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "compiler/tests"))
from watch_client import watch, replace_file

SOURCE = Path(__file__).resolve().parents[1] / "src/Compiler/Specialize.pr"
GUARDS = {
    "original": "n > -magnitude && n < magnitude",
    "ill-typed": "n + 1",
    "unchecked": "true",
    "inclusive": "abs(n) <= magnitude",
    "positive-first": "n < magnitude && n > -magnitude",
    "sign": "if n < 0 then n > -magnitude else n < magnitude",
    "absolute": "abs(n) < magnitude",
    "small": "\n  let max_immediate = 4611686018427387903\n  let size = abs(n)\n  size <= max_immediate || size < magnitude",
}
# The original and replacement share neither a process nor any checked state.
PROBE = r'''import Compiler.Specialize (Num, Plus, Binary, Budget, NumberLimit, prepare, specialize)

let budget = Budget(512, 4096)

fn outcome(n) =
  match specialize(Num(n), [], budget) of
    Err(NumberLimit) => println("refused")
    Ok(a) => println(a.source)
    _ => exit(1)

fn repeat_check(n : Int, total : Int) : Int ! {IO} =
  if n == 0 then
    total
  else
    let term = Binary(Plus, Num(n), Num(-n))
    let Ok((_, count)) = prepare(term, [], budget) else exit(1)
    repeat_check(n - 1, total + count)

fn main() =
  let [arg] = args() else exit(2)
  let Some(n) = parse_int(arg) else exit(2)
  if n == 0 then
    let limit = 2 ^ 512
    outcome(-limit)
    outcome(limit)
    outcome(1 - limit)
    outcome(limit - 1)
    outcome(2 ^ 62)
    outcome(-(2 ^ 62))
    outcome(2 ^ 513)
    outcome(0)
  else
    let start = prim_mono_now()
    let result = repeat_check(n, 0)
    let elapsed = prim_mono_now() - start
    println("{result} {elapsed}")
'''


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def variants():
    text = SOURCE.read_text()
    pattern = r"(?m)^pub fn fits\(n : Int\) =[^\n]*(?:\n  [^\n]+)*"
    for name, guard in GUARDS.items():
        body = guard if guard.startswith("\n") else " " + guard
        candidate, count = re.subn(pattern, f"pub fn fits(n : Int) ={body}", text)
        if count != 1:
            raise ValueError("unexpected source shape")
        yield name, candidate


def search(driver, folder, env):
    path = folder / "Specialize.pr"
    cases = [*variants()]
    cases.append(("retry", dict(cases)["absolute"]))
    cases.append(("revert", cases[0][1]))
    rows = []
    path.write_text(cases[0][1])
    start = clock()
    with watch(driver, path, env, "--stats") as step:
        for i, (name, candidate) in enumerate(cases):
            if i:
                start = clock()
                replace_file(path, candidate)
            note = step()
            elapsed = clock() - start
            match = re.search(r"check watch (\w+) (\d+) ns", note)
            if not match and (name != "ill-typed" or "E1022" not in note):
                raise ValueError((name, note))
            verdict = match[1] if match else "rejected"
            expected = {"original": "cold", "ill-typed": "rejected", "retry": "answer"}
            if verdict != expected.get(name, "specialized"):
                raise ValueError((name, note))
            print(name, verdict, elapsed, flush=True)
            rows.append(dict(name=name, decision=verdict, digest=sha(path), watch_ns=elapsed,
                             check_ns=int(match[2]) if match else None))
    for row, (_, candidate) in zip(rows, cases, strict=True):
        start = clock()
        replace_file(path, candidate)
        result = subprocess.run([driver, "check", "--stats", path.name], cwd=folder, env=env,
                                capture_output=True, text=True, timeout=60)
        row["ordinary_ns"] = clock() - start
        if result.returncode != int(row["decision"] == "rejected"):
            raise ValueError((row, result.stderr))
    return rows


def qualify(reference, tmp, env, rows):
    module = tmp / "Compiler/Specialize.pr"
    module.parent.mkdir()
    probe = tmp / "Probe.pr"
    probe.write_text(PROBE)
    bound = 2**512
    def expected_output(n):
        if abs(n) >= bound:
            return "refused\n"
        literal = str(n) if n >= 0 else f"({n})"
        return f"pub fn residual(x : Int) : Int = {literal}\n\n"

    expected = "".join(map(expected_output, (-bound, bound, 1-bound, bound-1,
                                             2**62, -(2**62), 2**513, 0)))
    binaries = {}
    for (name, candidate), row in zip(variants(), rows):
        module.write_text(candidate)
        if sha(module) != row["digest"]:
            raise ValueError("candidate changed")
        check = subprocess.run([reference, "check", "--no-cache", module], cwd=tmp, env=env,
                               text=True, capture_output=True, timeout=90)
        if name == "ill-typed":
            if check.returncode != 1 or "E1022" not in check.stderr:
                raise ValueError(check)
            continue
        check.check_returncode()
        binary = tmp / name
        subprocess.run([reference, "build", probe, "-O2", "--backend-opt", "2", "-o", binary],
                       env=env, cwd=tmp, timeout=120, check=True)
        result = subprocess.check_output([binary, "0"], env=env, text=True, timeout=10)
        row["accepted"] = result == expected
        if row["accepted"] != (name not in ("inclusive", "unchecked")):
            raise ValueError((name, result, expected))
        binaries[name] = binary
        row["samples_ns"] = []
    by_name = {r["name"]: r for r in rows}
    for i in range(8):
        for name in (binaries if i % 2 else reversed(binaries)):
            value, elapsed = map(int, subprocess.check_output(
                [binaries[name], "2000"], env=env, timeout=30).split())
            if value != 6000:
                raise ValueError((name, value))
            if i:
                by_name[name]["samples_ns"].append(elapsed)
    for name in binaries:
        row = by_name[name]
        row["median_ns"] = median(row["samples_ns"])
        print(name, row["accepted"], row["median_ns"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    driver, reference = args.driver.resolve(), args.reference.resolve()
    with TemporaryDirectory() as d:
        root = Path(d)
        env = dict(PATH=os.environ["PATH"], HOME=d, NO_COLOR="1",
                   PRISM_CC=os.environ.get("PRISM_CC", "clang"))
        folder = root / "watch"
        folder.mkdir()
        results = search(driver, folder, env)
        qualify(reference, root, env, results)
        compiler = driver.with_name("compiler") if driver.read_bytes().startswith(b"#!") else driver
        args.report.write_text(json.dumps(dict(watcher=sha(compiler), reference=sha(reference),
                                              harness=sha(Path(__file__)), rows=results), indent=2) + "\n")
