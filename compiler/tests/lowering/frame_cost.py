"""Compare verified machine sites and actual allocations on closed workloads."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from aliases import batch, cases
from census import census

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from resumptions import cases as resume_cases


class TraceMismatch(ValueError):
    pass


class FrontendRefusal(ValueError):
    pass


def run(cmd, cwd, **extra):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=90,
                       env=dict(os.environ, **extra), stdin=subprocess.DEVNULL)
    if p.returncode and len(cmd) > 1 and cmd[1] in ("machine-save", "machine-save-general"):
        diagnostic = p.stderr.decode(errors="replace").splitlines()
        if diagnostic and diagnostic[0] == "Input.pr: inconsistent local callback type":
            raise FrontendRefusal(diagnostic[0])
    if p.returncode:
        raise ValueError(f"{cmd}: {p.returncode} {p.stderr[-500:]!r}")
    return p


def sample(front, image, cwd, level, general, expected):
    mode = "machine-save-general" if general else "machine-save"
    result = run([front, mode, "--opt", str(level), "--lib", image / "lib", "Input.pr"],
                 cwd, PRISM_CHECK_LEAKS="1")
    if result.stderr != b"prism: 0 cells leaked\n":
        raise ValueError(result.stderr[-300:])
    core, lowered, llvm = result.stdout.split(b"\n", 2)
    (cwd / "case.ll").write_bytes(llvm)
    rt = image / "runtime"
    run(["clang", "-O0", "-Wno-override-module", "case.ll", rt / "libprism_rt.a",
         rt / "libprism_libm.a", "-lm", "-pthread", "-o", "program"], cwd)
    p = run(["./program"], cwd, PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1")
    match = re.fullmatch(rb"prism: (\d+) cells allocated\nprism: (\d+) cell bytes allocated\n"
                         rb"prism: 0 cells leaked\n", p.stderr)
    if not match:
        raise ValueError((mode, level, expected, p.stdout, p.stderr))
    if p.stdout != expected:
        raise TraceMismatch((mode, level, expected, p.stdout))
    return core, lowered, dict(sites=census(json.loads(lowered)), cells=int(match[1]),
                               bytes=int(match[2]))


def workloads():
    # Keep the original workload reproducible on pre-alias compilers.
    yield "Aliases", *batch(cases(include_aliases=False))
    for name, trace in [("Cell", b"42\n"), ("Cleanup", b"0\n"),
                        ("CallOrder", b"arg\nmake\napply\n3\n"), ("Boxed", b"42\n"),
                        ("IdleHandler", b"5\n"), ("Hidden", b"40\n2\n41\n42\n7\n9\n")]:
        yield name, (ROOT / "fixtures/core" / (name + ".pr")).read_text(), trace
    for name, trace in [("DeepFresh", b"100000\n"), ("DeepMap", b"10000\n")]:
        yield name, (ROOT / "tests/lowering/cases" / (name + ".pr")).read_text(), trace
    yield "NamedTail", (ROOT / "tests/lowering/cases/NamedTail.pr").read_text(), b"5\n"
    yield "WalkReplay", (ROOT / "tests/lowering/cases/WalkReplay.pr").read_text(), b"296\n296\n0\n0\n"
    yield "Choice", (ROOT / "fixtures/core/Choice.pr").read_text(), b"42\n"
    branches = ROOT / "tests/lowering/cases/ResumeBranches.pr"
    yield "ResumeBranches", branches.read_text(), b"cleanup\n21\ncleanup\n41\n"
    yield "Reader", (ROOT / "fixtures/core/Reader.pr").read_text(), b"42\n"
    for name, trace in [("StateReplay", b"7\n9\n8\n98\n"), ("UnwindOrder", b"49\n119\n"),
                        ("ThreadState", b"43\n42\n"), ("ThreadReader", b"3\n5\n"),
                        ("ThreadEscape", b"5\n9\n"), ("ThreadFallback", b"32\nfinished\n10\n")]:
        yield name, (ROOT / "tests/lowering/cases" / (name + ".pr")).read_text(), trace
    for name, trace in [("OffsetReplay", b"28\n8\n13\n"),
                        ("OffsetFallback", b"sample\n" * 4 + b"38\n")]:
        yield name, (ROOT / "tests/lowering/cases" / (name + ".pr")).read_text(), trace
    yield from resume_cases()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("before", "after", "image"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--levels", default="0,1,2")
    parser.add_argument("--only", nargs="+")
    parser.add_argument("--check-costs", action="store_true",
                        help="require unchanged general costs and no fast allocation increases")
    parser.add_argument("--require", choices=("frames", "indirect", "transfers"), default="frames")
    args = parser.parse_args()
    fired = 0
    pending = set(args.only or [])
    for name, src, trace in workloads():
        if args.only and name not in pending:
            continue
        for level in map(int, args.levels.split(",")):
            for general in (False, True):
                with TemporaryDirectory() as tmp:
                    cwd = Path(tmp)
                    (cwd / "Input.pr").write_text(src)
                    a, b = [sample(f.resolve(), args.image.resolve(), cwd, level, general, trace)
                            for f in (args.before, args.after)]
                if a[0] != b[0] or (general and a[1] != b[1]):
                    raise ValueError(f"Core or general route drift in {name}")
                if args.check_costs:
                    for metric in ("cells", "bytes"):
                        old, new = a[2][metric], b[2][metric]
                        if new > old or (general and new != old):
                            raise ValueError(f"{name} O{level} general={general} {metric}: {old} -> {new}")
                delta = sum(a[2]["sites"][k] - b[2]["sites"][k]
                            for k in ("$lower.bind", "$lower.install"))
                calls = a[2]["sites"]["indirect"] - b[2]["sites"]["indirect"]
                transfers = a[2]["sites"]["$lower.transfer"] - b[2]["sites"]["$lower.transfer"]
                reductions = dict(frames=delta, indirect=calls, transfers=transfers)
                fired += max(0, reductions[args.require])
                print(json.dumps(dict(case=name, level=level, general=general, removed=delta,
                                      indirect_removed=calls, transfers_removed=transfers,
                                      before=a[2], after=b[2])), flush=True)
        pending.discard(name)
        if args.only and not pending:
            break
    if pending:
        raise ValueError(f"unknown workloads: {sorted(pending)}")
    if not fired:
        raise ValueError(f"no reduction observed for {args.require}")


if __name__ == "__main__":
    main()
