"""Compare collision-heavy module pairs before and after bounded Rust pruning."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from parity import RUST, invoke, observe
import structured

MAX_PRUNES = 6
REDUCTIONS = 24
HERE = Path(__file__).parent.resolve()


def blank(source, start):
    """Blank exactly one line, including all bytes of multibyte codepoints."""
    if not 0 <= start < len(source):
        return None
    lo = source.rfind(b"\n", 0, start) + 1
    hi = source.find(b"\n", start)
    if hi < 0:
        hi = len(source)
    if not source[lo:hi].strip():
        return None
    return source[:lo] + b" " * (hi - lo) + source[hi:]


def checked(args, cwd, data=b""):
    result = invoke(args, cwd, data)
    if result.returncode:
        raise RuntimeError(f"{args}: {result.stderr[-500:]!r}")
    return result.stdout


def rust_error(path):
    line = checked([structured.ORACLE, path, "--diagnostic"], path.parent).decode().strip()
    if line == "accepted":
        return None
    match = re.fullmatch(r"(\S+) at bytes (\d+)\.\.(\d+)", line)
    if match:
        return match[1], int(match[2]), int(match[3])
    if line.endswith(" outside entry"):
        return line.split()[0], None, None
    raise ValueError(line)


def prism_error(path):
    errors = json.loads(checked(worker("check-json", path), path.parent))
    if errors:
        problem = errors[0]
        span = problem["primary"]
        if span and Path(span["file"]) == path:
            return problem["code"], span["start"], span["end"]
        return problem["code"], None, None
    return None


def worker(mode, path):
    return [structured.BINARY, mode, "--lib", RUST / "lib", path]


def execute(path, reference):
    cwd = path.parent
    core = invoke(worker("core", path), cwd)
    if core.returncode:
        return "elaboration", core.stderr.decode()[-300:]
    hashes = checked([structured.ORACLE, path, "--compare-core"], cwd, core.stdout).splitlines()
    left, right = hashes
    bridge = RUST / "target/release/examples/core-native"
    checked([reference, path, "-o", cwd / "rust"], cwd)
    checked([bridge, cwd / "bridge"], cwd, core.stdout)
    if observe(cwd / "rust") != observe(cwd / "bridge"):
        return "execution", "different exit, stdout or stderr"
    if left != right:
        return "core", [left.decode(), right.decode()]
    return "matched", None


def disagreement(path, reference):
    expected, actual = rust_error(path), prism_error(path)
    if expected != actual:
        return "diagnostic", (expected, actual)
    if expected is None:
        return execute(path, reference)
    return "rejected", expected


def signature(verdict):
    kind, detail = verdict
    if kind == "diagnostic":
        return kind, tuple(d and d[0] for d in detail)
    return kind


def save(path, reference, seed, verdict, output):
    """Greedily delete lines while preserving the disagreement and both codes."""
    dest = output / f"{seed}-{verdict[0]}"
    dest.mkdir(exist_ok=True, parents=True)
    original = path.read_bytes()
    (dest / "original.pr").write_bytes(original)
    for file in (path, path.with_name("Lib.pr")):
        lines = file.read_bytes().splitlines(keepends=True)
        for i in reversed(range(min(len(lines), REDUCTIONS))):
            trial = lines[:i] + lines[i + 1:]
            if file == path and not any(line.startswith(b"fn main(") for line in trial):
                continue
            file.write_bytes(b"".join(trial))
            if signature(disagreement(path, reference)) == signature(verdict):
                lines = trial
            else:
                file.write_bytes(b"".join(lines))
        shutil.copyfile(file, dest / file.name)
    (dest / "verdict.json").write_text(json.dumps(disagreement(path, reference)) + "\n")


def trial(reference, seed, pair, output, stats):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Main.pr"
        path.with_name("Lib.pr").write_text(pair[0])
        source = pair[1].encode()
        for attempt in range(MAX_PRUNES + 1):
            path.write_bytes(source)
            verdict = disagreement(path, reference)
            kind, detail = verdict
            stats["raw" if not attempt else "pruned"] += 1
            if kind == "matched":
                stats[kind] += 1
                return
            if kind != "rejected":
                print(seed, kind, detail, flush=True)
                stats[kind] += 1
                save(path, reference, seed, verdict, output)
                return
            stats[detail[0]] += 1
            if detail[1] is None or attempt == MAX_PRUNES:
                break
            source = blank(source, detail[1])
            if not source or b"fn main(" not in source:
                break
        stats["discarded"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--count", type=int, default=48)
    parser.add_argument("--frontend", type=Path, default=structured.BINARY)
    parser.add_argument("--oracle", type=Path)
    parser.add_argument("--output", type=Path, default=structured.ROOT / "target/module-regressions")
    args = parser.parse_args()
    if args.count < 1 or args.seed < 0:
        parser.error("expected positive count and nonnegative seed")
    reference = args.reference.resolve(strict=True)
    structured.BINARY = args.frontend.resolve(strict=True)
    if args.oracle:
        structured.ORACLE = args.oracle.resolve(strict=True)
    else:
        structured.build_oracle()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        program = folder / "GenerateModules.pr"
        shutil.copyfile(HERE / program.name, program)
        checked([reference, program, "-o", folder / "generate"], folder)
        pairs = checked([folder / "generate", str(args.seed), str(args.count)], folder).splitlines()
    if len(pairs) != args.count:
        raise ValueError("wrong number of generated programs")
    stats = Counter()
    for seed, pair in enumerate(pairs, args.seed):
        trial(reference, seed, json.loads(pair), args.output, stats)
    print(dict(stats))
    return int(not stats["matched"] or stats["matched"] + stats["discarded"] != args.count)


if __name__ == "__main__":
    raise SystemExit(main())
