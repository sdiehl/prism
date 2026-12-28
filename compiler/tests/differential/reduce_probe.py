"""Reduce a reproducible compiler disagreement with Test.Reduce.

Build tests/differential/ReduceProbe.pr as an executable first. Pass two
trusted JSON argv arrays with a literal {file} argument. Each observation
gets a fresh working directory and the same source and support files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import select
import shutil
import subprocess
from tempfile import TemporaryDirectory

CODE = re.compile(rb"\bE[0-9]{4}\b")
PROTOCOL_TIMEOUT = 15


def digest(data):
    return hashlib.sha256(data).hexdigest()


def command(raw):
    argv = json.loads(raw)
    if (not isinstance(argv, list) or not argv or not all(isinstance(a, str) for a in argv)
            or argv.count("{file}") != 1):
        raise argparse.ArgumentTypeError('expected an argv array containing "{file}"')
    tool = shutil.which(argv[0])
    if not tool:
        raise argparse.ArgumentTypeError(f"missing tool {argv[0]}")
    return [str(Path(tool).absolute()), *argv[1:]]


def observe(argv, name, data, support, timeout):
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        (root / name).write_bytes(data)
        for path, contents in support.items():
            (root / path).write_bytes(contents)
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
        env.update(HOME=str(root), TMPDIR=str(root), LC_ALL="C", TZ="UTC", PRISM_COMPILER_CACHE="0")
        try:
            p = subprocess.run([name if arg == "{file}" else arg for arg in argv],
                               stdin=subprocess.DEVNULL, cwd=root, capture_output=True,
                               timeout=timeout, env=env)
        except (OSError, subprocess.TimeoutExpired):
            return None
        if not 0 <= p.returncode < 126:
            return None
        out, err = [s.replace(os.fsencode(root), b"<work>") for s in (p.stdout, p.stderr)]
        codes = sorted(set(c.decode() for c in CODE.findall(err + out)))
        return dict(status=p.returncode, codes=codes, stdout=digest(out), stderr=digest(err),
                    preview=(err or out)[:400].decode(errors="replace"))


def signature(pair):
    a, b = pair
    if a is None or b is None:
        return None
    fields = [k for k in ("status", "stdout", "stderr") if a[k] != b[k]]
    if not fields:
        return []
    return [fields, [a["status"], a["codes"]], [b["status"], b["codes"]]]


def shrink(worker, size, budget, classify):
    with subprocess.Popen([worker], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, bufsize=1) as p:
        try:
            print(size, budget, sep="\n", file=p.stdin, flush=True)
            for _ in range(budget + 1):
                if not select.select([p.stdout], [], [], PROTOCOL_TIMEOUT)[0]:
                    raise TimeoutError("reducer protocol stalled")
                fields = p.stdout.readline().rstrip("\r\n").split(" ")
                if len(fields) < 2:
                    raise ValueError("reducer stopped before returning a witness")
                indices = [int(i) for i in fields[1].split(",")] if fields[1] else []
                if indices != sorted(set(indices)) or any(i < 0 or i >= size for i in indices):
                    raise ValueError("invalid source indices")
                if fields[0] == "try" and len(fields) == 2:
                    print(classify(indices), file=p.stdin, flush=True)
                elif fields[0] == "done" and len(fields) == 6:
                    if p.wait(timeout=PROTOCOL_TIMEOUT):
                        raise ValueError("reducer failed")
                    return dict(indices=indices, attempts=int(fields[2]), probes=int(fields[3]),
                                inconclusive=int(fields[4]), exhausted=fields[5] == "true")
                else:
                    raise ValueError("invalid reducer protocol")
            raise ValueError("probe budget exceeded")
        finally:
            if p.poll() is None:
                p.kill()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--left", type=command, required=True)
    parser.add_argument("--right", type=command, required=True)
    parser.add_argument("--support", action="append", type=Path, default=[])
    parser.add_argument("--budget", type=int, default=64)
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--imports", action="store_true", help="delete only import lines")
    args = parser.parse_args()
    name = args.source.name
    support = {f.name: f.read_bytes() for f in args.support}
    if (args.budget <= 0 or args.timeout <= 0 or len(support) != len(args.support)
            or len({name, "reduction.json", *support}) != len(support) + 2):
        parser.error("need positive limits and distinct filenames")
    original = args.source.read_bytes()
    lines = original.splitlines(keepends=True)
    units = [i for i, line in enumerate(lines) if not args.imports or line.startswith(b"import ")]
    fixed = set(range(len(lines))) - set(units)
    commands = [args.left, args.right]

    def materialize(ids):
        keep = fixed.union(units[i] for i in ids)
        return b"".join(line for i, line in enumerate(lines) if i in keep)

    def compare(source):
        return [observe(cmd, name, source, support, args.timeout) for cmd in commands]

    baseline = compare(original)
    wanted = signature(baseline)
    if not wanted or baseline != compare(original):
        raise SystemExit("no repeatable disagreement")

    def classify(ids):
        observed = signature(compare(materialize(ids)))
        if observed is None:
            return "unknown"
        return "keep" if observed == wanted else "drop"

    result = shrink(args.worker.resolve(strict=True), len(units), args.budget, classify)
    reduced = materialize(result["indices"])
    final = compare(reduced)
    if signature(final) != wanted or final != compare(reduced):
        raise SystemExit("replay failed")
    result.update(source=name, commands=commands, signature=wanted, baseline=baseline, final=final,
                  input_sha256=digest(original), output_sha256=digest(reduced), imports=args.imports,
                  support={k: digest(v) for k, v in support.items()}, timeout=args.timeout)
    args.output.mkdir(parents=True)
    for file, contents in {name: reduced, **support}.items():
        (args.output / file).write_bytes(contents)
    (args.output / "reduction.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(lines)} -> {len(reduced.splitlines())} lines, {result['probes']} probes")


if __name__ == "__main__":
    main()
