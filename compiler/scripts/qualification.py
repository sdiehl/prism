"""Replay a matrix predicate through the qualification worker. Only execute trusted fixtures."""
import argparse
from copy import copy
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

from native_matrix import PACKAGE, PRISM, digest, environment, observe


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"))


def signature(value):
    if "status" in value:
        return ["execution", value["status"], value.get("stderr", "") if value["status"] else ""]
    if value.get("kind") == "signal":
        return ["signal", value["signal"]]
    if value.get("kind") == "refusal":
        # E7405 covers many unrelated refusals. Pin the definition and both rows.
        diagnostic = value["diagnostic"].split(value["code"] + "]")[-1].strip()
        return ["refusal", value["code"], diagnostic]
    return [value.get("kind", "inconclusive")]


def difference(left, right):
    if left == right:
        return None if "status" in left else "blocked"
    types = [signature(left), signature(right)]
    if any(t[0] not in ("execution", "refusal", "signal") for t in types):
        return "blocked"
    for field in ("status", "events", "stdout", "stderr", "files"):
        a, b = left.get(field), right.get(field)
        if a != b:
            if field in ("events", "stdout", "stderr") and None not in (a, b):
                pairs = zip(bytes.fromhex(a), bytes.fromhex(b))
                index = next((i for i, (x, y) in enumerate(pairs) if x != y), min(len(a), len(b)) // 2)
                return [types, field, index, a[index*2:index*2+2], b[index*2:index*2+2]]
            return [types, field, a, b]
    return [types, "diagnostic"] if types[0] != types[1] else "blocked"


def tools(args):
    binaries = [args.reference, args.observer, args.host]
    binaries.extend(p for p in (args.host.parent / "compiler", args.host.parent / "frontend") if p.is_file())
    return {str(p): digest(p.read_bytes()) for p in binaries}


def graph(sources):
    return {k: {"sha256": digest(v.encode()), "imports": re.findall(r"^import +([\w.]+)", v, re.M)}
            for k, v in sources.items()}


def compare(args, sources, keys):
    with TemporaryDirectory() as tmp:
        for name, text in sources.items():
            if Path(name).is_absolute() or ".." in Path(name).parts or not name.endswith(".pr"):
                raise ValueError("unsafe source path")
            file = Path(tmp) / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(text)
        path = Path(tmp) / args.entry
        imports = sorted(sources.keys() - {args.entry})
        results = [{"status": 0} if k == "accept" else observe(args, path, k, imports) for k in keys]
        return difference(*results), results


def segments(text, stage):
    if stage == "modules":
        return re.split(r"(?m)(?=^import |^(?:pub )?(?:fn|type|effect|let) )", text)
    if stage == "declarations":
        return re.split(r"(?m)(?=^(?:pub )?(?:fn|type|effect|let|instance|class) )", text)
    if stage == "expressions":
        return text.splitlines(keepends=True)
    return re.findall(r'--[^\n]*|"(?:[^"\\]|\\.)*"|\w+|\s+|.', text)


def phase(args, record, name, stage, budget, save):
    sources = record["reduced"]
    parts = list(filter(None, segments(sources[name], stage)))
    selectable = [i for i, part in enumerate(parts) if stage != "modules" or part.startswith("import ")]
    if stage == "modules" and selectable:
        # First try dropping direct imports already brought in by another root.
        transitive = set()
        redundant = []
        for i in selectable:
            module = parts[i].split()[1]
            if module in transitive:
                redundant.append(i)
            file = PRISM / "lib/std" / (module.replace(".", "/") + ".pr")
            if file.is_file():
                transitive.update(graph({"lib": file.read_text()})["lib"]["imports"])
        if redundant:
            selectable = redundant
    if not selectable and not save:
        return
    worker = args.output / "qualify"
    corpus = args.output / "regressions"
    reason = digest(encode([record["keys"], record["difference"]]).encode())
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "parts.json"
        file.write_text(encode(selectable))
        cmd = [worker, file, str(budget), reason, corpus]
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as p:
            for line in p.stdout:
                op, kept, *rest = json.loads(line)
                removed = set(selectable) - set(kept)
                candidate = dict(sources)
                candidate[name] = "".join(part for i, part in enumerate(parts) if i not in removed)
                if op == "verified":
                    path, attempts, probes, unknown = rest
                    record["history"].append(dict(file=name, stage=stage, path=path, attempts=attempts,
                                                  probes=probes, blocked=unknown))
                    record["remaining"] -= attempts
                    record["reduced"] = candidate
                    record["witness"] = observations
                    record["graph"] = graph(candidate)
                    record["seconds"] = round(time.monotonic() - args.start, 3)
                    print(encode(record) if save else "", file=p.stdin, flush=True)
                    if save:
                        key = p.stdout.readline().strip()
                        if not re.fullmatch("[0-9a-f]{64}", key):
                            raise ValueError("missing or invalid corpus receipt")
                        print("Replay case", corpus / (key + ".case"), flush=True)
                    break
                if op != "probe":
                    raise ValueError(op)
                diff, observations = compare(args, candidate, record["keys"])
                verdict = reason if diff == record["difference"] else "blocked" if diff == "blocked" else "agree"
                print(verdict, file=p.stdin, flush=True)
            if p.wait():
                raise ValueError("qualification worker could not reproduce the original relation")


def qualify(args, path, imports, keys, observations):
    args = copy(args)
    args.start = time.monotonic()
    args.entry = path.name
    args.ir_levels = ()
    sources = {n: (path.parent / n).read_text() for n in (path.name, *imports)}
    original = [observations[k] for k in keys]
    diff = difference(*original)
    record = dict(entry=path.name, original=sources, reduced=sources, original_graph=graph(sources),
                  keys=keys, observations=observations, difference=diff, history=[], tools=tools(args),
                  budget=args.budget, remaining=args.budget, stdin="", passes="default", backend_opt=0,
                  env=environment("<temporary>"))
    dest = args.output / "failures"
    dest.mkdir(exist_ok=True)
    receipt = dest / (digest(encode(record).encode()) + ".json")
    receipt.write_text(encode(record))
    if diff in (None, "blocked"):
        return
    print("Reducing", path.name, keys, flush=True)
    for stage in ("modules", "declarations", "expressions", "tokens"):
        for name in sources:
            if record["remaining"] <= 0:
                break
            phase(args, record, name, stage, min(record["remaining"], max(1, args.budget // 4)), False)
    phase(args, record, path.name, "declarations", 0, True)
    receipt.write_text(encode(record))


def compile_worker(args):
    subprocess.run([args.reference, PACKAGE / "src/Qualify.pr", "-o", args.output / "qualify"],
                   env=dict(environment(str(args.output)), PRISM_EFFECT_ROUTE="cells"), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("file", type=Path)
    parser.add_argument("--budget", type=int, default=12)
    parser.add_argument("--imports", nargs="*", default=[])
    parser.add_argument("--keys", nargs=2, default=["interp-0", "rust-2"])
    parser.add_argument("--repair", action="store_true")
    args = parser.parse_args()
    args.output = args.output.absolute()
    args.reference = args.reference.absolute()
    args.host = args.host.absolute()
    args.output.mkdir(exist_ok=True, parents=True)
    args.observer = args.output / "observe"
    args.ir_levels = ()
    if not args.observer.exists() or args.repair:
        subprocess.run([args.reference, PACKAGE / "tools/Observe.pr", "-o", args.observer], check=True)
    if args.budget < 0:
        parser.error("budget must be nonnegative")
    if args.file.suffix == ".case":
        compile_worker(args)
        verified = subprocess.check_output([args.output / "qualify", args.file, args.file.stem])
        schema, mode, reason, text = json.loads(args.file.read_text())
        if verified != text.encode():
            raise SystemExit("unverified case payload")
        row = json.loads(verified)
        if (schema, mode) != ("prism-regression-1", "optimizer") or reason != digest(encode([row["keys"], row["difference"]]).encode()):
            raise SystemExit("invalid case")
        args.entry = row["entry"]
        if row["entry"] not in row["reduced"] or graph(row["original"]) != row["original_graph"]:
            raise SystemExit("invalid input graph")
        if graph(row["reduced"]) != row["graph"]:
            raise SystemExit("source changed")
        if not args.repair and row["env"] != environment("<temporary>"):
            raise SystemExit("replay environment changed")
        if not args.repair and sorted(row["tools"].values()) != sorted(tools(args).values()):
            raise SystemExit("toolchain changed, use --repair to verify agreement")
        diff, values = compare(args, row["reduced"], row["keys"])
        if args.repair:
            if diff is not None or any(v.get("status") != 0 for v in values):
                raise SystemExit(f"not repaired: {values}")
        elif diff != row["difference"]:
            raise SystemExit(f"changed failure: {values}")
        print("fixed" if args.repair else "reproduced")
    else:
        compile_worker(args)
        obs = {k: {"status": 0} if k == "accept" else observe(args, args.file, k, args.imports)
               for k in args.keys}
        print(obs, flush=True)
        if difference(*(obs[k] for k in args.keys)) in (None, "blocked"):
            raise SystemExit("no reproducible disagreement")
        qualify(args, args.file, args.imports, args.keys, obs)


if __name__ == "__main__":
    main()
