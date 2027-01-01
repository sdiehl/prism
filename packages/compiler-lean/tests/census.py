"""Measure every public stdlib function independently, including its dependencies.

Run from the checkout with python3 census.py /absolute/path/to/prism OUT.
--reuse-core reuses a previous dump for extractor development only.
"""

import argparse
import collections
import concurrent.futures
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[3]
TIMEOUT = 300
PURE_ROOTS = 1212
PURE_WITH_ARGUMENTS = 1199


def load():
    index = json.loads((HERE / "index.json").read_text())
    paths = {m["dotted"]: m["path"] for m in index["modules"]}
    source = {}
    for name, path in paths.items():
        file = (
            ROOT / "lib/prelude.pr" if path == "prelude.pr" else ROOT / "lib/std" / path
        )
        source[name] = file.read_bytes()
    out = []
    for d in index["defs"]:
        span = d["span"]
        if span is None:
            kind = "instance"
        else:
            text = source[d["module"]]
            word = text[span["start"] : span["start"] + 6].split()[0].decode()
            public = text[: span["start"]].endswith(b"pub ") or word == "pub"
            if word == "pub":
                word = text[span["start"] : span["start"] + 12].split()[1].decode()
            kind = ("public " if public else "private ") + word
        out.append(
            dict(
                id=d["id"],
                module=d["module"],
                name=d["name"],
                ty=d["ty"],
                effects=d["effects"],
                kind=kind,
                prelude=d["module"] == "Base",
            )
        )
    return out


# Four functions need closed arguments: a rank-2 callback, portable closures, an inferred IO row.
MANUAL = {
    "Data.Ordered.with_ordering": "fn probe_with_ordering() = Q.with_ordering(\\(a : Int, b : Int) -> a - b, \\(_) -> 0)",
    "Teleport.seal": "fn probe_seal() = Q.seal(\\() -> 1)",
    "Teleport.teleport": "fn probe_teleport() = Q.teleport(\\() -> 1)",
    "Test.expect_equal": "fn probe_expect_equal() = Q.expect_equal(1, 1)",
}


def arity(ty):
    """Count parameters of the outermost arrow, after any forall prefix."""
    s = re.sub(r"^forall [^.]*\. ", "", ty)
    assert s.startswith("("), ty
    depth = count = 0
    for i, c in enumerate(s):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return 0 if s[1:i].strip() == "" else count + 1
        elif c == "," and depth == 1:
            count += 1


def split_top(s):
    """Split on commas outside brackets."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(s):
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            out.append(s[start:i].strip())
            start = i + 1
    return out + [s[start:].strip()] if s.strip() else []


def drop_brand(s):
    """The index prints the hidden third parameter of Map. Source types have two."""
    out, i = "", 0
    while (j := s.find("Map(", i)) >= 0:
        if j and (s[j - 1].isalnum() or s[j - 1] == "."):
            out, i = out + s[i : j + 4], j + 4
            continue
        depth, k = 1, j + 4
        while depth:
            depth += (s[k] in "([{") - (s[k] in ")]}")
            k += 1
        args = [drop_brand(a) for a in split_top(s[j + 4 : k - 1])]
        out, i = out + s[i:j] + "Map(" + ", ".join(args[:2]) + ")", k
    return out + s[i:]


def annotated(d, call):
    """A wrapper with the checked signature, needed where a constraint is not inferred."""
    ty = drop_brand(re.sub(r"^forall [^.]*\. ", "", d["ty"]))
    imports = set(re.findall(r"\b((?:[A-Z]\w*\.)+)([A-Z]\w*)", ty))
    ty = re.sub(r"\b(?:[A-Z]\w*\.)+([A-Z]\w*)", r"\1", ty)
    depth = 0
    for i, c in enumerate(ty):
        depth += (c in "([{") - (c in ")]}")
        if depth == 0:
            break
    params = ", ".join(f"x{n} : {t}" for n, t in enumerate(split_top(ty[1:i])))
    rest = ty[i + 1 :].split("->", 1)[1].strip()
    return f"fn probe_{d['name']}({params}) : {rest} = {call}", {
        (m[:-1], t) for m, t in imports
    }


def driver(module, defs, typed):
    imports = set()
    for d in defs:
        if d["id"] in typed:
            imports |= annotated(d, "")[1]
    lines = [] if module == "Base" else [f"import {module} as Q", ""]
    by_module = collections.defaultdict(list)
    for m, t in sorted(imports):
        by_module[m].append(t)
    lines = [f"import {m} ({', '.join(ts)})" for m, ts in by_module.items()] + lines
    dot = "" if module == "Base" else "Q."
    for d in defs:
        args = ", ".join(f"x{i}" for i in range(arity(d["ty"])))
        call = f"{dot}{d['name']}({args})"
        plain = f"fn probe_{d['name']}({args}) = {call}"
        lines.append(
            MANUAL.get(d["id"])
            or (annotated(d, call)[0] if d["id"] in typed else plain)
        )
        lines.append("")
    lines.append("fn main() = ()\n")
    return "\n".join(lines)


def eligible(d):
    """Keep the original cohort comparable, including quantified nullary functions."""
    ty = d["ty"].split(" given ")[0]
    return not ty.startswith("() ->") and not re.search(r" ! \{[A-Za-z][^{}]*\}$", ty)


def run_module(pair):
    module, defs = pair
    stem = CORE / ("Probe_" + module.replace(".", "_"))
    document = stem.with_suffix(".json")
    if not args.reuse_core:
        src = stem.with_suffix(".pr")
        src.write_text(
            driver(module, defs, {d["id"] for d in defs if " given " in d["ty"]})
        )
        with document.open("wb") as f:
            subprocess.run(
                [PRISM, "dump", "core", "--json", "--opt", "0", src],
                stdout=f,
                check=True,
                timeout=TIMEOUT,
            )
    selected = {d["id"]: eligible(d) for d in defs}
    run = subprocess.run(
        [HERE / "batch", document, OUT, *selected],
        check=True,
        text=True,
        stdout=subprocess.PIPE,
        timeout=TIMEOUT,
    )
    result = []
    for line in run.stdout.splitlines():
        name, status, detail = line.split("\t")
        result.append((name, selected.pop(name), status, detail))
    if selected:
        raise ValueError(selected)
    return result


def check(row):
    name, wanted, status, detail = row
    if status in ("bounded", "total"):
        p = subprocess.run(
            ["lean", OUT / f"{name}.lean"],
            cwd=ROOT / "models",
            timeout=TIMEOUT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if p.returncode or "sorry" in p.stdout:
            (OUT / f"{name}.log").write_text(p.stdout)
            status = "failed"
    elif status != "refused":
        raise ValueError(status)
    return name, wanted, status, detail


def summarize(groups, results):
    # The original measurement missed () after a forall prefix. Enforce the
    # floor on the stricter cohort as well as reporting comparable progress.
    nonempty = {d["id"] for ds in groups.values() for d in ds if arity(d["ty"])}
    counts = collections.Counter()
    for name, wanted, status, _ in results:
        if wanted and name in nonempty:
            counts[status] += 1
    print("taking arguments", sum(counts.values()), counts)
    if any(r[2] == "failed" for r in results):
        raise SystemExit("Lean rejected generated definitions, see lean/*.log")
    pure = {name: status for name, wanted, status, _ in results if wanted}
    missing = [name for name, status in pure.items() if status not in ("total", "bounded")]
    if missing:
        raise SystemExit("Untranslated pure roots: " + ", ".join(missing))
    if len(pure) < PURE_ROOTS or sum(counts.values()) < PURE_WITH_ARGUMENTS:
        raise SystemExit("pure cohort shrank, check the standard library and census filter")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prism", type=pathlib.Path)
    parser.add_argument("out", type=pathlib.Path)
    parser.add_argument("--reuse-core", action="store_true")
    args = parser.parse_args()
    PRISM = args.prism.resolve()
    HERE = args.out.resolve()
    CORE, OUT = HERE / "core", HERE / "lean"
    CORE.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(exist_ok=True)
    if not args.reuse_core:
        subprocess.run(
            [PRISM, "index", "--stdlib", "--no-source", "--out", HERE / "index.json"],
            check=True,
        )
    groups = collections.defaultdict(list)
    for d in load():
        if d["kind"] == "public fn" and not d["prelude"]:
            groups[d["module"]].append(d)
    subprocess.run(
        [
            PRISM,
            "build",
            pathlib.Path(__file__).resolve().with_name("Batch.pr"),
            "--backend-opt",
            "0",
            "-o",
            HERE / "batch",
        ],
        check=True,
    )
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        rows = [r for rs in pool.map(run_module, groups.items()) for r in rs]
        for filename, results in [
            ("extract.tsv", rows),
            ("results.tsv", pool.map(check, rows)),
        ]:
            results = list(results)
            with (HERE / filename).open("w") as f:
                for r in results:
                    print(*r, sep="\t", file=f)
            print(
                filename,
                len(results),
                collections.Counter(r[2] for r in results if r[1]),
                flush=True,
            )
    summarize(groups, results)
