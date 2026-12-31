"""Count actual function entries alongside allocation sites on frozen LLVM."""

import argparse
from collections import Counter
import re
from pathlib import Path
import json
import subprocess
import sys

BENCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BENCH))
import bootstrap_sites as probes

sys.path.insert(0, str(BENCH.parent / "tests"))
import project_offline as graph

APPEND = "prismfn_DataZdListZdappend"
HEADER_WORDS = 3
WORD_BYTES = 8
CONS_FIELDS = 2


def measure(ir, image, work):
    sites = probes.instrument(ir, work / "cells.ll")
    entries = []
    callers = set()
    tokens = []
    owner = None
    with (work / "cells.ll").open() as src, (work / "observed.ll").open("w") as out:
        for line in src:
            out.write(line)
            if match := probes.FUNCTION.match(line):
                owner = match[1]
            elif owner and line.strip() == "entry:" and owner.startswith("prismfn_"):
                out.write(
                    f"  call void @{probes.PROBE}(i64 {len(sites)+len(entries)}, i64 0)\n"
                )
                entries.append(owner)
            elif owner == APPEND and (
                token := re.match(
                    r"  (%\w+) = call i64 @prism_reuse_token\(i64 %arg0\)", line
                )
            ):
                tokens.append(token[1])
                out.write(f"  call void @observe_append(i64 {token[1]}, i64 %arg1)\n")
            elif f"call i64 @{APPEND}(" in line and owner != APPEND:
                callers.add(owner)
        out.write("declare void @observe_append(i64, i64)\n")
    if entries.count(APPEND) != 1 or len(tokens) != 1:
        raise ValueError("expected one append entry")
    subprocess.run(
        [
            "clang",
            "-O0",
            "-Wno-override-module",
            "observed.ll",
            BENCH / "allocation_probe.c",
            Path(__file__).with_name("append_probe.c"),
            f"-DSITE_COUNT={len(sites)+len(entries)}",
            image / "runtime/libprism_rt.a",
            image / "runtime/libprism_libm.a",
            "-lm",
            "-pthread",
            "-o",
            "observed",
        ],
        cwd=work,
        check=True,
    )
    (work / "sites.json").write_text(json.dumps([sites, entries, sorted(callers)]))


def summarize(work):
    ir = work / "frontend.ll"
    for name in ("plain.ll", "observed.out"):
        if probes.digest(work / name) != probes.digest(ir):
            raise ValueError("replay changed emitted LLVM")
    log = (work / "plain.log").read_text()
    if log != (work / "observed.log").read_text() or "prism: 0 cells leaked" not in log:
        raise ValueError("replay changed runtime counters or leaked")
    sites, entries, callers = json.loads((work / "sites.json").read_bytes())
    rows = (work / "sites.tsv").read_text().splitlines()
    calls = {}
    for owner, row in zip(entries, rows[len(sites) :], strict=True):
        count, hits = map(int, row.split())
        if hits or count < 0 or owner in calls:
            raise ValueError("invalid function entry count")
        calls[owner] = count
    totals = probes.summarize(sites, rows[: len(sites)], log)
    parents = probes.owners(ir)
    volume = Counter()
    for site in sites:
        fn = site["function"]
        volume[parents.get(fn, fn)] += (
            site["fresh"] * (HEADER_WORDS + site["words"]) * WORD_BYTES
        )
    cons, empty, fresh_empty = map(int, (work / "append.tsv").read_text().split())
    selected = [s for s in sites if s["function"] == APPEND]
    if (
        len(selected) != 1
        or selected[0]["kind"] != "reuse_alloc"
        or selected[0]["words"] != CONS_FIELDS
        or selected[0]["calls"] != cons
    ):
        raise ValueError("append allocation layout changed")
    if (
        not 0 <= fresh_empty <= empty <= cons <= calls[APPEND]
        or fresh_empty > selected[0]["fresh"]
    ):
        raise ValueError("invalid append probe")
    metrics = {"bytes": +volume, "calls": +Counter(calls)}
    (work / "metrics.json").write_text(json.dumps(metrics))
    ranks = {}
    for metric, counts in metrics.items():
        ranked = json.loads(
            subprocess.check_output(
                [work / "rank", "rank", work / "metrics.json", metric], cwd=work
            )
        )
        if {r["phase"]: r["amount"] for r in ranked} != counts or [
            r["amount"] for r in ranked
        ] != sorted(counts.values(), reverse=True):
            raise ValueError("inconsistent rank")
        ranks[metric] = {
            "leaders": ranked[:12],
            "append_rank": next(
                i for i, r in enumerate(ranked, 1) if r["phase"] == APPEND
            ),
            "append": counts[APPEND],
        }
    names = work / "callers.txt"
    names.write_text("".join(name + "\n" for name in callers))
    return dict(
        llvm=probes.digest(ir),
        runtime=log.splitlines(),
        cells=totals,
        rankings=ranks,
        cons=cons,
        empty_right=empty,
        fresh_empty=fresh_empty,
        empty_right_bytes=fresh_empty * (HEADER_WORDS + CONS_FIELDS) * WORD_BYTES,
        attributed_bytes=sum(volume.values()),
        callers=dict(
            count=len(callers),
            sha256=probes.digest(names),
            named=[c for c in callers if c.startswith("prismfn_")],
        ),
    )


def profile(bundle, root, image, work):
    manifest = graph.load(bundle, root)
    graph.compare(manifest["library"], graph.files(image / "lib"), "installed library")
    work.mkdir()
    packed, project = work / "packed", work / "project"
    graph.unpack(bundle / "payload/graph.tar", packed)
    prism = image / "bin/prism"
    env = dict(PATH=graph.tool_path(), HOME=str(work), **graph.ENV)

    def run(*args, cwd):
        return subprocess.check_output(
            [prism, *args], cwd=cwd, env=env, text=True, timeout=900
        )

    graph.restore(run, packed, "Main.pr", project)
    run(
        "build",
        "src/Main.pr",
        "--save-temps",
        "--opt",
        "2",
        "--backend-opt",
        "0",
        "-o",
        work / "frontend",
        cwd=project,
    )
    if probes.digest(work / "frontend") != probes.digest(image / "bin/frontend"):
        raise ValueError("frontend did not reproduce")
    measure(work / "frontend.ll", image, work)
    for binary, output, log in [
        ("frontend", "plain.ll", "plain.log"),
        ("observed", "observed.out", "observed.log"),
    ]:
        with (work / output).open("wb") as out, (work / log).open("wb") as err:
            subprocess.run(
                [
                    work / binary,
                    "machine",
                    "--opt",
                    "2",
                    "--lib",
                    image / "lib",
                    "src/Main.pr",
                ],
                cwd=project,
                stdout=out,
                stderr=err,
                check=True,
                timeout=900,
                env=dict(
                    env,
                    PRISM_CHECK_LEAKS="1",
                    PRISM_ALLOC_STATS="1",
                    PRISM_RC_STATS="1",
                    PRISM_REUSE_STATS="1",
                ),
            )
    for name in ("sites.tsv", "append.tsv"):
        (project / name).rename(work / name)
    run(
        "build",
        "packages/compiler-profile/src/Main.pr",
        "--backend-opt",
        "0",
        "-o",
        work / "rank",
        cwd=BENCH.parents[1],
    )
    result = summarize(work)
    result.update(
        build=root,
        generation=manifest["generations"]["Main.pr"]["root"],
        library=manifest["library"]["std/Data/List.pr"],
        frontend=probes.digest(work / "frontend"),
    )
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("root")
    parser.add_argument("image", type=Path)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    profile(a.bundle.resolve(), a.root, a.image.resolve(), a.output.resolve())
