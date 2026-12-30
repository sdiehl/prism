"""Replay compiler/benches/bootstrap_sites.py probes against specialized Prism."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from projection import PACKAGE, observe

KINDS = ("alloc", "alloc_closure", "reuse_alloc")


def project(sites, counts):
    """Pair raw probes positionally, retaining zero-count sites."""
    for site, line in zip(sites, counts, strict=True):
        calls, hits = map(int, line.split())
        tag = KINDS.index(site["kind"])
        words = site["words"]
        if (not 0 <= hits <= calls or (tag != 2 and hits)
                or type(words) is not int or words < 0):
            raise ValueError((site, line))
        yield tag, words, calls, hits, (words + 3) * 8 * (calls - hits)


def report_rows(report):
    """Summarized sites carry their own counts, sorted by allocation frequency."""
    if report.get("format") != "prism-bootstrap-sites-v1":
        raise ValueError("expected a bootstrap site report")
    sites = report["sites"]
    counts = (f"{row['calls']} {row['reused']}" for row in sites)
    projected = list(project(sites, counts))
    for site, (tag, _, calls, hits, _) in zip(sites, projected, strict=True):
        if site["fresh"] != calls - hits or site["misses"] != (calls - hits if tag == 2 else 0):
            raise ValueError("inconsistent reuse report")
    for field in ("fresh", "reused", "misses"):
        if sum(s[field] for s in sites) != report["totals"][field]:
            raise ValueError(f"inconsistent {field} total")
    return projected


def replay(prism, work, rows, rounds):
    if not rows:
        raise ValueError("no sites")
    source = work / "src"
    shutil.copytree(PACKAGE / "src", source)
    profile = PACKAGE.parent / "compiler-profile/src/Compiler/Profile.pr"
    shutil.copy(profile, source / "Compiler")
    for name in ("Spines", "Allocation"):
        shutil.copy(PACKAGE / f"examples/{name}.pr", source)
    shutil.copy(PACKAGE / "tests/workload/Replay.pr.in", source / "Replay.pr")
    feed = work / "sites.txt"
    feed.write_text("\n".join(" ".join(map(str, row)) for row in reversed(rows)))
    producer = work / "producer"
    binary = work / "run"
    flags = ["--backend", "llvm", "-O2", "--backend-opt", "2"]
    subprocess.run([prism, "build", source / "Spines.pr", *flags, "-o", producer], check=True)
    start = perf_counter_ns()
    code = observe(producer, "allocation")
    if not code or b"24 +" not in code or b"v1 - v2" not in code:
        raise ValueError("missing static layout or dynamic reuse decision")
    generated = source / "Generated.pr"
    generated.write_bytes(code)
    subprocess.run([prism, "check", generated], check=True)
    subprocess.run([prism, "build", source / "Replay.pr", *flags, "-o", binary], check=True)
    setup = perf_counter_ns() - start
    output = observe(binary, feed, str(rounds + 1), timeout=180)
    data = [list(map(int, line.split())) for line in output.splitlines()]
    total = sum(row[-1] for row in rows)
    if len(data) != rounds + 1 or any(len(r) != 4 or r[0] != total for r in data):
        raise ValueError("lost or changed site")
    samples = {k: [r[i] for r in data[1:]] for i, k in
               enumerate(["interpreter", "specialized", "handwritten"], 1)}
    return dict(sites=len(rows), fresh_bytes=total, source_bytes=len(code),
                source_sha256=hashlib.sha256(code).hexdigest(),
                projection_sha256=hashlib.sha256(feed.read_bytes()).hexdigest(),
                generator_check_and_harness_build_ns=setup, samples_ns=samples,
                median_ns={k: median(v) for k, v in samples.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    parser.add_argument("sites", type=Path, help="bootstrap site report or raw ordered metadata")
    parser.add_argument("counts", type=Path, nargs="?", help="raw calls and hits per site")
    parser.add_argument("--rounds", type=int, default=7)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("at least one sample required")
    metadata = json.loads(args.sites.read_bytes())
    if args.counts:
        rows = list(project(metadata, args.counts.read_text().splitlines()))
    else:
        rows = report_rows(metadata)
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(args.prism.resolve(), Path(tmp), rows, args.rounds)
    result.update(compiler=subprocess.check_output([args.prism, "--version"], text=True).strip(),
                  sites_sha256=hashlib.sha256(args.sites.read_bytes()).hexdigest(),
                  counts_sha256=hashlib.sha256(args.counts.read_bytes()).hexdigest() if args.counts else None)
    print(json.dumps(result, indent=2))
