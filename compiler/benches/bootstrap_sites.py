"""Attribute direct product and closure allocations in a frozen bootstrap.

Use --phase machine --level 2 on an installed bootstrap stage to count
allocation sites and RC guard visits by owner. Use --phase frontend or
--phase emit on a native-bootstrap stage with flattened sources. The default replays the installed driver.

Pass --runtime-src /path/to/prism/runtime to track peak live cells as well.
Probes live only in the temporary build. The measured driver must emit
the frozen outputs, with identical runtime counters and no leaked cells.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
import platform
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from frozen_stage import check_ancestors, copy_inputs, seat
from rebuild import tree_digest

FUNCTION = re.compile(r"define .*?@([^ (]+)\(")
ALLOC = re.compile(r"call ptr @prism_(alloc_closure|alloc|reuse_alloc)\((?:i64 ([^,]+), )?i64 (\d+)\)")
PROBE = "prism_observe_cell"


def owners(source):
    """Follow allocation sites back through lifted closures, including dense tags."""
    allocated, labels = {}, {}
    pending = None
    with source.open() as stream:
        for line in stream:
            if m := FUNCTION.match(line):
                function = m[1]
            if "call ptr @prism_alloc_closure(" in line:
                pending = function
            elif pending and (m := re.match(r"  store i64 (\d+),", line)):
                allocated[m[1]] = pending
                pending = None
            elif m := re.match(r"\s+i64 (\d+), label %closure\.(\d+)\s*$", line):
                tag, symbol = m.groups()
                labels[tag] = "prismlam_" + symbol
    parents = {symbol: allocated[tag] for tag, symbol in labels.items() if tag in allocated}
    for symbol in parents:
        seen = set()
        owner = symbol
        while owner in parents:
            if owner in seen:
                raise ValueError("cyclic closure ownership")
            seen.add(owner)
            owner = parents[owner]
        parents[symbol] = owner
    return parents


def instrument(source, dest, trace_rc=False):
    sites = []
    with source.open() as src, dest.open("w") as out:
        owner = None
        for line in src:
            if m := FUNCTION.match(line):
                owner = m[1]
                ordinal = 0
            if m := ALLOC.search(line):
                if not owner:
                    raise ValueError("allocation outside a definition")
                kind, token, words = m.groups()
                if (kind == "reuse_alloc") != (token is not None):
                    raise ValueError(f"invalid {kind} arguments")
                out.write(f"  call void @{PROBE}(i64 {len(sites)}, i64 {token or 0})\n")
                sites.append(dict(function=owner, ordinal=ordinal, kind=kind, words=int(words)))
                ordinal += 1
            elif trace_rc and re.search(r"call void @prism_rc_(inc|dec)\.word\(", line):
                # Guard visits include immediate words. The runtime reports the
                # smaller count that actually crossed the guard separately.
                out.write(f"  call void @{PROBE}(i64 {len(sites)}, i64 0)\n")
                sites.append(dict(function=owner, kind="rc_guard"))
            elif "call ptr @prism_" in line and "alloc" in line:
                raise ValueError(f"unknown allocator signature {line}")
            out.write(line)
            if line.startswith("}"):
                owner = None
        out.write(f"declare void @{PROBE}(i64, i64)\n")
    if not sites:
        raise ValueError("no allocation sites")
    return sites


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def peak_objects(root, folder, cc):
    """Override just the archive members that increment the live count."""
    if root is None:
        return []
    objects = []
    increment = "prism_live_cells++;"
    for source in sorted(root.glob("prism_*.c")):
        text = source.read_text()
        if increment not in text:
            continue
        copy = folder / source.name
        copy.write_text("extern void observe_peak(long);\n" +
                        text.replace(increment, increment + " observe_peak(prism_live_cells);"))
        obj = copy.with_suffix(".o")
        subprocess.run([cc, "-O2", "-ffp-contract=off", "-I", root, "-c", copy, "-o", obj],
                       check=True)
        objects.append(obj)
    if not objects:
        raise ValueError("no live cell counters in runtime")
    return objects


def summarize(sites, rows, counters):
    for site, row in zip(sites, rows, strict=True):
        calls, hits = map(int, row.split())
        attempted = site["kind"] == "reuse_alloc"
        if not 0 <= hits <= calls or (hits and not attempted):
            raise ValueError("inconsistent allocation probe")
        site.update(calls=calls, fresh=calls-hits, reused=hits,
                    misses=calls-hits if attempted else 0)
    sites.sort(key=lambda s: -s["fresh"])
    totals = {key: sum(s[key] for s in sites) for key in ("fresh", "reused", "misses")}
    for key, label in (("fresh", "allocated"), ("reused", "reused")):
        count, = re.findall(rf"^prism: (\d+) cells {label}$", counters, re.M)
        uncovered = int(count) - totals[key]
        if uncovered < 0:
            raise ValueError("probe exceeds runtime total")
        totals["unattributed_" + key] = uncovered
    return totals


def separate_guards(sites, rows, enclosing):
    counts = Counter()
    allocations = []
    samples = []
    for site, row in zip(sites, rows, strict=True):
        if site["kind"] != "rc_guard":
            allocations.append(site)
            samples.append(row)
            continue
        n, hits = map(int, row.split())
        if n < 0 or hits:
            raise ValueError("invalid RC guard count")
        owner = site["function"]
        counts[enclosing.get(owner, owner)] += n
    return allocations, samples, counts


def replay(stage, inputs, unit, folder, runtime=None, phase="installed", level=2):
    role = "frontend" if phase in ("frontend", "machine") else "compiler"
    ll = stage / (role + ".ll")
    sites = instrument(ll, folder / "observed.ll", trace_rc=phase == "machine")
    cc = os.environ.get("PRISM_CC", "clang")
    extra = peak_objects(runtime, folder, cc)
    if extra:
        extra.append("-DOBSERVE_PEAK")
    subprocess.run([cc, "-O0", "-Wno-override-module", "observed.ll",
                    HERE / "allocation_probe.c", f"-DSITE_COUNT={len(sites)}", *extra,
                    stage / "runtime/libprism_rt.a", stage / "runtime/libprism_libm.a",
                    "-lm", "-pthread", "-o", "observed"], cwd=folder, check=True)
    check_ancestors(folder)
    env = dict(PATH="/usr/bin:/bin", PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1",
               PRISM_RC_STATS="1", PRISM_REUSE_STATS="1")
    cwd = folder
    if phase == "machine":
        cwd = copy_inputs(inputs, folder / "work")
        entry = {"frontend": "src/Main.pr", "compiler": "src/Compiler.pr", "choice": "Choice.pr"}[unit]
        if unit == "choice":
            (cwd / entry).write_bytes((inputs / entry).read_bytes())
        args = ["machine", "--opt", str(level), "--lib", "lib", entry]
        expected = (inputs / (unit + ".ll")).read_bytes()
        fingerprint = tree_digest(cwd)
    elif phase == "frontend":
        from native_bootstrap import UNITS
        cwd = copy_inputs(inputs, folder / "work")
        if unit not in UNITS or (cwd / "prism.pr").exists():
            raise ValueError("frontend replay needs a flattened native-bootstrap unit")
        args = ["native", "--lib", "lib", UNITS[unit]]
        expected = b"".join((inputs / (unit + ext)).read_bytes() + b"\n"
                            for ext in (".core", ".lowered"))
        fingerprint = tree_digest(cwd)
    else:
        # Ancestor search uses the source path even outside a package.
        capture = folder / (unit + ".lowered")
        capture.write_bytes((inputs / capture.name).read_bytes())
        fingerprint = digest(capture)
        expected = (inputs / (unit + ".ll")).read_bytes()
        args = ["emit", capture]
        if phase == "installed":
            worker = folder / "replay"
            worker.write_text('#!/bin/sh\n[ "$1" = lowered ] || exit 64\nexec /bin/cat "$CAPTURE"\n')
            worker.chmod(0o755)
            env.update(PRISM_HOME=str(stage), PRISM_FRONTEND=str(worker), CAPTURE=str(capture))
            args = ["dump", "llvm", capture]

    def execute(exe):
        start = monotonic()
        result = subprocess.run([exe, *args], cwd=cwd, env=env,
                                capture_output=True, timeout=1800, check=True)
        return result.stdout, result.stderr, monotonic() - start

    plain, counters, seconds = execute(stage / role)
    observed, other, elapsed = execute(folder / "observed")
    if plain != observed or other != counters or b"prism: 0 cells leaked" not in counters:
        raise RuntimeError("different output, counters or leak balance")
    if plain != expected and (phase != "installed" or plain != expected + b"\n"):
        raise RuntimeError("replayed IR differs from the frozen stage")
    rows = (cwd / "sites.tsv").read_text().splitlines()
    enclosing = owners(ll)
    sites, rows, guards = separate_guards(sites, rows, enclosing)
    totals = summarize(sites, rows, counters.decode())
    if runtime:
        peak, count = map(int, (cwd / "peak.tsv").read_text().split())
        # Strings and big integers enter the live set without incrementing
        # the runtime's ordinary cell allocation counter.
        totals["live_cell_entries"] = count
        if count < totals["fresh"] + totals["unattributed_fresh"]:
            raise ValueError(f"live count probes saw {count} allocations, totals {totals}")
        totals["peak_live_cells"] = peak
    by_owner = Counter()
    closures = Counter()
    for site in sites:
        name = site["function"]
        owner = enclosing.get(name, name)
        by_owner[owner] += site["fresh"]
        if site["kind"] == "alloc_closure":
            closures[owner] += site["fresh"]
    extra = dict(level=level, rc_guards_by_owner=dict(guards), closures_by_owner=dict(closures)) if phase == "machine" else {}
    return dict(format="prism-bootstrap-sites-v1", phase=phase, fresh_by_owner=dict(by_owner),
                driver=digest(ll), capture=fingerprint,
                executable=digest(stage / role), unit=unit, host=platform.platform(),
                runtime={p.name: digest(p) for p in sorted((stage / "runtime").glob("*.a"))},
                clang=subprocess.check_output([cc, "--version"], text=True), opt="-O0",
                peak_sources={p.name: digest(p) for p in sorted(runtime.glob("prism_*.[ch]"))}
                if runtime else None,
                emitted_bytes=len(expected), emitted_sha256=hashlib.sha256(expected).hexdigest(),
                totals=totals,
                seconds=seconds, profiled_seconds=elapsed, counters=counters.decode(), sites=sites, **extra)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage2", type=Path)
    parser.add_argument("--input-stage", type=Path, help="replay another stage’s frozen input and expected output")
    parser.add_argument("--runtime-src", type=Path, help="matching C runtime for live cell counts")
    parser.add_argument("--phase", choices=["installed", "frontend", "emit", "machine"], default="installed")
    parser.add_argument("--level", type=int, choices=range(3), default=2)
    parser.add_argument("--unit", choices=["frontend", "compiler", "choice"], default="compiler")
    parser.add_argument("-o", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        inputs = seat(args.input_stage or args.stage2)
        report = replay(seat(args.stage2), inputs, args.unit, Path(tmp).resolve(),
                        args.runtime_src and args.runtime_src.resolve(), args.phase, args.level)
    args.o.write_text(json.dumps(report) + "\n")
    print(report["counters"])
    print(report["totals"])
    print(Counter(report["fresh_by_owner"]).most_common(12))
    if args.phase == "machine":
        for key in ("closures_by_owner", "rc_guards_by_owner"):
            print(key, Counter(report[key]).most_common(12))
    totals = Counter()
    for site in report["sites"]:
        totals[site["kind"], site["words"]] += site["fresh"]
    print(totals.most_common(10))
    for site in report["sites"][:10]:
        if site["fresh"]:
            print(site)
