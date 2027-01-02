"""Profile a staged frontend rebuilding Compiler.pr and screen tuple reuse sites.

Run with a split image, e.g. allocation_search.py /path/to/bin/prism -o sites.json.
Use --workload format --measure 1 to try the top edit on path_sugar.pr.
Proposals are independent alternatives on this exact baseline. A ceiling assumes
every fresh product could be reused. Never add ceilings or treat them as savings.
"""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_rewrite import MODES, compare, stage_trial
from why_alloc import CC, HERE, digest as sha256, run, stage
from bootstrap_sites import digest, instrument, owners, summarize
from rebuild import tree_digest

BUILD = ["machine", "--opt", "2", "--lib", "lib", "src/Compiler.pr"]


def produce(work, dest, *cmd):
    with (work / dest).open("xb") as out:
        subprocess.run(cmd, cwd=work, stdout=out, check=True, timeout=1800)


def capture(driver, work, entry):
    stage(work / "src")
    shutil.copytree(driver.parents[1] / "lib", work / "lib")
    if entry == "src/FormatProbe.pr":
        shutil.copyfile(HERE / "FormatProbe.pr", work / entry)
        shutil.copyfile(HERE.parents[1] / "tests/cases/run/path_sugar.pr", work / "input.txt")
    front = driver.with_name("frontend")
    produce(work, "sites.capture", front, "sites", "--opt", "2", "--lib", "lib", entry)
    produce(work, "reference.ll", front, *BUILD[:-1], entry)
    stage_trial(work / "src")
    for name in ("WhyAlloc.pr", "AllocationSearch.pr"):
        shutil.copyfile(HERE / name, work / "src" / name)
    run(driver, "build", work / "src/AllocationSearch.pr", "-O0", "--backend-opt", "0",
        "-o", work / "inventory")
    produce(work, "inventory.jsonl", work / "inventory", "sites.capture", "plain.ll")


def sample(driver, work, command=BUILD):
    if digest(work / "reference.ll") != digest(work / "plain.ll"):
        raise ValueError("diagnostic capture changed the frontend IR")
    sites = instrument(work / "plain.ll", work / "observed.ll")
    runtime = driver.parents[1] / "runtime"
    env = dict(PATH="/usr/bin:/bin", PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1",
               PRISM_REUSE_STATS="1")
    inputs = {name: tree_digest(work / name) for name in ("src", "lib", "input.txt")
              if (work / name).exists()}
    baseline = None
    for mode in ("plain", "observed"):
        probe = [HERE / "allocation_probe.c", f"-DSITE_COUNT={len(sites)}"] if mode == "observed" else []
        run(CC, "-O0", "-Wno-override-module", mode + ".ll", *probe,
            runtime / "libprism_rt.a", runtime / "libprism_libm.a",
            "-lm", "-pthread", "-o", mode, cwd=work)
        with (work / (mode + ".out")).open("wb") as out:
            stats = subprocess.run([work / mode, *command], cwd=work, env=env, stdout=out,
                                   stderr=subprocess.PIPE, check=True, timeout=1800).stderr
        if mode == "observed" and digest(work / "observed.out") != digest(work / "plain.out"):
            raise ValueError(f"{mode} frontend changed the compiler rebuild")
        if b"prism: 0 cells leaked" not in stats or (baseline is not None and stats != baseline):
            raise ValueError("allocation counters or leak balance changed")
        baseline = stats
    if inputs != {name: tree_digest(work / name) for name in inputs}:
        raise ValueError("compiler sources changed during measurement")
    totals = summarize(sites, (work / "sites.tsv").read_text().splitlines(), stats.decode())
    return dict(totals=totals, counters=stats.decode(), sites=sites, inputs=inputs, command=command,
                pins={p: digest(work / p) for p in ("inventory.jsonl", "plain.ll", "plain.out",
                                                     "sites.capture")})


def source_index(work, doc):
    """Retain declaration spans even where lowering synthesized the product."""
    snapshot = doc["snapshot"]
    linked = doc["analysis"][0]
    if linked["pass"] != "linked":
        raise ValueError("missing linked declarations")
    snapshot["spans"] = {}
    libraries = {}
    for owner, row in linked["definitions"].items():
        span = row.get("span")
        if not span or span[0] < 0 or span[1] <= span[0]:
            continue
        snapshot["spans"][owner] = span
        if owner in snapshot["declarations"]:
            continue
        # Library modules are not always among the project's declarations.
        # Require both a matching module and the same binder at the linked span.
        package, _, name = owner.rpartition(".")
        if not package or not all(part.isidentifier() for part in package.split(".")):
            continue
        if package not in libraries:
            path = Path("lib/std", *package.split(".")).with_suffix(".pr")
            file = work / path
            libraries[package] = (file.read_bytes(), str(path), digest(file)) if file.is_file() else None
        lib = libraries[package]
        if not lib or span[1] > len(lib[0]):
            continue
        text = lib[0][span[0]:span[1]]
        if not text.startswith((f"fn {name}(".encode(), f"let {name} ".encode())):
            continue
        key = "library/" + package
        snapshot["sources"][key] = dict(file=lib[1], sha256=lib[2])
        snapshot["declarations"][owner] = dict(module=key)
    return snapshot


def location(snapshot, origin):
    if not origin:
        return None
    owner, lo, hi = origin
    entry = snapshot["declarations"].get(owner)
    if not entry or lo < 0 or hi <= lo:
        return None
    return dict(owner=owner, start=lo, end=hi, **snapshot["sources"][entry["module"]])


def cell_bytes(event):
    # The 64-bit runtime charges three header words, including on a failed take.
    return (event["words"] + 3) * 8 * event["fresh"]


def owner_costs(samples, enclosing, names, snapshot):
    """Charge lifted work back to its creator, without inventing a tuple edit."""
    totals = defaultdict(lambda: dict(fresh_bytes=0, closure_bytes=0, missed_bytes=0))
    for event in samples:
        if not event["fresh"]:
            continue
        symbol = event["function"]
        costs = totals[enclosing.get(symbol, symbol)]
        amount = cell_bytes(event)
        costs["fresh_bytes"] += amount
        if event["kind"] == "alloc_closure":
            costs["closure_bytes"] += amount
        if event["kind"] == "reuse_alloc":
            costs["missed_bytes"] += amount
    rows = []
    for symbol, costs in totals.items():
        name = names.get(symbol)
        span = snapshot.get("spans", {}).get(name)
        decl = location(snapshot, [name, *span]) if span else None
        rows.append(dict(function=name, symbol=symbol, declaration=decl, **costs))
    return sorted(rows, key=lambda r: (-r["fresh_bytes"], r["symbol"]))


def rank(samples, inventory, snapshot):
    # Ordinals are local to this exact module. Closures have no product path.
    products = defaultdict(list)
    for s in samples:
        if s["kind"] != "alloc_closure" and s["function"].startswith("prismfn_"):
            products[s["function"]].append(s)
    rows = []
    cold = []
    skipped = {}
    for entry in inventory:
        symbol = entry["symbol"]
        report = entry["report"]
        points = entry["coordinates"]
        events = sorted(products.pop(symbol, []), key=lambda s: s["ordinal"])
        if report["truncated"] or points["truncated"]:
            skipped[symbol] = sum(e["fresh"] for e in events)
            continue
        name = report["function"]
        span = snapshot.get("spans", {}).get(name)
        declaration = location(snapshot, [name, *span]) if span else None
        for site, point, plan, event in zip(report["sites"], points["sites"], entry["plans"],
                                             events, strict=True):
            attempt = site["outcome"] == "reuse_attempt"
            if (site["site"] != point["site"] or site["outcome"] != point["outcome"]
                    or site["words"] != event["words"] or attempt != (event["kind"] == "reuse_alloc")):
                raise ValueError(f"stale allocation ordinal in {symbol}")
            loc = location(snapshot, point["origin"])
            amount = cell_bytes(event)
            proposal = (plan or {}).get("edited_body")
            if proposal and (not point["origin_id"] or site["outcome"] != "missing_evidence"):
                raise ValueError("invalid proposal")
            if not loc:
                proposal = None
            reason = "runtime uniqueness miss" if attempt else site["reason"]
            if not attempt and site["outcome"] == "missing_evidence":
                reason = (plan or {}).get("refusal", "no matching source identity")
            if not event["fresh"] and not proposal:
                continue
            group = rows if event["fresh"] else cold
            group.append(dict(function=name, declaration=declaration, subject=report["subject"],
                             site=site["site"], source=loc, origin=point["origin_id"],
                             ordinal=event["ordinal"], fresh=event["fresh"], hits=event["reused"],
                             fresh_bytes=amount, ceiling_bytes=amount if proposal else 0,
                             outcome=site["outcome"], blocker=None if proposal else reason,
                             release=site["release"], later_use=site["later_use"], edited_body=proposal))
    if products:
        raise ValueError("direct allocations missing from ownership inventory")
    rows.sort(key=lambda r: (-r["fresh_bytes"], r["function"], r["site"]))
    return dict(proposals=[r for r in rows if r["edited_body"]],
                blocked=[r for r in rows if not r["edited_body"]], truncated_fresh=skipped, cold=cold)


def report(work, observations):
    for file, expected in observations["pins"].items():
        if digest(work / file) != expected:
            raise ValueError(f"changed profile input {file}")
    with (work / "sites.capture").open("rb") as stream:
        stream.readline()
        snapshot = source_index(work, json.load(stream))
    with (work / "inventory.jsonl").open() as stream:
        result = rank(observations["sites"], map(json.loads, stream), snapshot)
    with (work / "inventory.jsonl").open() as stream:
        names = {j["symbol"]: j["report"]["function"] for j in map(json.loads, stream)}
    by_owner = owner_costs(observations["sites"], owners(work / "plain.ll"), names, snapshot)
    charged = sum(row["fresh_bytes"] for row in by_owner)
    total, = [int(line.split()[1]) for line in observations["counters"].splitlines()
              if line.endswith(" cell bytes allocated")]
    if charged > total:
        raise ValueError("site charges exceed runtime bytes")
    result.update(owners=by_owner, unattributed_bytes=total - charged)
    return dict(schema="prism.allocation-search/1", command=observations.get("command", BUILD), promoted=False,
                pins=observations["pins"], inputs=observations["inputs"], totals=observations["totals"],
                counters=observations["counters"], **result)


def evaluate(driver, work, entry, observations, candidates):
    """Re-establish each decision with the driver before running any edited IR."""
    if not candidates:
        return
    trial = work / "trial"
    run(driver, "build", "src/ReuseTrial.pr", "-O0", "--backend-opt", "0", "-o", trial, cwd=work)
    produce(work, "lowered.json", driver, "dump", "lowered", entry, "-O2")
    output = (work / "plain.out").read_bytes()
    expected = sha256(len(output).to_bytes(8, "big") + output)
    with (work / "inventory.jsonl").open() as stream:
        symbols = {j["report"]["function"]: j["symbol"] for j in map(json.loads, stream)}
    for row in candidates:
        name = row["function"]
        with TemporaryDirectory(dir=work) as tmp:
            out = Path(tmp)
            for mode in MODES:
                (out / mode).mkdir()
                for part in observations["inputs"]:
                    (out / mode / part).symlink_to(work / part)
            produce(work, out / "why.json", driver, "why", "alloc", name, entry, "-O2", "--json")
            cmd = [name, row["site"], work / "lowered.json", out / "why.json"]
            edit = json.loads(run(trial, "--check", *cmd, cwd=out))
            if edit["origin"] != row["origin"] or edit["edited_body"] != row["edited_body"]:
                raise ValueError("replayed proposal differs")
            arms = json.loads(run(trial, *cmd, cwd=out))
            if digest(out / "disabled/plain.ll") != observations["pins"]["plain.ll"]:
                raise ValueError("trial baseline differs from sampled program")
            direct = sorted((e for e in observations["sites"] if e["function"] == symbols[name]
                             and e["kind"] != "alloc_closure"), key=lambda e: e["ordinal"])
            events = [[s["site"], e["fresh"], e["reused"], e["misses"]]
                      for s, e in zip(arms["disabled"]["sites"], direct, strict=True)]
            target = dict(site=row["site"], origin_id=row["origin"], fresh_bytes=row["fresh_bytes"])
            row["measurement"] = compare(out, arms, dict(events=events, output=expected), target, "0",
                                         arguments=observations["command"],
                                         runtime=driver.parents[1] / "runtime")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path, help="split Prism image bin/prism")
    parser.add_argument("-o", "--out", type=Path, required=True)
    parser.add_argument("--workload", choices=("rebuild", "format"), default="rebuild")
    parser.add_argument("--measure", type=int, default=0, help="maximum independent trials")
    args = parser.parse_args()
    if args.measure < 0 or args.out.exists():
        parser.error("expected a nonnegative trial budget and a fresh output path")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        image = args.driver.resolve()
        entry, command = (("src/Main.pr", BUILD) if args.workload == "rebuild"
                          else ("src/FormatProbe.pr", []))
        capture(image, folder, entry)
        observations = sample(image, folder, command)
        results = report(folder, observations)
        evaluate(image, folder, entry, observations, results["proposals"][:args.measure])
    with args.out.open("x") as output:
        json.dump(results, output, indent=2)
    print(len(results["proposals"]), "locally verified proposals")
