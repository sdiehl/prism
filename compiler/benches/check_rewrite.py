"""Replay, verify and execute one experimental reuse edit on saved compiler inputs."""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from check_decision import PACKAGE, capture, refused
from why_alloc import HERE, RUNTIME, build_tool, digest, measure, run

MODES = ("disabled", "fallback", "candidate")


def stage_trial(src):
    for package in ("analysis", "dataflow", "liveness", "rewrite", "verify"):
        for module in (PACKAGE.parent / f"compiler-{package}/src/Compiler").glob("*.pr"):
            shutil.copyfile(module, src / "Compiler" / module.name)
    shutil.copyfile(HERE / "ReuseTrial.pr", src / "ReuseTrial.pr")


def tools(driver, work):
    observer = build_tool(work, driver)
    src = work / "src"
    stage_trial(src)
    trial, client = work / "trial", work / "decision"
    run(driver, "build", src / "ReuseTrial.pr", "-O0", "--backend-opt", "0", "-o", trial)
    run(driver, "build", PACKAGE / "src/Decision.pr", "--backend-opt", "0", "-o", client)
    return observer, trial, client


class OutputMismatch(ValueError):
    """Keep the exact failing routes when shrinking an observation."""


def compare(work, report, profile, target, opt, *, arguments=(), runtime=RUNTIME):
    old = report["disabled"]["sites"]
    new = report["candidate"]["sites"]
    assert report["origin"] == target["origin_id"]
    index, = [i for i, site in enumerate(old) if site["site"] == target["site"]]
    for i, (a, b) in enumerate(zip(old, new, strict=True)):
        assert (a["tag"], a["words"]) == (b["tag"], b["words"])
        if i == index:
            assert a["outcome"] == "missing_evidence" and b["outcome"] == "reuse_attempt"
        else:
            assert a["outcome"] == b["outcome"]

    results = {mode: measure(work / mode, old if mode == "disabled" else new, opt, 1, arguments, runtime)
               for mode in MODES}
    base, forced, proposed = (results[mode] for mode in MODES)
    assert len({row["ir"] for row in results.values()}) == len(MODES)
    failed = tuple(k for k, row in results.items() if row["output"] != profile["output"])
    if failed:
        raise OutputMismatch(failed)
    assert base["events"] == profile["events"] and base["totals"] == forced["totals"]
    fresh = base["events"][index][1]
    assert fresh > 0 and forced["events"][index][1:] == [fresh, 0, fresh]
    _, remaining, hits, misses = proposed["events"][index]
    assert remaining == misses and hits + misses == fresh
    # A shifted structural path is expected below the new scope. No other
    # site may account for the measured difference.
    for i in range(len(old)):
        if i != index:
            assert len({tuple(row["events"][i][1:]) for row in results.values()}) == 1
    assert base["totals"]["cells allocated"] - proposed["totals"]["cells allocated"] == hits
    assert proposed["totals"]["cells reused"] - base["totals"]["cells reused"] == hits
    saved = base["totals"]["cell bytes allocated"] - proposed["totals"]["cell bytes allocated"]
    assert saved * fresh == hits * target["fresh_bytes"]
    return dict(hits=hits, misses=misses, saved_bytes=saved, modes=results)


def exercise(driver, tools_, entry, name, work, opt, site=None):
    observer, trial, client = tools_
    work.mkdir()
    lowered = work / "lowered.json"
    with TemporaryDirectory() as tmp:
        pin, digest, raw = capture(driver, client, observer, entry, name, Path(tmp).resolve(),
                                   lowered=lowered)
    trace = work / "trace.json"
    trace.write_bytes(raw)
    return execute(trial, client, name, work, opt, pin, digest, site)


def targets(answer):
    return sorted((s for s in answer["decision"]["sites"] if s["origin_id"]
                   and s["outcome"] == "missing_evidence" and s["fresh_bytes"] > 0),
                  key=lambda s: (-s["fresh_bytes"], s["site"]))


def execute(trial, client, name, work, opt, pin, digest, site=None):
    for mode in MODES:
        (work / mode).mkdir()
    lowered = work / "lowered.json"
    trace = work / "trace.json"
    raw = trace.read_bytes()
    answer = json.loads(run(client, "replay", *pin, digest, trace, env={"PATH": ""}))
    selected = [s for s in targets(answer) if site is None or s["site"] == site]
    if not selected or (site is not None and len(selected) != 1):
        raise ValueError("no unique eligible allocation at requested site")
    target = selected[0]
    events = {op: data for op, _, data in json.loads(raw)[-2]}
    evidence = work / "why-alloc.json"
    evidence.write_text(events["why-alloc"])
    cmd = [trial, name, target["site"], lowered, evidence]
    report = json.loads(run(*cmd, cwd=work))
    assert report["disabled"]["subject"] == answer["decision"]["subject"]
    result = compare(work, report, json.loads(events["profile"]), target, opt)
    result.update(trace=digest, root=pin[0], projection=pin[1], address=answer["address"],
                  edit=report, backend_opt=opt, site=target["site"])
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(name, result["hits"], "hits,", result["misses"], "misses,",
          result["saved_bytes"], "bytes saved")
    return result


def claim(work, result, witness=None):
    trace = (work / "trace.json").read_text()
    answer = json.loads(trace)[-1]
    site, = [s for s in answer["decision"]["sites"] if s["site"] == result["site"]]
    rejected = result["saved_bytes"] == 0
    return dict(schema="prism.reuse-claim/1",
                hypothesis="Recycling the released tuple saves at least one allocation on this input.",
                definitions=[dict(name=answer["definition"], address=answer["address"],
                                  callers=answer["callers"])],
                premises=dict(subject=answer["decision"]["subject"], site=site,
                              checks=["release", "capacity", "local computation", "dead parent"]),
                verification=dict(lowered="checked", ownership="checked", proof="unproved"),
                verdict="rejected" if rejected else "observed",
                reason="All runtime uniqueness checks missed." if rejected else None,
                counterexample=witness, trial=result, recording=trace,
                lowered=(work / "lowered.json").read_text())


def retain(archive, record):
    raw = json.dumps(record, sort_keys=True, separators=(",", ":")).encode()
    key = digest(raw)
    with (archive / key).open("xb") as file:
        file.write(raw)
    return key


def load_claim(archive, key):
    if len(key) != 64 or any(c not in "0123456789abcdef" for c in key):
        raise ValueError("invalid claim address")
    raw = (archive / key).read_bytes()
    if digest(raw) != key:
        raise ValueError("claim digest differs")
    record = json.loads(raw)
    if record["schema"] != "prism.reuse-claim/1":
        raise ValueError("unsupported claim")
    return record


def stable_claim(record):
    def stable(row):
        return {k: v for k, v in row.items() if k not in ("samples_ns", "instrumented_ns")}

    result = record["trial"]
    modes = {mode: stable(row) for mode, row in result["modes"].items()}
    return {**record, "trial": {**result, "modes": modes}}


def reproduce(compiled, record):
    _, trial, client = compiled
    old = record["trial"]
    name = record["definitions"][0]["name"]
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        (work / "trace.json").write_text(record["recording"])
        (work / "lowered.json").write_text(record["lowered"])
        new = execute(trial, client, name, work, old["backend_opt"],
                      (old["root"], old["projection"]), old["trace"], old["site"])
        # Time is evidence for the original measurement, never an equality key.
        regenerated = claim(work, new, record["counterexample"])
        assert stable_claim(regenerated) == stable_claim(record)
        return {mode: (work / mode / "plain.ll").stat().st_size for mode in MODES}


def independent(driver, compiled, work, opt):
    """Replay two independent edits against one immutable three-branch baseline."""
    entry = work / "Independent.pr"
    shutil.copyfile(HERE / "proposals/independent.pr", entry)
    first = work / "first"
    result = exercise(driver, compiled, entry, "render", first, opt)
    trace = json.loads((first / "trace.json").read_bytes())
    sites = targets(trace[-1])
    assert len(sites) == 2 and result["site"] == sites[0]["site"]
    assert (result["hits"], result["misses"]) == (1, 1)
    second = work / "second"
    second.mkdir()
    for file in ("trace.json", "lowered.json"):
        shutil.copyfile(first / file, second / file)
    other = execute(compiled[1], compiled[2], "render", second, opt,
                    (result["root"], result["projection"]), result["trace"], sites[1]["site"])
    assert (other["hits"], other["misses"]) == (1, 0)
    for row in (result, other):
        existing, = [i for i, s in enumerate(row["edit"]["disabled"]["sites"])
                     if s["outcome"] == "reuse_attempt"]
        for mode in MODES:
            assert row["modes"][mode]["events"][existing][1:] == [0, 1, 0]
    reproduce(compiled, claim(second, other))


def remember(driver, compiled, entry, out, opt, sample, real):
    archive = out / "claims"
    archive.mkdir(mode=0o700)
    control_key = retain(archive, claim(out / "control", sample))
    # Minimize the emitter's string table. At least one element must remain
    # to reach the site. Empty text and index zero are the smallest payload.
    source = entry.read_text()
    table = '[("abc", 0), ("xyz", 1)]'
    assert source.count(table) == 1
    entry.write_text(source.replace(table, '[("", 0)]'))
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve() / "reduced"
        reduced = exercise(driver, compiled, entry, "Backend.Emit.string_data", work, opt)
        assert reduced["address"] == real["address"] and reduced["site"] == real["site"]
        assert reduced["hits"] == real["hits"] == 0
        assert reduced["misses"] == 1 < real["misses"]
        reduced_key = retain(archive, claim(work, reduced))
    real_key = retain(archive, claim(out / "emitter", real, reduced_key))
    keys = {"control": control_key, "emitter": real_key, "minimal": reduced_key}
    (out / "claims.json").write_text(json.dumps(keys, indent=2) + "\n")
    return keys


def main():
    if not __debug__:
        raise RuntimeError("the qualification checks require Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--replay", help="recheck a retained claim by SHA-256 in OUT/claims")
    parser.add_argument("--opt", choices=("0", "2"), default="0")
    args = parser.parse_args()
    driver, out = args.driver.resolve(), args.out.resolve()
    if not args.replay:
        out.mkdir(mode=0o700)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        if args.replay:
            record = load_claim(out / "claims", args.replay)
            reproduce(tools(driver, work), record)
            return
        compiled = tools(driver, work)
        independent(driver, compiled, work, args.opt)
        control = work / "Tuple.pr"
        shutil.copyfile(PACKAGE.parent / "compiler-rewrite/examples/Tuple.pr", control)
        sample = exercise(driver, compiled, control, "wrap", out / "control", args.opt)
        assert sample["hits"] == sample["misses"] == 1 and sample["saved_bytes"] > 0
        real = work / "src/EmitterProbe.pr"
        shutil.copyfile(HERE / real.name, real)
        result = exercise(driver, compiled, real, "Backend.Emit.string_data", out / "emitter", args.opt)
        refused("different lowered input", compiled[1], "wrap", sample["site"],
                out / "emitter/lowered.json", out / "control/why-alloc.json")
        keys = remember(driver, compiled, real, out, args.opt, sample, result)
        shutil.rmtree(work / "src")
        original = load_claim(out / "claims", keys["emitter"])
        reproduce(compiled, load_claim(out / "claims", original["counterexample"]))
        print("retained claims", keys)


if __name__ == "__main__":
    main()
