"""Reproduce the public client on controlled decisions and the compiler's LLVM emitter."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from why_alloc import HERE, build_tool, run, stage

PACKAGE = HERE.parents[1] / "packages/compiler-profile"


def exercise(driver, work, tool):
    if tool:
        stage(work / "src")
    else:
        tool = build_tool(work, driver)
    client = work / "hotspots"
    run(driver, "build", PACKAGE / "src/Hotspots.pr", "-o", client)
    body, profile, report = (work / f"{name}.json" for name in ("body", "profile", "report"))

    def reject(*inputs):
        p = subprocess.run([client, *inputs], capture_output=True, timeout=60)
        assert p.returncode == 1 and not p.stdout and p.stderr, p

    def compare(name, source):
        run(sys.executable, HERE / "why_alloc.py", name, source, "--backend", "prism",
            "--tool", tool, "--installed", driver, "--ownership", body, "--runs", "1", "-o", profile)
        query = [driver, "why", "alloc", name, source, "-O0", "--json"]
        report.write_bytes(run(*query))
        static = json.loads(run(client, report, body))["sites"]
        assert static and all(s["fresh_bytes"] is None for s in static)
        report.write_bytes(run(*query, "--profile", profile))
        observed = json.loads(run(client, report, body, profile))
        doc = json.loads(report.read_bytes())
        assert observed["subject"] == doc["subject"]
        rows = observed["sites"]
        index = {s["site"]: s for s in doc["sites"]}
        assert len(index) == len(rows) == len(static)
        for row in rows:
            original = index.pop(row["site"])
            for key in ("reason", "outcome", "observed"):
                assert original[key] == row[key]
        return rows

    source = work / "Emitter.pr"
    shutil.copyfile(PACKAGE / "examples/Emitter.pr", source)
    cases = compare("emit", source)
    assert [(s["classification"], s["fresh_bytes"]) for s in cases] == [
        ("static_refusal", 40), ("runtime_uniqueness_miss", 32),
        ("static_refusal", 32), ("reuse_hit", 0)]
    assert cases[2]["outcome"] == "live_alias"
    assert cases[2]["parent"]["live_after"] and cases[2]["parent"]["use"]
    assert not cases[1]["parent"]["live_after"]
    assert all(s["origin_id"] for s in cases)
    reject(report, body)
    invalid = work / "invalid.json"
    for file, key, value in [(body, "unit", "other"), (profile, "subject", "other"),
                              (profile, "build", {}), (report, "function", "other")]:
        invalid.write_text(json.dumps({**json.loads(file.read_bytes()), key: value}))
        reject(*(invalid if f == file else f for f in (report, body, profile)))

    source = work / "src/EmitterProbe.pr"
    shutil.copyfile(HERE / source.name, source)
    rows = compare("Backend.Emit.string_data", source)
    costs = [r["fresh_bytes"] for r in rows if r["fresh_bytes"] is not None]
    assert costs == sorted(costs, reverse=True) and sum(costs) > 0
    print(json.dumps(dict(sites=len(rows), fresh_bytes=sum(costs), first=rows[0])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--tool", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        exercise(args.driver.absolute(), Path(folder).resolve(), args.tool and args.tool.absolute())
