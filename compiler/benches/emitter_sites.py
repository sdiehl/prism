"""Rank the emitter's direct and lifted constructor sites by fresh cells.

Run python3 benches/emitter_sites.py -o target/sites.json. To isolate an
ownership change, supply the same --capture and --expected LLVM in both runs.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from why_alloc import COMPILER, RUNTIME, build_tool, digest, libraries, measure, run, stage


def census(tool, capture, expected, work, runs):
    plain = work / "plain.ll"
    labels = run(tool, "census", capture, plain, work / "observed.ll")
    sites = []
    for line in labels.splitlines():
        symbol, ordinal, attempt, words = json.loads(line)
        sites.append(dict(site=f"{symbol}/{ordinal}", words=words,
                          outcome="reuse_attempt" if attempt else "fresh"))
    result = measure(work, sites, "2", runs, ["reuse", str(capture)])
    # The measured executable must reproduce the uninstrumented emitter.
    ir = (expected or plain).read_bytes()
    if result["output"] != digest(len(ir).to_bytes(8, "big") + ir):
        raise RuntimeError("emitter did not reproduce the expected LLVM")
    for site, (path, fresh, hits, misses) in zip(sites, result.pop("events"), strict=True):
        assert site["site"] == path
        site.update(fresh=fresh, hits=hits, misses=misses)
    sites.sort(key=lambda row: -row["fresh"])
    result.update(format="prism-emitter-sites-v1", sites=sites,
                  input=digest(capture.read_bytes()), observer=digest(tool.read_bytes()))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path)
    parser.add_argument("--capture", type=Path)
    parser.add_argument("--expected", type=Path)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("-o", "--out", type=Path, required=True)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    if not (RUNTIME / "libprism_rt.a").exists():
        libraries()
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        tool = args.tool or build_tool(work)
        if args.capture:
            capture = args.capture.resolve()
        else:
            stage(work / "emitter")
            capture = work / "emitter.json"
            capture.write_bytes(run(COMPILER, "dump", "post-effect-json",
                                    work / "emitter/Emit.pr", "-O", "0"))
        result = census(tool, capture, args.expected, work, args.runs)
        args.out.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result["totals"]))
        for site in result["sites"][:15]:
            print(site["fresh"], site["hits"], site["site"])


if __name__ == "__main__":
    main()
