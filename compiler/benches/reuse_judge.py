"""Screen a pinned ownership proposal outside the program being measured."""
import argparse
import json
import platform
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import check_rewrite as trials
from why_alloc import CC, HERE, RUNTIME, digest, run

VERIFY = trials.PACKAGE.parent / "compiler-verify"
TEMPLATE = trials.PACKAGE.parent / "compiler-rewrite/examples/Tuple.pr"
CASES = [(s, alias) for s in ("", "pair", "long" * 16) for alias in (False, True)]


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def stamp(value):
    return digest(canonical(value))


def workload(cases):
    """Generate calls and their expected observations independently of the optimizer."""
    body = TEMPLATE.read_text().split("fn main() =")[0] + "fn main() =\n"
    expected = ""
    for i, (text, shared) in enumerate(cases):
        pair = f'("{text}", {i})'
        if shared:
            body += f"  let p{i} = {pair}\n  println(wrap(p{i}))\n  println(p{i})\n"
        else:
            body += f"  println(wrap({pair}))\n"
        expected += f'Wrapped("{text}!")\n'
        if shared:
            expected += pair + "\n"
    output = expected.encode()
    return body, digest(len(output).to_bytes(8, "big") + output)


def shrink(cases, failure, probe):
    # Deleting an input must preserve the same observation mismatch.
    for i in reversed(range(len(cases))):
        smaller = cases[:i] + cases[i + 1:]
        if smaller and probe(smaller) == failure:
            cases = smaller
    return cases


def laws(driver, compiled, out):
    run(driver, "test", ".", "--fail-if-no-tests", cwd=VERIFY)

    def probe(cases):
        source, expected = workload(cases)
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            entry = folder / "Generated.pr"
            entry.write_text(source)
            try:
                row = trials.exercise(driver, compiled, entry, "wrap", folder / "run", "0")
            except trials.OutputMismatch as exc:
                return exc.args[0]
            if row["modes"]["disabled"]["output"] != expected:
                return ("oracle",)
            shared = sum(alias for _, alias in cases)
            if (row["hits"], row["misses"]) != (len(cases) - shared, shared):
                return ("sharing",)
        return None

    failure = probe(CASES)
    if failure:
        cases = shrink(CASES, failure, probe)
        if probe(cases) != failure:
            raise ValueError("unstable differential failure")
        text, expected = workload(cases)
        (out / "witness.pr").write_text(text)
        (out / "failure.json").write_bytes(canonical(dict(routes=failure, output=expected)))
        raise ValueError(f"generated law failed on {failure}")


def facts(record):
    trial = record["trial"]
    trace = json.loads(record["recording"])
    profile = json.loads(trace[5][3][2])
    return dict(definition=trace[3], site=trial["site"], base=trace[1], projection=trace[2],
                dependencies=trace[-1]["address"], premises=record["premises"],
                hypothesis=record["hypothesis"], trace=trial["trace"],
                lowering=digest(record["lowered"].encode()), build=profile["build"],
                workload=profile["workload"], backend_opt=trial["backend_opt"],
                toolchain={k: profile[k] for k in ("compiler", "frontend", "observer", "runtime",
                                                    "target", "clang", "backend", "opt")})


def changes(old, current):
    return sorted(k for k in old.keys() | current.keys()
                  if k not in current or k not in old or old[k] != current[k])


def history(archive, current):
    """Search by definition and structural site. Historical claims are advisory only."""
    for path in sorted(archive.iterdir()):
        record = trials.load_claim(archive, path.name)
        prior = facts(record)
        if (prior["definition"], prior["site"]) != (current["definition"], current["site"]):
            continue
        yield dict(claim=path.name, hypothesis=record["hypothesis"], verdict=record["verdict"],
                   reason=record["reason"], saved_bytes=record["trial"]["saved_bytes"],
                   counterexample=record["counterexample"], changed=changes(prior, current))


def trusted(driver, compiled, policy):
    files = [Path(__file__), HERE / "check_rewrite.py", HERE / "check_decision.py",
             HERE / "why_alloc.py", HERE / "allocation_probe.c", VERIFY / "tests/Verify.pr",
             TEMPLATE, HERE / "ReuseTrial.pr"]
    tools = (*compiled, driver, driver.with_name("frontend"), driver.with_name("compiler"))
    return dict(policy=policy, oracle=stamp(workload(CASES)),
                judge={p.name: digest(p.read_bytes()) for p in files},
                tools={p.name: digest(p.read_bytes()) for p in tools},
                manifest=digest((driver.parents[1] / "build.json").read_bytes()),
                clang=digest(Path(shutil.which(CC)).read_bytes()), target=platform.platform(),
                clang_version=run(CC, "--version").decode().splitlines()[0],
                runtime=digest(b"".join((RUNTIME / lib).read_bytes()
                                        for lib in ("libprism_rt.a", "libprism_libm.a"))))


def preflight(compiled, record, pins):
    _, trial, client = compiled
    f = facts(record)
    if f["backend_opt"] not in ("0", "2"):
        raise ValueError("unsupported backend level")
    if (pins["target"] != f["toolchain"]["target"]
            or pins["clang_version"] != f["toolchain"]["clang"]):
        raise ValueError("different execution host or clang")
    for key in ("compiler", "frontend", "observer"):
        if pins["tools"][key] != f["toolchain"][key]:
            raise ValueError(f"different {key}, capture a new trial")
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        trace, body, evidence = (work / k for k in ("trace", "body", "evidence"))
        trace.write_text(record["recording"])
        body.write_text(record["lowered"])
        answer = json.loads(run(client, "replay", f["base"], f["projection"], f["trace"], trace))
        events = json.loads(record["recording"])[5]
        profile = json.loads(events[3][2])
        if f["lowering"] != profile["capture"] or profile["runtime"] != pins["runtime"]:
            raise ValueError("different lowering or runtime")
        evidence.write_text(events[1][2])
        edit = json.loads(run(trial, "--check", f["definition"], f["site"], body, evidence, cwd=work))
        site, = [s for s in answer["decision"]["sites"] if s["site"] == f["site"]]
        if (edit["subject"] != answer["decision"]["subject"] or edit["origin"] != site["origin_id"]
                or edit["base_body"] == edit["edited_body"] or site != f["premises"]["site"]):
            raise ValueError("different ownership proposal")
        candidate = stamp(dict(base=f["base"], lowering=f["lowering"], edit=edit))
        return dict(request=f, candidate=candidate, edit=edit, trusted=pins), site["fresh_bytes"]


def eligible(receipt, expected, current):
    # Only a reviewer-supplied pin can authorize reuse for this exact request.
    return (stamp(receipt) == expected and receipt.get("schema") == "prism.reuse-screen/1"
            and receipt.get("inputs") == current and receipt.get("winner") == "candidate")


def screen(inputs, ceiling, check, measure):
    policy = inputs["trusted"]["policy"]
    receipt = dict(schema="prism.reuse-screen/1", inputs=inputs, winner="unchanged",
                   ceiling_bytes=ceiling, stages=["typed"], queue=[])
    if ceiling < policy["min_saved_bytes"]:
        return dict(receipt, reason="site cannot meet allocation budget")
    check()
    receipt["stages"].append("laws")
    saved, growth = measure()
    receipt["stages"].append("differential")
    receipt.update(saved_bytes=saved, llvm_growth=growth)
    if saved < policy["min_saved_bytes"]:
        return dict(receipt, reason="insufficient allocation savings")
    if saved > ceiling:
        raise ValueError("savings exceed the verified site ceiling")
    if growth > policy["max_llvm_growth"]:
        return dict(receipt, reason="LLVM growth exceeds budget")
    return dict(receipt, winner="candidate", reason="passed allocation and LLVM budgets",
                queue=["proof", "bootstrap"])


def judge(driver, compiled, archive, key, policy, out, reuse):
    record = trials.load_claim(archive, key)
    pins = trusted(driver, compiled, policy)
    inputs, ceiling = preflight(compiled, record, pins)
    inputs["claim"] = key
    if reuse:
        path, expected = reuse
        prior = json.loads(Path(path).read_bytes())
        if eligible(prior, expected, inputs):
            print("reused pinned screen")
            return prior
        print("prior screen ineligible, checking again")

    def measure():
        sizes = trials.reproduce(compiled, record)
        return record["trial"]["saved_bytes"], sizes["candidate"] - sizes["disabled"]

    result = screen(inputs, ceiling, lambda: laws(driver, compiled, out), measure)
    if trusted(driver, compiled, policy) != pins:
        raise ValueError("judge inputs changed during screening")
    return result


def main():
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions")
    if sys.argv[1:2] == ["history"]:
        parser = argparse.ArgumentParser(description="Compare all attempts at a retained site")
        parser.add_argument("archive", type=Path)
        parser.add_argument("claim")
        parser.add_argument("earlier", type=Path, nargs="*")
        args = parser.parse_args(sys.argv[2:])
        current = facts(trials.load_claim(args.archive, args.claim))
        for folder in [args.archive, *args.earlier]:
            for row in history(folder, current):
                print(json.dumps(row, sort_keys=True))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("archive", type=Path, help="trusted directory of claims")
    parser.add_argument("claim", help="SHA-256 from the trusted workload index")
    parser.add_argument("out", type=Path)
    parser.add_argument("--min-saved-bytes", type=int, default=1)
    parser.add_argument("--max-llvm-growth", type=int, default=1024)
    parser.add_argument("--reuse", nargs=2, metavar=("RECEIPT", "EXPECTED_DIGEST"))
    args = parser.parse_args()
    if args.min_saved_bytes < 1 or args.max_llvm_growth < 0:
        parser.error("invalid screen budget")
    policy = dict(min_saved_bytes=args.min_saved_bytes, max_llvm_growth=args.max_llvm_growth)
    driver = args.driver.resolve()
    args.out.mkdir(mode=0o700)
    with TemporaryDirectory() as tmp:
        compiled = trials.tools(driver, Path(tmp).resolve())
        result = judge(driver, compiled, args.archive, args.claim, policy, args.out, args.reuse)
    (args.out / "screen.json").write_bytes(canonical(result))
    print(result["winner"], result["reason"], stamp(result))


if __name__ == "__main__":
    main()
