"""Black-box checks on the installed queries, independent of the Rust checkout."""
import json
import os
from pathlib import Path
import subprocess
import sys
from store import restore
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def evidence(result):
    trace = result["evidence"]
    assert trace["schema"] == "prism.evidence/1"
    nodes = {n["id"]: n for n in trace["nodes"]}
    assert len(nodes) == len(trace["nodes"])
    root = nodes[trace["root"]]
    assert len(root["fact"]) == 64
    assert all(i < root["id"] for i in root["premises"])
    facts = [nodes[i]["fact"] for i in root["premises"]]
    values = {item["kind"]: item["value"] for item in facts}
    assert len(values["compiler"]) == len(values["frontend"]) == 64
    return values


def check_recording(image, work, source):
    # Re-emit the annotated capture independently. The installed compiler
    # now expects a third part (LLVM) after Core and the lowered tree.
    replay = work / "replay"
    subprocess.run([image / "bin/prism", "build", ROOT / "src/Driver.pr",
                    "--backend-opt", "0", "-o", replay], cwd=work, check=True, timeout=240)
    wrapper = work / "trace"
    wrapper.write_text("""#!/bin/sh
set -eu
test "$1" = machine-save
shift
"$PRISM_HOME/bin/frontend" sites "$@" > recorded
cat recorded
tail -n 1 recorded > annotated.lowered
exec ./replay emit annotated.lowered
""")
    wrapper.chmod(0o755)
    output = work / "program"

    def build(trace):
        # The launcher chooses its split prefix or embedded resource directory.
        env = os.environ.copy()
        env.pop("PRISM_HOME", None)
        env.pop("PRISM_FRONTEND", None)
        if trace:
            env["PRISM_FRONTEND"] = str(wrapper)
        subprocess.run([image / "bin/prism", "build", source, "--save-temps", "-O0", "-o", output],
                       cwd=work, check=True, env=env, timeout=90)
        assert (b'"Located"' in output.with_suffix(".lowered").read_bytes()) == trace
        run = subprocess.run([output], cwd=work, capture_output=True, check=True, timeout=10)
        return ([output.with_suffix(ext).read_bytes() for ext in (".core", ".ll", "")],
                run.stdout, run.stderr)

    assert build(False) == build(True)


def check_missed(image, work):
    def invoke(*args, failure=False):
        p = subprocess.run([image / "bin/prism", *args], cwd=work, timeout=90,
                           capture_output=True, text=True)
        assert (p.returncode == 1 if failure else p.returncode == 0), p
        return p

    def report(source):
        rows = json.loads(invoke("why", "slower", source, "--json").stdout)
        for row in rows:
            assert row["file"] == str(source) and row["line"] > 0 and row["column"] > 0, row
            assert row["pass"] and row["reason"] and row["help"], row
        return rows

    numeric = ROOT / "benches/numeric"
    for clean in ("dot_kernel.pr", "update_kernel.pr"):
        assert report(numeric / clean) == []
    for case in ("shared.pr", "words.pr"):
        assert [r["code"] for r in report(numeric / case)] == ["W0403"]
    assert [(r["code"], r["function"]) for r in report(numeric / "boundary.pr")] == [
        ("W0401", "squares"), ("W0403", "squares")]

    source = work / "Loops.pr"
    source.write_text("""fn main() =
  var i := 0
  while i < 4 do
    println(i)
    i += 1
  println(i)
""")
    output = work / "loops"
    build = ("build", source, "-O2", "--save-temps", "-o", output)
    assert not invoke(*build).stderr
    before = output.with_suffix(".ll").read_bytes()
    message = invoke(*build, "-Wmissed-optimization").stderr
    assert message.count("warning[W0402]") == 1 and "loop body" in message, message
    assert before == output.with_suffix(".ll").read_bytes()
    assert "warnings denied" in invoke(*build, "-Wmissed-optimization", "--deny-warnings",
                                       failure=True).stderr
    rows = report(source)
    assert [r["code"] for r in rows] == ["W0402"]
    flag = "--optimization-remarks=json"
    assert json.loads(invoke(*build, flag).stderr) == rows
    assert json.loads(invoke(*build, "--general", flag).stderr) == []

    callback = work / "Callback.pr"
    callback.write_text(r"""import Data.List (map)
fn cb(xs : List(Int)) = map(\(x) -> x + read_int(), xs)
fn main() = println(show(cb([1, 2, 3])))
""")
    assert [(r["code"], r["function"]) for r in report(callback)] == [("W0404", "cb")]
    fusion = ROOT / "tests/lowering/cases/ListFusion.pr"
    assert [(r["code"], r["function"]) for r in report(fusion)] == [("W0405", "trapped")]
    quiet = invoke("build", fusion, "-O2", "--no-fuse", flag, "-o", output)
    assert json.loads(quiet.stderr) == []


def check_spellings(image, work):
    """The flat spellings behave like the nested commands and stay out of help."""
    def invoke(*args):
        p = subprocess.run([image / "bin/prism", *args], cwd=work, timeout=90, capture_output=True)
        return p.returncode, p.stdout, p.stderr

    source = work / "Spelling.pr"
    source.write_text("type Box = Box(Int)\nfn grow(b : Box) =\n  let Box(n) = b\n  Box(n + 1)\n"
                      "fn main() =\n  let Box(n) = grow(Box(41))\n  println(n)\n")
    assert invoke("check", source)[0] == 0
    cases = (("output", (work / "absent",), 1), ("effect", ("main", "IO", source), 0),
             ("alloc", ("grow", source, "-O0"), 0), ("slower", (source, "--json"), 0),
             ("rebuild", (source, "--json"), 0))
    for name, args, status in cases:
        flat = f"why-{name}"
        for rest, expected in ((args, status), (("--help",), 0), (("--unknown",), 2)):
            result = invoke("why", name, *rest)
            assert result[0] == expected, (name, rest, result)
            assert invoke(flat, *rest) == result, (flat, rest)
        assert invoke("help", flat) == invoke("help", "why", name) == invoke("why", name, "--help")
    # Inherited optimization flags are forwarded from either side of the command.
    for command in (("why", "alloc"), ("why-alloc",)):
        leading = invoke("-O0", *command, "grow", source, "--json")
        assert leading == invoke(*command, "grow", source, "-O0", "--json") and leading[0] == 0
    status, top, _ = invoke("--help")
    assert status == 0 and b"\n  why " in top and b"why-" not in top


def exercise(image, work):
    check_spellings(image, work)
    check_missed(image, work)
    def cli(*args, error=None):
        p = subprocess.run([image / "bin/prism", *args], cwd=work, timeout=90,
                           text=True, capture_output=True)
        if error:
            assert p.returncode and error in p.stderr and not p.stdout, p
        else:
            assert not p.returncode, p
            return p.stdout

    def query(*args):
        result = json.loads(cli(*args, "--json"))
        evidence(result)
        return result

    ask = ROOT / "fixtures/core/Ask.pr"
    trace = query("why", "effect", "main", "Ask", ask)
    assert trace["row"] == "absent" and not trace["truncated"]
    assert [s["kind"] for s in trace["steps"]] == ["row", "handled", "call", "perform"]
    assert [s["parent"] for s in trace["steps"]] == [-1, 0, 1, 2]
    masked = work / "Masked.pr"
    masked.write_text("""effect Ask
  ask() : Int

fn masked_call() = mask<Ask>(ask())
fn main() = ()
""")
    steps = query("why", "effect", "masked_call", "Ask", masked)["steps"]
    assert [step["kind"] for step in steps] == ["row", "mask", "perform"], steps
    assert steps[2]["parent"] == steps[1]["id"]
    assert all(step["kind"] != "mask" for step in query("why", "effect", "masked_call", "ask", masked)["steps"])

    def resumption(name, label, source):
        result = query("why", "effect", name, label, source)
        assert not result["o2_truncated"]
        site, = result["o2_resumptions"]
        return (site["direct_sites"], site["tail_sites"], site["opaque_uses"],
                site["strategy"].split(".")[-1])

    cases = ROOT / "tests/lowering/cases"
    assert resumption("main", "Ask", ask) == (1, 1, 0, "DirectResume")
    assert resumption("main", "Choice", ROOT / "fixtures/core/Choice.pr") == (2, 0, 0, "DirectResume")
    assert resumption("run", "Choose", cases / "ResumeBranches.pr") == (2, 2, 0, "DirectResume")
    assert resumption("run_request", "Ask", cases / "PrefixAbort.pr") == (1, 1, 0, "KeepGuard")
    stored = work / "Stored.pr"
    stored.write_text("""effect Read
  ask() : Int

type Step = More(Int -> Step) | Done(Int)

fn main() =
  let step =
    handle ask() with
      ask() resume k => More(k)
      return x => Done(x)
  match step of
    Done(n) => println(n)
    More(f) => let _ = f(42) in println(42)
""")
    assert resumption("main", "Read", stored) == (0, 0, 1, "KeepClosure")
    assert query("why", "effect", "read_env", "Ask", ask)["row"] == "required"
    assert "read_env" in cli("why", "effect", "main", "Ask", ask)
    poly = query("why", "effect", "invoke", "Output", ROOT / "fixtures/core/CallbackRow.pr")
    assert poly["row"] == "open" and poly["steps"][1]["kind"] == "callback"
    cli("why", "effect", "missing", "Ask", ask, error="unknown function")
    src = work / "Main.pr"
    src.write_text("""effect E
  one(Int) : Int
  two(Int) : Int

fn work() : Int ! {E} = one(1) + two(2)

fn run() : Int =
  handle (handle work() with partial {
      one(x) resume k => let r = k(x + 9) in r + 1,
      return r => r
    }) with
    one(x) resume k => k(x + 99)
    two(x) resume k => k(x + 18)
    return r => r

fn main() = println(run())
""")
    partial = query("why", "effect", "run", "E", src)
    assert {"handled", "forwarded"} <= {step["kind"] for step in partial["steps"]}
    src.write_text("""type Shape = Large(Int, Int) | Small(Int)
fn shrink(x) =
  match x of
    Large(a, _) => Small(a)
    Small(a) => Small(a)
fn main() = print(shrink(Large(5, 6)))
""")
    alloc = ["why", "alloc", "shrink", src, "-O0"]
    before = cli("dump", "llvm", src, "-O0")
    report = query(*alloc)
    assert before == cli("dump", "llvm", src, "-O0")
    assert "bytes" in report["origin"]
    assert report["sites"][0]["outcome"] == "reuse_attempt"
    assert all(s["observed"] is None for s in report["sites"])
    facts = evidence(report)
    assert facts["cached"] is False
    analysis = facts["analysis"]
    assert analysis["definition"] == "shrink"
    assert analysis["lowering"]["route"] == "direct"
    assert analysis["ownership"]["eligibility"] == "proved"
    assert len(analysis["ownership"]["borrowed"]) == 1
    assert [step["pass"] for step in analysis["history"]] == ["linked"]
    assert analysis["history"][0]["first_change"] is None
    literal = ROOT / "tests/optimizer/cases/DirectLiteral.pr"
    full = ["why", "alloc", "main", literal, "-O2"]
    direct = evidence(query(*full))["analysis"]
    fallback = evidence(query(*full, "--general"))["analysis"]
    assert direct["lowering"] == {"definition": "main", "route": "direct", "reason": "proved"}
    assert fallback["lowering"]["reason"] == "forced general"
    assert direct["history"] == fallback["history"]
    changed = [step for step in direct["history"] if step["first_change"] is not None]
    assert changed[0]["pass"] == "simplify"
    assert "answer" in direct["history"][0]["facts"]["strict_calls"]
    assert "answer" not in changed[0]["facts"]["strict_calls"]
    phases = facts["ownership"]
    left, right = (phases[k]["sites"] for k in ("insert", "reuse"))
    assert len(left) == len(right) == 2
    assert len({s["origin_id"] for s in right}) == 2
    for a, b in zip(left, right, strict=True):
        assert a["origin_id"] == b["origin_id"] and a["site"] != b["site"]
        owner, lo, hi = b["origin"]
        assert owner == "shrink" and src.read_bytes()[lo:hi] == b"Small(a)"
    check_recording(image, work, src)
    # Synthetic measurements test validation and alignment without timing noise.
    profile = dict(format="prism-alloc-profile-v1", backend="prism", function="shrink",
                   input="same", output="same", target="local", clang="fixture", opt="0",
                   runtime="fixture", workload="same", samples_ns=[10, 11, 12],
                   subject=report["subject"], sites=report["sites"],
                   events=[[s["site"], 0, 1, 0] for s in report["sites"]])
    baseline, current = work / "before.json", work / "after.json"
    baseline.write_text(json.dumps(profile))
    profile["events"][0][1:] = [1, 0, 1]
    profile["samples_ns"] = [100, 110, 120]
    current.write_text(json.dumps(profile))
    site = query(*alloc, "--profile", current)["sites"][0]
    assert site["observed"]["misses"] == 1 and site["observed"]["fresh"] == 1
    compare = ["why", "slower", "shrink", current, "--against", baseline]
    diff = query(*compare)
    assert diff["timing"] == "slower samples" and diff["first_divergence"]
    assert evidence(diff)["first_site_change"] is None
    profile["sites"][0]["capacity"] += 1
    current.write_text(json.dumps(profile))
    assert evidence(query(*compare))["first_site_change"][0] == 0
    profile.update(subject="stale", output="other")
    current.write_text(json.dumps(profile))
    cli(*alloc, "--profile", current, error="stale")
    cli(*compare, error="output mismatch")

    store = work / "store"
    files = restore(store)
    names = dict(row.split("\t") for row in files["index/names"].splitlines()[1:])
    profile.update(function="leaf", definition=names["leaf"])
    baseline.write_text(json.dumps(profile))
    current.write_text(json.dumps(profile))
    lookup = ["why", "slower", "leaf", current, "--against", baseline,
              "--baseline-store", store, "--current-store", store]
    assert evidence(query(*lookup))["current_definition"]["address"] == names["leaf"]
    profile.update(definition=names["caller"])
    current.write_text(json.dumps(profile))
    cli(*lookup, error="definition mismatch")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
    print("effect, allocation, profile and evidence checks passed")
