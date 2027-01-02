"""Compare installed CLI surfaces and bounded executable witnesses, independently."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from parity import commands

TIMEOUT = 90
# Prioritize by the subsystem that can supply a behavioral witness.
GROUPS = (
    ("source tools", "fmt explain lint docs index", "Compare output, diagnostics and file mutations on a temporary project."),
    ("semantic graph", "store patch lineage why-output diff", "Cross-read a reference store and check identities after reopening."),
    ("execution", "exec run repl", "Replay a pinned trace and compare output, status and suspension state."),
    ("packages", "pkg clean config", "Compare lock changes and offline resolution in disposable project copies."),
    ("compiler", "check dump build report verify why why-alloc why-slower", "Compare diagnostics and artifact bytes on valid and rejected inputs."),
    ("project tests", "bootstrap test", "Exercise a passing and failing project and verify the exit status."),
    ("search", "search synth", "Compare ranked results and typecheck each candidate."),
)


def plan(path):
    for owner, roots, witness in GROUPS:
        if path.partition(" ")[0] in roots.split():
            return owner, witness
    return "unclassified", "Assign an owner and add a behavioral witness."


SERVICE = """import Wire (..)
import Json (..)
type Service = Service { port: Int } deriving (Serialize, Stable, ToJson)
fn config() = Service { port = 8080 }
"""

WITNESSES = (
    ("search", "type-query", ("search", "(Int) -> Int", "--in", "Main.pr", "--json", "--limit", "3"),
     "pub fn triple_plus(a : Int) : Int = a * 3 + 1\nfn main() = println(triple_plus(13))\n"),
    ("synth", "hole", ("synth", "--at-hole", "answer", "Main.pr", "--limit", "3", "--json"),
     "fn add(x : Int, y : Int) : Int = ?answer\n"),
    ("config check", "profile", ("config", "check", "Main.pr", "--json"), SERVICE),
    ("config eval", "wire", ("config", "eval", "Main.pr", "--json"), SERVICE),
    ("config eval", "json", ("config", "eval", "Main.pr", "--json", "--format", "json"), SERVICE),
    ("config eval", "invalid", ("config", "eval", "Main.pr", "--json"), "fn config() = 42\n"),
    ("explain", "known-code", ("explain", "E9999"), ""),
    ("explain", "invalid", ("explain", "bogus"), ""),
    ("fmt", "formatted", ("fmt", "--stdout", "Main.pr"), "fn main()=println(42)\n"),
    ("fmt", "invalid", ("fmt", "--check", "Main.pr"), "fn main()=println(42)\n"),
    ("check", "valid", ("check", "Main.pr"), "fn main() = println(42)\n"),
    ("check", "invalid", ("check", "Main.pr"), 'fn main() = 1 + "text"\n'),
    ("check", "unknown-option", ("check", "--unknown-option", "Main.pr"), "fn main() = ()\n"),
    ("build", "executable", ("build", "-o", "out"), "fn main() = println(42)\n"),
    ("build", "invalid", ("build", "-o", "out"), 'fn main() = 1 + "text"\n'),
    ("dump", "core", ("dump", "core", "Main.pr"), "fn main() = println(42)\n"),
    ("dump", "unknown-phase", ("dump", "unknown", "Main.pr"), "fn main() = ()\n"),
)
# The reference compiler reads this too, and its license is a string.
MANIFEST = """import Json (FromJson, JStr)
import Project (..)

fn config() : Project =
  { project("sample", "0.1.0")
  | authors = ["Prism"]
  , maintainers = ["Prism"]
  , license = from_json(JStr("MIT")) ?? project("", "").license
  , entry = "src/Main.pr"
  }
"""


def digest(data):
    return sha256(data).hexdigest()


def identity(tool):
    files = [tool]
    if tool.name == "prism" and tool.with_name("compiler").is_file():
        files += [tool.with_name("compiler"), tool.with_name("frontend")]
    hashes = {}
    for path in files:
        h = sha256()
        with path.open("rb") as f:
            for block in iter(lambda: f.read(1024 * 1024), b""):
                h.update(block)
        hashes[path.name] = h.hexdigest()
    return hashes


def options(text):
    # Preserve the complete declaration including defaults and value grammar.
    found = {}
    for line in text.splitlines():
        match = re.match(r"^\s+(?:-\w,\s+)?(--[a-z0-9-]+)", line)
        if match:
            found[match[1]] = line.strip()
    return found


def run(argv, cwd):
    env = dict(PATH=os.defpath + os.pathsep + os.environ.get("PATH", ""),
               LC_ALL="C", TZ="UTC", HOME=str(cwd), TMPDIR=str(cwd))
    return subprocess.run(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=TIMEOUT)


def inventory(tool, cwd):
    pages = {}
    leaves = commands(tool, cwd, runner=run, pages=pages)
    return {path: dict(leaf=path in leaves, options=options(text), help=text)
            for path, text in pages.items()}


def observation(p, root):
    record = dict(status=p.returncode)
    for key in ("stdout", "stderr"):
        data = getattr(p, key).replace(os.fsencode(root), b"<work>")
        record[key] = digest(data)
        record[key + "_preview"] = data[:512].decode(errors="replace")
    return record


def core_observation(raw):
    """Recognize only the complete print-literal-and-newline witness, modulo binder IDs."""
    text = re.fullmatch(rb"fn main\(\) =\s+return (-?\d+) to (t@\d+)\s+"
                        rb"print \2 to t@\d+\s+print_nl\s*", raw)
    if text:
        return int(text[1])
    try:
        doc = json.loads(raw)
        if doc["schema"] != "prism.typed-core/1":
            return None
        fn, = doc["functions"]
        tokens = fn["tokens"]
        unit = ["Source", "Unit", "Extend", "IO", 0, "Empty"]
        number, binder = tokens[21:23]
        if (type(number) is int and isinstance(binder, str) and binder
                and tokens == ["main", 0, *unit, "Bind", *unit, "Io", "Print", 1,
                               "Source", "Int", "Int", number, binder, "Source", "Unit",
                               "Identity", *unit, "Io", "PrintNl", 0, 0, 0, *unit, 0]):
            return number
    except (ValueError, KeyError, TypeError):
        pass
    return None


def execute(tool, label, args, source):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args[0] == "build":
            (root / "prism.pr").write_text(MANIFEST)
            (root / "src").mkdir()
            (root / "src/Main.pr").write_text(source)
        else:
            (root / "Main.pr").write_text(source)
        inputs = {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}
        p = run([tool, *args], root)
        out = root / "out"
        record = dict(command=observation(p, root), artifact=out.is_file())
        record["inputs_intact"] = all(path.is_file() and not path.is_symlink()
                                      and path.read_bytes() == raw for path, raw in inputs.items())
        if label == "core":
            record["printed_integer"] = core_observation(p.stdout)
        if args[0] == "config":
            try:
                status = json.loads(p.stderr if p.returncode or label != "profile" else p.stdout)
                if isinstance(status, dict):
                    record["config"] = status
            except (ValueError, UnicodeError):
                pass
        if args[0] == "build":
            sidecar = root / "out.prl"
            record["sidecar"] = sidecar.is_file()
            if record["sidecar"]:
                record["verified"] = run([tool, "lineage", "verify", sidecar.name], root).returncode == 0
            # Progress lines are presentation. Preserve the raw digest too.
            record["build_output"] = digest(re.sub(rb"(?m)^  compiling [^\n]*\n", b"", p.stdout))
        if label == "executable" and p.returncode == 0 and out.is_file():
            record["run"] = observation(run([out], root), root)
            if record.get("verified"):
                out.write_bytes(b"changed executable")
                refused = run([tool, "lineage", "verify", sidecar.name], root)
                record["detects_change"] = (refused.returncode == 1 and b"out" in refused.stderr
                                            and (b"changed" in refused.stderr or b"mismatch" in refused.stderr))
        return record


def meaningful(label, record):
    p = record["command"]
    if not record.get("inputs_intact", True) or (p["status"] and record.get("sidecar")):
        return False
    if label in ("invalid", "unknown-option", "unknown-phase"):
        return (0 < p["status"] < 128 and not record["artifact"]
                and p["stderr"] != digest(b""))
    if p["status"]:
        return False
    if label in ("wire", "profile", "json"):
        try:
            status = record["config"]
            if status["schema"] != "prism-config-status-v1" or not status["recipe"]:
                return False
            if label == "profile":
                return status["status"] == "checked" and "value" not in status
            if status["projection"] != label or status["kind"] != "ConfigEval":
                return False
            if label == "wire":
                return status["output_shape"] in p["stdout_preview"]
            return json.loads(p["stdout_preview"]) == {"port": 8080}
        except (KeyError, ValueError, TypeError):
            return False
    if label in ("type-query", "hole"):
        try:
            rows = json.loads(p["stdout_preview"])
            if label == "type-query":
                return [r["name"] for r in rows] == ["triple_plus", "abs", "exit"]
            row, = rows
            return (row["hole"] == "answer" and row["expected"] == "Int"
                    and [c["expression"] for c in row["candidates"]] == ["x", "y", "0"])
        except (KeyError, TypeError, ValueError):
            return False
    if label == "formatted":
        return not record["artifact"] and p["stdout"] == digest(b"fn main() = println(42)\n")
    if label == "known-code":
        return not record["artifact"] and p["stdout_preview"].startswith("E9999: ")
    if label == "executable":
        result = record.get("run", {})
        return (result.get("status") == 0 and result["stdout"] == digest(b"42\n")
                and result["stderr"] == digest(b""))
    return not record["artifact"] and (label != "core" or record.get("printed_integer") == 42)


def behavioral_verdict(label, left, right):
    """Do not infer program equivalence from two nonempty IR dumps."""
    if not meaningful(label, left):
        return "blocked"
    if not meaningful(label, right):
        return "failed"
    a_result, b_result = left["command"], right["command"]
    if a_result["status"] != b_result["status"]:
        return "different"
    if not a_result["status"] and label not in ("wire", "json"):
        # The reference may warn about unused candidates in the synthetic hole.
        if a_result["stderr"] != b_result["stderr"]:
            if (label != "hole" or "unused binding" not in a_result["stderr_preview"]
                    or b_result["stderr"] != digest(b"")):
                return "different"
    if label in ("profile", "wire", "json"):
        a, b = left["config"], right["config"]
        # Recipes bind compiler-specific Core. Counts depend on the evaluator.
        private = {"recipe", "steps_consumed", "codec_steps"}
        if {k: v for k, v in a.items() if k not in private} != {k: v for k, v in b.items() if k not in private}:
            return "different"
        for status in (a, b):
            if not re.fullmatch("[0-9a-f]{64}", status["recipe"]):
                return "different"
            if label != "profile" and not (0 < status.get("steps_consumed", 0) <= status.get("step_budget", 0)
                                           and status.get("codec_steps", 0) > 0):
                return "different"
        if label != "profile" and left["command"]["stdout"] != right["command"]["stdout"]:
            return "different"
        return "passed"
    if label == "core":
        return "passed"
    if label == "executable":
        if not all(r.get("sidecar") and r.get("verified") and r.get("detects_change") for r in (left, right)):
            return "failed"
        return "passed" if (left["run"] == right["run"]
                            and left["build_output"] == right["build_output"]) else "different"
    if label in ("invalid", "unknown-option", "unknown-phase"):
        if label == "unknown-option" and "--unknown-option" not in right["command"]["stderr_preview"]:
            return "different"
        if "config" in left:
            code = left["config"].get("code")
            if not code or not right.get("config", {}).get("message"):
                return "different"
            # Errors must describe the selected entry. A generated codec
            # failure can leak the install path even when the code matches.
            if left["config"] != right["config"]:
                return "different"
            return "passed" if left["command"]["stdout"] == right["command"]["stdout"] else "different"
        # Require the same diagnostic family when the reference supplies one.
        def codes(record):
            return set(re.findall(r"\bE[0-9]{4}\b", record["command"]["stderr_preview"]))
        if codes(left) != codes(right):
            return "different"
        if "E1022" in codes(left) and not all(word in b_result["stderr_preview"]
                                               for word in ("Int", "String", "Main.pr:1:")):
            return "different"
        if "build_output" in left:
            return "passed" if left["build_output"] == right["build_output"] else "different"
        return "passed" if left["command"]["stdout"] == right["command"]["stdout"] else "different"
    return "passed" if left["command"]["stdout"] == right["command"]["stdout"] else "different"


def project_lineage(tool):
    """The successor also binds the package when there are no dependencies."""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "prism.pr").write_text(MANIFEST)
        (root / "src").mkdir()
        (root / "src/Main.pr").write_text("import Value (number)\nfn main() = println(number())\n")

        def build(number):
            (root / "src/Value.pr").write_text(f"pub fn number() = {number}\n")
            run([tool, "build", "-o", "out"], root).check_returncode()
            graph = json.loads((root / "out.prl").read_bytes())
            shown = run([tool, "lineage", "show", "out", "--json"], root)
            shown.check_returncode()
            if graph["variant"] != "build" or json.loads(shown.stdout) != graph:
                raise ValueError("lineage show did not reproduce the build sidecar")
            return {node["kind"]: node["id"] for node in graph["nodes"]}

        initial = build(5)
        if initial != build(5):
            raise ValueError("unstable build lineage")
        edited = build(6)
        if initial["source-root"] == edited["source-root"]:
            raise ValueError("import change missing from source root")
        for key in ("stdlib-root", "package-root"):
            if initial[key] != edited[key]:
                raise ValueError(f"import change moved {key}")
        return dict(initial=initial, edited=edited)


def compare(reference, installed):
    with TemporaryDirectory() as tmp:
        left, right = (inventory(tool, Path(tmp)) for tool in (reference, installed))
    inherited = set(left[""]["options"])
    rows = []
    for path, page in left.items():
        peer = right.get(path)
        declared = bool(peer and page["leaf"] == peer["leaf"])
        # Patch verbs are positional in the installed driver. Never assume
        # their argument contracts agree with the reference command tree.
        verb = path.removeprefix("patch ")
        positional = (path.startswith("patch ") and
                      re.search(r"\b" + re.escape(verb) + r"\b", right.get("patch", {}).get("help", "")))
        args = set(page["options"])
        actual = set(peer["options"]) if peer else set()
        owner, witness = plan(path)
        rows.append(dict(path=path, owner=owner, acceptance=witness, leaf=page["leaf"],
                         status="partial" if declared or positional else "missing",
                         help=[*path.split(), "--help"], positional=bool(positional),
                         missing_inherited=sorted((args-actual) & inherited),
                         missing_local=sorted(args-actual-inherited),
                         missing_options=sorted(args-actual), added_options=sorted(actual-args),
                         shared_options=sorted(args & actual)))
    cases = []
    for path, label, argv, source in WITNESSES:
        a = execute(reference, label, argv, source)
        installed_argv = (*argv, "--json") if label == "core" else argv
        b = execute(installed, label, installed_argv, source)
        status = ("blocked" if not meaningful(label, a) else
                  "verified" if a == b and meaningful(label, b) else "different")
        cases.append(dict(path=path, witness=label, argv=argv, installed_argv=installed_argv,
                          source=source, status=status,
                          behavior=behavioral_verdict(label, a, b),
                          differences=[k for k in ("status", "stdout", "stderr")
                                       if a["command"][k] != b["command"][k]],
                          reference=a, installed=b,
                          both_meet_expectation=meaningful(label, a) and meaningful(label, b)))
    for row in rows:
        path = row["path"]
        sample = [case for case in cases if case["path"] == path]
        row["behavior"] = (dict(Counter(case["behavior"] for case in sample)) or None)
        if (sample and all(case["status"] == "verified" for case in sample)
                and left[path] == right.get(path)):
            row["status"] = "verified"
    for tool in ("reference", "installed"):
        recipes = {r[tool].get("config", {}).get("recipe") for r in cases
                   if r["witness"] in ("profile", "wire", "json")}
        if len(recipes) != 1 or None in recipes:
            raise ValueError(f"inconsistent configuration identity for {tool}")
    backlog = {}
    for row in rows:
        if row["leaf"] and row["status"] != "verified":
            group = backlog.setdefault(row["owner"], dict(missing=[], partial=[], acceptance=row["acceptance"]))
            group[row["status"]].append(row["path"])
    return dict(schema="prism.cli-comparison/1", backlog=backlog, reference=identity(reference),
                installed=identity(installed), commands=rows, witnesses=cases,
                installed_only=sorted(right.keys()-left.keys()),
                pages=dict(reference=left, installed=right),
                leaf_counts=Counter(r["status"] for r in rows if r["leaf"]),
                behavior_counts=Counter(r["behavior"] for r in cases),
                witness_counts=Counter(r["status"] for r in cases))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "installed", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--strict", action="store_true", help="fail if any gap remains")
    parser.add_argument("--gate", action="store_true", help="require bounded behavioral agreement")
    opts = parser.parse_args()
    result = compare(opts.reference.resolve(strict=True), opts.installed.resolve(strict=True))
    if opts.gate:
        result["project_lineage"] = project_lineage(opts.installed.resolve(strict=True))
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    opts.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["leaf_counts"], result["witness_counts"], result["behavior_counts"])
    if opts.gate:
        missing = [row["path"] for row in result["commands"] if row["status"] == "missing"]
        if missing:
            raise SystemExit(f"Missing commands: {missing}")
        lost = [(row["path"], row["missing_local"]) for row in result["commands"]
                if row["missing_local"]]
        if lost:
            raise SystemExit(f"Missing command-specific options: {lost}")
        # MLIR was explicitly retired at handover. Keep it in the inventory.
        inherited = [(row["path"], option) for row in result["commands"] if row["leaf"]
                     for option in row["missing_inherited"]
                     if (row["path"], option) != ("build", "--mlir")]
        if inherited:
            raise SystemExit(f"Missing inherited options: {inherited}")
        failed = [(c["path"], c["witness"], c["behavior"]) for c in result["witnesses"]
                  if c["behavior"] != "passed"]
        if failed:
            raise SystemExit(f"CLI behavior regressions: {failed}")
    if opts.strict and (any(r["status"] != "verified" for r in result["commands"] if r["leaf"])
                        or any(r["status"] != "verified" for r in result["witnesses"])):
        raise SystemExit(1)
