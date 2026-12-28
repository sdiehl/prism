"""Focused native comparisons. Cache only Rust runs matching a pinned trace."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
from shutil import copyfile, copytree, ignore_patterns, which
import subprocess
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
RUST = ROOT.parent / "prism"
CACHE = ROOT / "target/differential/reference"
BUILD_SECONDS = 60
RUN_SECONDS = 10
WORKERS = min(4, os.cpu_count() or 1)


@dataclass(frozen=True)
class Case:
    name: str
    path: Path
    expected: bytes | None = None
    generated: bool = False
    bridge_refusal: str | None = None


def language_cases(folder):
    for name in ("derive_traverse", "nul_byte", "tensor_matmul"):
        yield Case("tier/" + name, RUST / "tests/fixtures/tier_cross" / (name + ".pr"))
    # The stable bridge cannot validate a forall binder inside a data field.
    # Demand its precise diagnostic AND execute both independent LLVM paths.
    for name in ("list", "option", "rankn_church", "rankn_data_field", "rankn_rank3",
                 "rankn_relay", "rankn_return", "forall_multi", "rowforall", "rowcapture",
                 "rankn_effect_poly", "run/reflect"):
        refusal = None
        if name in ("rankn_church", "rankn_data_field"):
            refusal = "Core backend exited 1 codegen: invalid typed Core data declaration"
        yield Case("language/" + name, RUST / "tests/cases" / (name + ".pr"),
                   bridge_refusal=refusal)
    for name in ("LocalOp", "GenericVisit", "Imported"):
        yield Case("language/" + name, ROOT / "fixtures/language" / (name + ".pr"))
    for name in ("handler_partial_forward", "deriving_plate"):
        yield Case("language/" + name, RUST / "tests/cases/run" / (name + ".pr"))
    yield Case("language/higher_kind", ROOT / "fixtures/core/Forwarded.pr")
    # The deck is a package entry. Both compilers need the same source roots.
    deck = folder / "deck"
    for package in ("spectra", "typst"):
        copytree(RUST / "packages" / package / "src", deck, dirs_exist_ok=True,
                 ignore=ignore_patterns("Main.pr"))
    copyfile(RUST / "examples/spectra-deck/src/Main.pr", deck / "Main.pr")
    yield Case("language/deck", deck / "Main.pr")
    yield Case("language/imported", ROOT / "fixtures/project/Imported.pr")
    yield Case("language/variance", RUST / "tests/fixtures/language/soundness/variance_callbacks.pr")


def mutation_cases(folder, seed):
    """Mutate the saved two-shot handler and independently predict each trace."""
    original = (ROOT / "fixtures/core/Choice.pr").read_text()
    choice = "if choose() then 17 else 25"
    clause = "k(true) + k(false)"
    if original.count(choice) != 1 or original.count(clause) != 1:
        raise ValueError("Choice fixture changed, review the mutation sites")
    a, b = hashlib.sha256(str(seed).encode()).digest()[:2]
    for name, arm, answer in (
        ("Abort", str(a), a),
        ("Once", "k(false)", b),
        ("Repeat", "k(true) + k(true)", a + a),
        ("Reverse", "k(false) - k(true)", b - a),
        ("Shadow", "let x = k(true) in let x = x + k(false) in x", a + b),
    ):
        path = folder / f"Mutate{name}.pr"
        path.write_text(original.replace(choice, f"if choose() then {a} else {b}").replace(clause, arm))
        yield Case(f"mutation/{seed}/{name}", path, f"{answer}\n".encode(), generated=True)


def order_cases(folder):
    """Cross an observable callee with saturation and closure reuse."""
    for prefix in ("Direct", "Computed", "Handled"):
        computed = prefix != "Direct"
        offset = 10 if prefix == "Handled" else 0
        head = "make()" if computed else "add"
        source = (
            'fn add(x : Int, y : Int) =\n  println("apply")\n  x + y\n\n'
            if not computed else
            'fn make() =\n  println("make")\n'
            '  \\(x : Int, y : Int) -> let _ = println("apply") in x + y\n\n'
        )
        arg = 'let _ = println("arg") in 1'
        if offset:
            source = r"""effect Ask
  ask() : Int

fn make() =
  let n = handle ask() with
    ask() resume k => k(10)
    return x => x
  println("make")
  \(x : Int, y : Int) -> let _ = println("apply") in x + y + n

"""
        for count in (None, 0, 1, 2):
            trace = ["arg"] + (["make"] if computed else [])
            if count is None:
                name = prefix + "Full"
                second = 'let _ = println("second") in 2'
                body = [f"println({head}({arg}, {second}))"]
                trace.insert(1, "second")
                trace.extend(["apply", str(3 + offset)])
            else:
                name = prefix + f"Partial{count}"
                body = [f"let f = {head}({arg})", 'println("bound")']
                trace.append("bound")
                for i in range(count):
                    body.append(f"println(f({i + 2}))")
                    trace.extend(["apply", str(i + 3 + offset)])
            path = folder / f"{name}.pr"
            path.write_text(source + "fn main() =\n  " + "\n  ".join(body) + "\n")
            yield Case(name, path, ("\n".join(trace) + "\n").encode(), True)


# Keep volatile shell/session variables out of both the build and its key.
BUILD_ENV = {k: v for k, v in os.environ.items()
             if k.startswith(("PRISM_", "LLVM_")) or k in {
                 "PATH", "HOME", "CC", "SDKROOT", "DEVELOPER_DIR",
                 "MACOSX_DEPLOYMENT_TARGET", "LD_LIBRARY_PATH", "LIBRARY_PATH",
                 "CPATH", "DYLD_LIBRARY_PATH", "CFLAGS", "LDFLAGS",
             }}


def fingerprint(compiler):
    # Overapproximate the import closure of the fixed fixtures. Arbitrary
    # paths can import outside this tree and are always compared cold.
    digest = hashlib.sha256()
    cc = which(os.environ.get("PRISM_CC", "clang"))
    if not cc:
        return None
    version = subprocess.check_output([cc, "--version"], timeout=RUN_SECONDS)
    digest.update(version)
    digest.update(platform.platform().encode())
    digest.update(json.dumps(sorted(BUILD_ENV.items())).encode())
    files = [compiler, Path(__file__), ROOT / "src/Common/Refusal.pr", ROOT / "src/Reports/Problem.pr", ROOT / "prism.pr"]
    for root in (ROOT / "fixtures", RUST / "lib", RUST / "runtime"):
        files.extend(sorted(p for p in root.rglob("*") if p.is_file()))
    for path in files:
        digest.update(os.fsencode(path) + b"\0")
        with path.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                digest.update(chunk)
        digest.update(b"\0")
    return digest.digest()


def invoke(stage, command, cwd, data=b"", env=BUILD_ENV, program=False):
    timeout = RUN_SECONDS if program else BUILD_SECONDS
    try:
        result = subprocess.run(command, cwd=cwd, env=env, input=data,
                                capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"{stage} timed out after {timeout}s") from exc
    if result.returncode or (program and result.stderr):
        detail = (result.stderr or result.stdout).decode(errors="replace").strip()
        raise RuntimeError(f"{stage} exited {result.returncode} {detail}")
    return result.stdout


def compare(case, tools, folder, stamp, witness, hits):
    compiler, frontend, bridge, installed = tools
    folder.mkdir()
    empty = folder / "empty"
    empty.mkdir()
    clean = {"PATH": str(empty), "HOME": str(empty)}

    def execute(stage, binary):
        work = folder / (stage + "-run")
        work.mkdir()
        return invoke(stage, [binary], work, env={"HOME": str(work), "PATH": ""}, program=True)

    expected = case.expected
    marker = None
    if stamp and expected is not None:
        key = hashlib.sha256(stamp + case.name.encode() + b"\0" +
                             case.path.read_bytes() + b"\0" + expected)
        marker = CACHE / key.hexdigest()
    if marker is not None and marker.is_file():
        hits.append(case.name)
    else:
        ref = folder / "reference"
        invoke("reference build", [compiler, case.path, "-o", ref], folder)
        actual = execute("reference", ref)
        if expected is not None and actual != expected:
            raise RuntimeError(f"reference drift, pinned {expected!r}, got {actual!r}")
        expected = actual
        if marker:
            marker.parent.mkdir(parents=True, exist_ok=True)
            marker.touch()
    module = invoke("frontend", [frontend, "core", "--lib", RUST / "lib", case.path],
                    empty, env=clean)
    candidate = folder / "candidate"
    try:
        invoke("Core backend", [bridge, candidate], folder, module)
    except RuntimeError as exc:
        if not installed or str(exc) != case.bridge_refusal:
            raise
    else:
        if case.bridge_refusal:
            raise RuntimeError("stale bridge exception")
        actual = execute("candidate", candidate)
        if actual != expected:
            raise RuntimeError(f"reference {expected!r}\n  candidate {actual!r}")
    if installed:
        cc = os.environ.get("PRISM_CC", "clang")
        runtime = installed / "runtime"
        for route, flags in (("optimized", []), ("general", ["--general"])):
            ir = invoke(route, [installed / "bin/prism", "dump", "llvm", case.path, *flags],
                        empty, env=clean)
            binary = folder / route
            invoke("link " + route, [cc, "-Wno-override-module", "-O0", "-x", "ir", "-",
                   "-x", "none", runtime / "libprism_rt.a", runtime / "libprism_libm.a",
                   "-lm", "-pthread", "-o", binary], folder, ir)
            observed = execute(route, binary)
            if observed != expected:
                raise RuntimeError(f"reference {expected!r}, {route} {observed!r}")
    if case.expected is not None and not case.generated:
        witness(case.name, json.loads(module), bridge, folder / "invalid")


def run(compiler, bridge, frontend, fixtures, groups, witness, folder, args):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=WORKERS)
    parser.add_argument("--installed", type=Path, help="also check both installed LLVM routes")
    parser.add_argument("--mutation-seed", type=int, default=1)
    parser.add_argument("--cold", action="store_true", help="bypass reference cache")
    parser.add_argument("cases", nargs="*", help="fixture name, .pr path, or group")
    opts = parser.parse_args(args)
    if opts.jobs < 1:
        parser.error("jobs must be positive")
    tools = (Path(compiler).resolve(), frontend, Path(bridge).resolve())
    for tool in tools:
        if not tool.is_file():
            parser.error(f"missing {tool}. Run just build core-backend first")
    tools = (*tools, opts.installed.resolve() if opts.installed else None)
    start = monotonic()
    cases = {n: Case(n, path, value if isinstance(value, bytes) else f"{value}\n".encode()) for n, (path, value) in fixtures.items()}
    groups["fixtures"] = list(cases)
    mutations = list(mutation_cases(folder, opts.mutation_seed))
    groups["mutations"] = [c.name for c in mutations]
    cases.update({c.name: c for c in mutations})
    generated = list(order_cases(folder))
    groups["order"] = [c.name for c in generated]
    cases.update({c.name: c for c in generated})
    if opts.installed:
        language = list(language_cases(folder))
        groups["language"] = [c.name for c in language]
        cases.update({c.name: c for c in language})
    groups["all"] = list(cases)
    selected = {}
    for key in opts.cases or ["all"]:
        for name in groups.get(key, [key]):
            if name in cases:
                selected[name] = cases[name]
            elif Path(name).is_file() and name.endswith(".pr"):
                selected[name] = Case(name, Path(name).resolve())
            else:
                parser.error(f"unknown case {name}. Groups include {', '.join(groups)}")
    if not selected:
        parser.error("no cases selected")
    stamp = None
    if not opts.cold and any(c.expected is not None for c in selected.values()):
        stamp = fingerprint(tools[0])
    hits = []

    def check(item):
        index, case = item
        try:
            compare(case, tools, folder / str(index), stamp, witness, hits)
            return case, None
        except (RuntimeError, OSError, AssertionError, subprocess.TimeoutExpired) as exc:
            return case, str(exc) or repr(exc)

    failures = 0
    with ThreadPoolExecutor(opts.jobs) as pool:
        for case, error in pool.map(check, enumerate(selected.values())):
            if error:
                failures += 1
                print(f"FAIL {case.name} {error}", flush=True)
                if case.generated:
                    print(case.path.read_text())
            else:
                print(f"PASS {case.name}", flush=True)
    print(f"{len(selected) - failures}/{len(selected)} matched, {len(hits)} cached references, "
          f"{monotonic() - start:.2f}s")
    if failures:
        raise SystemExit(1)
