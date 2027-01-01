"""Compare reused compiler results with isolated clean builds across edits.

Every scenario builds with --reuse-core in one long-lived workspace. After
each edit, checks, diagnostics, Core, program output, execution traces and
executable bytes must match a build that shares no state with it. The expected
verdict, diagnostic and output of each step are written by hand, so two
compilers that are wrong in the same way still fail.

The runner also tests itself. A small build cache stands in front of the
compiler. With its full key it must pass every scenario. With one input left
out of the key, or with failures hidden, the comparison must object. Each such
history is reduced, saved and replayed:

    python3 tests/invalidation.py IMAGE [--output DIR]
    python3 tests/invalidation.py IMAGE --generate SEED --output DIR
    python3 tests/invalidation.py IMAGE --against OTHER_IMAGE  # baseline comparison only
    python3 tests/invalidation.py IMAGE --compare OTHER_IMAGE  # also run all cache checks
    python3 tests/invalidation.py IMAGE --replay DIR/fault.json
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
import errno
import hashlib
from itertools import count
import json
import os
from pathlib import Path
import re
from random import Random
import resource
import shutil
import signal
import subprocess
import tempfile
from time import monotonic, sleep

from reuse_receipt import HITS, clear_history, hit, miss, receipt, verify

ENTRY = "Main.pr"
APP = "app"
TRACE = "trace"
LIBRARY_MODULE = "std/Data/Answer.pr"
WORKERS = 4
TIMEOUT = 120


@dataclass(frozen=True)
class Expect:
    """A program's output, or its first error: a code, a file and the text there.

    An error without a source position names part of its message instead."""
    output: str = ""
    code: str = ""
    file: str = ""
    at: str = ""


@dataclass(frozen=True)
class Step:
    name: str
    files: dict
    expect: Expect | None = None
    flags: tuple = ()
    library: str = ""
    imports: dict = field(default_factory=dict)


def says(*lines):
    return Expect(output="".join(f"{line}\n" for line in lines))


def history(files, *edits):
    """Apply (name, {file: (old, new)}, expectation, options) in order."""
    steps = []
    for name, changes, expect, *options in edits:
        files = dict(files)
        for file, (old, new) in changes.items():
            assert files[file].count(old) == 1, (name, file, old)
            files[file] = files[file].replace(old, new)
        steps.append(Step(name, files, expect, **(options[0] if options else {})))
    return steps


CHAIN = {
    "Main.pr": "import Middle (value)\nfn main() = println(value() + 1)\n",
    "Middle.pr": "import Leaf (answer)\npub fn value() = answer()\n",
    "Leaf.pr": "fn private_value() = 41\npub fn answer() = private_value()\n",
}
LAYOUT = {
    "Main.pr": """\
import Leaf (..)

fn main() =
  println(if Low < High then "rising" else "falling")
  println(label(Low))
  match pair() of
    Pair { left = a, right = b } => println(a * 10 + b)
""",
    "Leaf.pr": """\
pub type Level = Low | High deriving (Eq, Ord, Show)

pub class Label(a)
  label : (a) -> String

pub instance labelLevel : Label(Level)
  fn label(_x) = "one"

pub type Pair = Pair { left : Int, right : Int }

pub fn pair() = Pair { left = 4, right = 2 }
""",
}
INT_FIELD = "left : Int }\n\npub fn pair() = Pair { left = 4"
STRING_FIELD = 'left : String }\n\npub fn pair() = Pair { left = "4"'
CYCLE = {
    "Main.pr": "import Ping (ping)\nfn main() = println(ping(4))\n",
    "Ping.pr": "import Pong (pong)\npub fn ping(n) = if n == 0 then 1 else pong(n - 1)\n",
    "Pong.pr": "import Ping (ping)\npub fn pong(n) = if n == 0 then 0 else ping(n - 1)\n",
}
EFFECT = {
    "Main.pr": """\
effect Tick
  tick() : Int

fn twice() = tick() + tick()

fn main() =
  let n = handle twice() with
    tick() resume k => k(10) + k(11)
    return x => x
  println(n)
""",
}
LIBRARY = {"Main.pr": "import Data.Answer (answer)\nfn main() = println(answer())\n"}
LIBRARIES = {"one": "pub fn answer() = 1\n", "two": "pub fn answer() = 2\n"}
UNBOUND = Expect(code="E2000", file="Leaf.pr", at="absent")

SCENARIOS = {
    "checked import": history(
        {"Main.pr": "import Leaf (plus)\nfn main() = println(plus(41))\n",
         "Leaf.pr": "pub fn plus(x : Int) : Int = x + 1\n"},
        ("initial", {}, says(42), dict(imports=miss("Leaf.plus"))),
        ("consumer", {"Main.pr": ("41", "11")}, says(12), dict(imports=hit("Leaf.plus"))),
        ("provider", {"Leaf.pr": ("+ 1", "+ 2")}, says(13), dict(imports=miss("Leaf.plus"))),
        ("undo", {"Leaf.pr": ("+ 2", "+ 1")}, says(12), dict(imports=hit("Leaf.plus"))),
    ),
    "layout": history(
        CHAIN,
        ("initial", {}, says(42)),
        ("repeat", {}, says(42)),
        ("comment", {"Leaf.pr": ("fn private", "-- moved\n\nfn private")}, says(42)),
        ("error", {"Leaf.pr": ("= 41", "= absent")}, UNBOUND),
        ("shifted error", {"Leaf.pr": ("-- moved\n", "-- moved\n\n\n")}, UNBOUND),
    ),
    "private body": history(
        CHAIN,
        ("initial", {}, says(42), dict(imports=miss("Middle.value"))),
        ("private value", {"Leaf.pr": ("41", "57")}, says(58), dict(imports=hit("Middle.value"))),
        ("public body", {"Leaf.pr": ("= private_value()", "= private_value() * 2")}, says(115),
         dict(imports=hit("Middle.value"))),
        ("undo", {"Leaf.pr": (" * 2", "")}, says(58)),
    ),
    "declarations": history(
        LAYOUT,
        ("initial", {}, says("rising", "one", 42)),
        ("constructor order", {"Leaf.pr": ("Low | High", "High | Low")}, says("falling", "one", 42)),
        ("instance", {"Leaf.pr": ('"one"', '"two"')}, says("falling", "two", 42)),
        ("field order", {"Leaf.pr": ("left : Int, right : Int", "right : Int, left : Int")},
         says("falling", "two", 42)),
        ("field type", {"Leaf.pr": (INT_FIELD, STRING_FIELD)}, Expect(code="E3012", file="Main.pr", at="a * 10")),
        ("field repair", {"Leaf.pr": (STRING_FIELD, INT_FIELD)}, says("falling", "two", 42)),
        ("missing instance", {"Leaf.pr": ('pub instance labelLevel : Label(Level)\n  fn label(_x) = "two"\n', "")},
         Expect(code="E3012", file="Main.pr", at="label")),
    ),
    "recursive group": history(
        CYCLE,
        ("initial", {}, says(1), dict(imports={"Ping.ping": "bypass: no published contract"})),
        ("far member", {"Pong.pr": ("ping(n - 1)", "ping(n - 1) + 5")}, says(11),
         dict(imports={"Pong.pong": "bypass: no published contract"})),
        ("near member", {"Ping.pr": ("then 1", "then 2")}, says(12)),
        ("type", {"Pong.pr": ("then 0", "then false")}, Expect(code="check", at="Pong.pong, Ping.ping: type mismatch")),
    ),
    "configuration": history(
        EFFECT,
        ("initial", {}, says(84)),
        ("effect convention", {}, says(84), dict(flags=("--general",))),
        ("Core level", {}, says(84), dict(flags=("-O0",))),
        ("backend", {}, says(84), dict(flags=("--backend", "native"))),
        ("return", {}, says(84)),
        ("target", {}, Expect(code="build", at="runtime archives"),
         dict(flags=("--target", "x86_64-apple-macosx13"))),
    ),
    "library": history(
        LIBRARY,
        ("initial", {}, says(1), dict(library="one", imports=miss("Data.Answer.answer"))),
        ("other library", {}, says(2), dict(library="two", imports=miss("Data.Answer.answer"))),
        ("return", {}, says(1), dict(library="one", imports=hit("Data.Answer.answer"))),
    ),
    "repair": history(
        CHAIN,
        ("initial", {}, says(42)),
        ("break", {"Leaf.pr": ("41", "absent")}, UNBOUND),
        ("repair", {"Leaf.pr": ("absent", "57")}, says(58)),
        ("syntax", {"Leaf.pr": ("57", "(")}, Expect(code="E7100", file="Leaf.pr", at="")),
        ("undo", {"Leaf.pr": ("(\n", "41\n")}, says(42)),
    ),
}

# Each fault leaves out one input, or hides a failed compile. The field is the
# first observation that must disagree in the named scenario.
FAULTS = {
    "inlined-body": "private body",
    "transitive-import": "recursive group",
    "source-layout": "layout",
    "constructor-order": "declarations",
    "convention": "configuration",
    "level": "configuration",
    "backend": "configuration",
    "target": "configuration",
    "library": "library",
    "failure": "repair",
}
FLAG_FAULTS = {"convention": "--general", "level": "-O0", "backend": "--backend", "target": "--target"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def environment(home, checks, library):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("PRISM_") or k == "PRISM_CC"}
    env.update(HOME=str(home), PRISM_CHECK_CACHE=str(checks), XDG_CACHE_HOME="")
    if library:
        env["PRISM_LIB"] = str(library)
    return env


@dataclass(frozen=True)
class Outcome:
    status: int
    stdout: bytes
    stderr: bytes
    files: dict = field(default_factory=dict)


class Compiler:
    """Run the installed driver. Files named in `made` are its products."""

    def __init__(self, exe, *, reuse_core=False):
        self.exe = exe
        self.reuse_core = reuse_core
        self.reused = set()

    def __call__(self, args, step, cwd, env, made=()):
        for name in made:
            # A failed command must never be credited with an older product.
            if (cwd / name).exists():
                (cwd / name).rename(cwd / f"{name}.previous")
        warm = self.reuse_core and args[0] == "build"
        if warm:
            clear_history(cwd / "imports")
            args = ("build", "--reuse-core", str(cwd / "imports"), *args[1:])
        done = subprocess.run([self.exe, *args], cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              capture_output=True, timeout=TIMEOUT)
        if warm and not done.returncode:
            if step.imports:
                verify(cwd / "imports", step.imports)
            if "--save-temps" in step.flags:
                for row in receipt(cwd / "imports")["modules"]:
                    self.reused.update(name for name, action in row["decisions"].items() if action in HITS)
        files = {name: (cwd / name).read_bytes() for name in made if (cwd / name).is_file()}
        return Outcome(done.returncode, done.stdout, done.stderr, files)


class Recalled:
    """Share real results between runs where only the seeded cache is on trial."""

    def __init__(self, compiler):
        self.compiler, self.known = compiler, {}

    def __call__(self, args, step, cwd, env, made=()):
        args = tuple(a for a in args if a != "--no-cache")
        key = json.dumps([args, step.files, step.library], sort_keys=True)
        if key not in self.known:
            done = self.compiler(args, step, cwd, env, made)
            text = done.stdout.replace(env["HOME"].encode(), b"$HOME")
            self.known[key] = Outcome(done.status, text, done.stderr, done.files)
        return self.known[key]


def imports(files, start=ENTRY):
    """The entry followed by its import closure in discovery order."""
    found = [start]
    for name in found:
        for module in re.findall(r"^import (\S+)", files[name], re.M):
            file = f"{module}.pr"
            if file in files and file not in found:
                found.append(file)
    return found


class Cached:
    """A command cache whose key can omit one real input."""

    def __init__(self, compiler, fault=None):
        self.compiler, self.fault = compiler, fault
        self.entries, self.latest = {}, {}

    def sources(self, files):
        names = imports(files)
        if self.fault == "transitive-import":
            names = [ENTRY, *(n for n in names if n in {f"{m}.pr" for m in re.findall(
                r"^import (\S+)", files[ENTRY], re.M)})]
        for name in names:
            text = files[name]
            if self.fault == "inlined-body" and name != ENTRY:
                text = re.sub(r"^((?:pub )?fn [^=\n]*)=.*$", r"\1", text, flags=re.M)
            elif self.fault == "source-layout":
                text = "\n".join(line for line in text.splitlines()
                                 if line and not line.startswith("--"))
            elif self.fault == "constructor-order":
                text = re.sub(r"= (\w+ \| \w+)", lambda m: str(sorted(m[1].split(" | "))), text)
            yield name, text

    def key(self, args, step):
        dropped = FLAG_FAULTS.get(self.fault)
        kept, skip = [], False
        for arg in args:
            if arg == dropped:
                skip = arg in ("--backend", "--target")
            elif skip:
                skip = False
            else:
                kept.append(arg)
        library = "" if self.fault == "library" else LIBRARIES.get(step.library, "")
        return json.dumps([kept, library, list(self.sources(step.files))])

    def __call__(self, args, step, cwd, env, made=()):
        key = self.key(args, step)
        if key not in self.entries:
            result = self.compiler(args, step, cwd, env, made)
            if self.fault == "failure":
                if result.status:
                    result = self.latest.get(args, result)
                self.latest[args] = result
            self.entries[key] = result
        return self.entries[key]


def diagnostics(raw, home):
    raw = raw.replace(home.encode(), b"$HOME")
    return [(d["code"], d["primary"] and (d["primary"]["file"], d["primary"]["start"],
                                          d["primary"]["end"]), d["message"])
            for d in json.loads(raw)]


def execute(path, data):
    path.write_bytes(data)
    path.chmod(0o755)
    # A concurrent fork can briefly inherit the writer before exec closes
    # it. ETXTBSY means the program never started, so retry only that launch.
    deadline = monotonic() + 1
    while True:
        try:
            done = subprocess.run([path], capture_output=True, timeout=TIMEOUT)
            return [done.returncode, done.stdout.decode(), done.stderr.decode()]
        except OSError as error:
            if error.errno != errno.ETXTBSY or monotonic() >= deadline:
                raise
            sleep(0.01)


OBSERVATIONS = ("check", "diagnostics", "build", "output", "core", "lowered", "trace", "executable")


def observe(compiler, step, cwd, env, *, reuse, last=OBSERVATIONS[-1]):
    """Return named observations in the order they should be explained."""
    for old in cwd.glob("*.pr"):
        old.unlink()
    for name, text in step.files.items():
        (cwd / name).write_text(text)
    level = tuple(f for f in step.flags if f in ("--general", "-O0"))
    run = lambda *args, made=(): compiler(args, step, cwd, env, made)
    build = None

    def built():
        nonlocal build
        products = (APP,)
        if "--save-temps" in step.flags:
            products += (APP + ".core", APP + ".lowered", APP + ".ll")
        build = run("build", "--json", *step.flags, ENTRY, "-o", APP, made=products)
        if build.status and not build.stdout:
            return [build.status, build.stderr.decode(errors="replace")]
        return [build.status, diagnostics(build.stdout, env["HOME"]) if build.status else []]

    def checked():
        done = run("check", *(() if reuse else ("--no-cache",)), ENTRY)
        return [done.status, done.stdout.decode(), done.stderr.decode()]

    def traced():
        done = run("run", *level, ENTRY, "--record", TRACE, made=(TRACE,))
        return [done.status, done.stdout.decode(), sha(done.files.get(TRACE, b""))]

    observers = {
        "check": checked,
        "diagnostics": lambda: diagnostics(run("check", "--json", ENTRY).stdout, env["HOME"]),
        "build": built,
        "output": lambda: execute(cwd / "launched", build.files[APP]),
        "core": lambda: run("dump", *level, "core", "--json", ENTRY).stdout.decode(),
        "lowered": lambda: sha(run("dump", *level, "lowered", ENTRY).stdout),
        "trace": traced,
        "executable": lambda: sha(build.files[APP]),
    }
    seen = {}
    for name in OBSERVATIONS[:OBSERVATIONS.index(last) + 1]:
        if name in ("check", "diagnostics", "build") or build.status == 0:
            seen[name] = observers[name]()
    # A separate dump can be correct even if the build reused stale IR.
    if "--save-temps" in step.flags and build is not None and not build.status:
        for suffix in (".core", ".lowered", ".ll"):
            product = build.files.get(APP + suffix)
            seen["build" + suffix] = sha(product) if product else None
    return json.loads(json.dumps(seen))


def semantic(core):
    """Core without source positions, with fresh names numbered by first use."""
    names = {}
    text = re.sub(r'"span":\[\d+,\d+\]', "", core)
    return re.sub(r"@\d+", lambda m: names.setdefault(m[0], f"@{len(names)}"), text)


def disagreement(clean, reused, fields=None):
    for name in fields or dict.fromkeys([*clean, *reused]):
        if clean.get(name) != reused.get(name):
            return name
    return None


def verdict(name, clean, reused):
    source = "check" if name in ("check", "diagnostics") else "build"
    return [name, clean[source][0], reused[source][0]]


class Laboratory:
    """Own the libraries, the clean oracle and every scratch directory."""

    def __init__(self, image, root):
        self.root, self.ids = root, count()
        self.exe = image / "bin/prism"
        self.oracle, self.known = Compiler(self.exe), {}
        self.recalled = Recalled(self.oracle)
        self.home = self.fresh("home")
        version = subprocess.run([self.exe, "check", ENTRY], cwd=self.seed_project(), capture_output=True,
                                 env=environment(self.home, self.fresh("checks"), None))
        assert version.returncode == 0, version
        unpacked = next(self.home.glob(".cache/prism/embedded/*/lib"), image / "lib")
        self.libraries = {"": None}
        for name, text in LIBRARIES.items():
            self.libraries[name] = shutil.copytree(unpacked, root / f"library-{name}")
            (self.libraries[name] / LIBRARY_MODULE).write_text(text)

    def fresh(self, kind):
        path = self.root / f"{kind}-{next(self.ids)}"
        path.mkdir()
        return path

    def seed_project(self):
        path = self.fresh("work")
        (path / ENTRY).write_text("fn main() = ()\n")
        return path

    def clean(self, step):
        """Observe a step with a new project and no receipts."""
        key = json.dumps([step.files, step.flags, step.library], sort_keys=True)
        if key not in self.known:
            self.known[key] = self.isolated(self.oracle, step)
        return self.known[key]

    def isolated(self, compiler, step, **options):
        env = environment(self.home, self.fresh("checks"), self.libraries[step.library])
        return observe(compiler, step, self.fresh("work"), env, reuse=False, **options)

    def replay(self, compiler, steps, fields=None):
        """Yield (step, clean, reused, first differing field) for one history."""
        home, checks, work = self.fresh("home"), self.fresh("checks"), self.fresh("work")
        for step in steps:
            env = environment(home, checks, self.libraries[step.library])
            reused = observe(compiler, step, work, env, reuse=True)
            clean = self.clean(step)
            yield step, clean, reused, disagreement(clean, reused, fields)

    def shrinks(self, fault, steps, reason):
        """Look only as far as the failing observation, with shared results."""
        cache, checks, work = Cached(self.recalled, fault), self.fresh("checks"), self.fresh("work")
        for step in steps:
            env = environment(self.home, checks, self.libraries[step.library])
            reused = observe(cache, step, work, env, reuse=True, last=reason[0])
            clean = self.isolated(self.recalled, step, last=reason[0])
            name = disagreement(clean, reused)
            if name:
                return verdict(name, clean, reused) == reason
        return False

    def failure(self, compiler, steps):
        """Describe the first disagreement without step names or messages."""
        for _, clean, reused, name in self.replay(compiler, steps):
            if name:
                return verdict(name, clean, reused)
        return None


def expected(step, seen):
    """Check one clean observation against the answer written in the scenario."""
    want = step.expect
    if not want.code:
        assert seen["check"][0] == seen["build"][0] == 0, (step.name, seen)
        assert seen["output"] == [0, want.output, ""], (step.name, seen["output"])
        assert seen["trace"][:2] == [0, want.output], (step.name, seen["trace"])
        return
    assert seen["build"][0] != 0 and "output" not in seen, (step.name, seen)
    if want.code == "build":
        assert seen["check"][0] == 0 and want.at in seen["build"][1][0][2], (step.name, seen)
        return
    assert seen["check"][0] != 0, (step.name, seen)
    code, primary, message = seen["diagnostics"][0]
    if not want.file:
        assert code == want.code and want.at in message, (step.name, seen)
        return
    assert code == want.code and primary and Path(primary[0]).name == want.file, (step.name, seen)
    text = step.files[want.file].encode()[primary[1]:primary[2] + 1].decode()
    assert not want.at or text.startswith(want.at), (step.name, text)


def survival(before, after):
    if "core" not in before or "core" not in after:
        return "no Core"
    if before["core"] == after["core"]:
        return "same Core"
    return "same Core apart from positions" if semantic(before["core"]) == semantic(after["core"]) else "new Core"


def scenario(lab, compiler, name):
    """Require agreement with clean builds and with the written answers."""
    report, before = [], {}
    for step, clean, reused, field_name in lab.replay(compiler, SCENARIOS[name]):
        expected(step, clean)
        assert field_name is None, (name, step.name, field_name, clean, reused)
        report.append(f"  {step.name}: {survival(before, clean)}")
        before = clean
    return "\n".join([name, *report])


def generate(seed):
    """Compose edits in a seeded order. Evaluate the expected answer independently."""
    rng = Random(seed)
    left, right, delta, scale = rng.sample(range(2, 100), 4)
    files = {
        "Leaf.pr": f"fn base() = {left}\npub fn answer() = base()\n",
        "Other.pr": f"pub fn answer() = {right}\n",
        "Middle.pr": "import Leaf as A\nimport Other as B\npub fn value() = A.answer()\n",
        ENTRY: f"import Middle (value)\nfn main() = println(value() * {scale})\n",
    }
    initial = Step("initial", files.copy(), says(left * scale))
    yield initial
    provider, effect = "Leaf", False
    edits = ["body", "caller", "redirect", "effect", "rename", "comment"]
    rng.shuffle(edits)
    for edit in edits:
        if edit == "body":
            left += delta
            files["Leaf.pr"] = files["Leaf.pr"].replace(f"= {left - delta}\n", f"= {left}\n")
        elif edit == "caller":
            scale += 1
            files[ENTRY] = files[ENTRY].replace(f"* {scale - 1}", f"* {scale}")
        elif edit == "redirect":
            provider = "Other"
            files["Middle.pr"] = files["Middle.pr"].replace("A.answer()", "B.answer()")
        elif edit == "effect":
            effect = True
            files["Middle.pr"] = files["Middle.pr"].replace("value() = ", 'value() = let _ = println("tick") in ')
        elif edit == "rename":
            files["Leaf.pr"] = files["Leaf.pr"].replace("base()", "offset()")
        else:
            files["Middle.pr"] = "-- shifted source positions\n" + files["Middle.pr"]
        value = (left if provider == "Leaf" else right) * scale
        yield Step(edit, files.copy(), says("tick", value) if effect else says(value))
    # Break a reachable binding, then repair the type and both consumers together.
    bad = files | {"Other.pr": "pub fn answer() = absent\n"}
    yield Step("unbound", bad, Expect(code="E2000", file="Other.pr", at="absent"))
    files["Other.pr"] = "pub fn answer() = true\n"
    files[ENTRY] = "import Middle (value)\nfn main() = println(value())\n"
    yield Step("new interface", files.copy(), says("tick", "true"))
    yield Step("undo", initial.files, initial.expect)


def campaign(lab, seed, output):
    flags = ("--backend", "llvm", "--save-temps")
    steps = [replace(step, flags=flags) for step in generate(seed)]
    worker = Compiler(lab.exe, reuse_core=True)
    print(f"Generated edit seed {seed}", flush=True)
    for index, (step, clean, warm, name) in enumerate(lab.replay(worker, steps)):
        if name:
            reason = verdict(name, clean, warm)
            output.mkdir(parents=True, exist_ok=True)
            path = output / f"edits-{seed}.json"
            # Save before trying reductions. A timeout must leave a replayable history.
            reduced = steps[:index + 1]
            save(path, "generated", reason, reduced)
            for i in reversed(range(index)):
                candidate = reduced[:i] + reduced[i + 1:]
                if lab.failure(worker, candidate) == reason:
                    reduced = candidate
                    save(path, "generated", reason, reduced)
            raise AssertionError((step.name, reason, "replay with --replay", str(path)))
        expected(step, clean)
        if not step.expect.code:
            assert all(clean.get("build" + ext) for ext in (".core", ".lowered", ".ll")), step.name
        print(f"  {step.name}: clean and warm agree", flush=True)
    local = {name for name in worker.reused if name.split(".")[0] + ".pr" in steps[0].files}
    assert local, f"seed {seed} exercised no project reuse"
    print(f"Reused {len(local)} project definitions")


def smaller(steps):
    """Offer histories with one step, one file or one source line removed."""
    for i in range(len(steps)):
        if len(steps) > 1:
            yield steps[:i] + steps[i + 1:]
    for name in sorted({n for s in steps for n in s.files if n != ENTRY}):
        yield [Step(s.name, {k: v for k, v in s.files.items() if k != name}, None, s.flags, s.library)
               for s in steps]
    for name in sorted({n for s in steps for n in s.files}):
        for line in dict.fromkeys(x for s in steps for x in s.files.get(name, "").splitlines()):
            yield [Step(s.name, {k: "".join(x + "\n" for x in v.splitlines() if k != name or x != line)
                                 for k, v in s.files.items()}, None, s.flags, s.library) for s in steps]


def minimize(lab, fault, steps, reason):
    """Greedily shrink while the same observation fails in the same way."""
    while True:
        for candidate in smaller(steps):
            if lab.shrinks(fault, candidate, reason):
                steps = candidate
                break
        else:
            return steps


def save(path, fault, reason, steps):
    rows = [dict(asdict(s), expect=None) for s in steps]
    path.write_text(json.dumps(dict(fault=fault, reason=reason, steps=rows), indent=2) + "\n")


def load(path):
    data = json.loads(path.read_text())
    steps = []
    for row in data["steps"]:
        # Older reductions included the old stderr expectation. Replay compares results.
        row.pop("import_action", None)
        steps.append(Step(**dict(row, flags=tuple(row["flags"]))))
    return data["fault"], data["reason"], steps


def challenge(lab, fault, output):
    """Catch one seeded fault, reduce it and prove that the file replays."""
    steps = SCENARIOS[FAULTS[fault]]
    reason = lab.failure(Cached(lab.recalled, fault), steps)
    assert reason, f"{fault} escaped"
    path = output / f"{fault}.json"
    save(path, fault, reason, minimize(lab, fault, steps, reason))
    replay(lab, path)
    _, _, reduced = load(path)
    lines = sum(len(text.splitlines()) for text in reduced[-1].files.values())
    return f"{fault}: {reason[0]} differs, {len(reduced)} steps, {lines} lines"


def replay(lab, path):
    fault, reason, steps = load(path)
    if fault == "generated":
        assert reason and lab.failure(Compiler(lab.exe, reuse_core=True), steps) == reason, path
        return
    assert lab.failure(Cached(lab.oracle, fault), steps) == reason, path
    # The same history must pass without the fault.
    assert lab.failure(Cached(lab.oracle), steps) is None, path
    assert lab.failure(lab.oracle, steps) is None, path


def limited(size, full):
    """Let a process write this many bytes to one file, then kill it or fail the write."""
    def apply():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN if full else signal.SIG_DFL)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_FSIZE, (size, resource.RLIM_INFINITY))
    return apply


class Project:
    """One workspace with its own receipts and unpacked compiler resources."""

    def __init__(self, lab, files):
        self.exe, self.work = lab.exe, lab.fresh("work")
        self.home, self.checks = lab.fresh("home"), lab.fresh("checks")
        self.env = environment(self.home, self.checks, None)
        self.write(files)

    def write(self, files):
        for name, text in files.items():
            (self.work / name).write_text(text)

    def run(self, *args, limit=None, full=False):
        done = subprocess.run([self.exe, *args], cwd=self.work, env=self.env, capture_output=True,
                              timeout=TIMEOUT, preexec_fn=None if limit is None else limited(limit, full))
        return done.returncode, done.stderr.decode()

    def check(self, entry=ENTRY, **limits):
        return self.run("check", "--stats", entry, **limits)

    def receipt(self):
        path, = (p for p in self.checks.iterdir() if p.is_file())
        return path


COLD = (0, "check full cold\n")
HIT = (0, "check hit\n")


def damaged_receipts(lab):
    """A damaged receipt means a full check, and a failed writer changes nothing."""
    project = Project(lab, CHAIN)
    assert project.check() == COLD
    place = project.receipt()
    good = place.read_bytes()
    assert project.check() == HIT
    middle = len(good) // 2
    damage = {
        "empty": b"", "truncated": good[:middle], "last byte": good[:-1], "extended": good + b"\n",
        "checksum": bytes([good[0] ^ 1]) + good[1:],
        "header": good.replace(b"Leaf", b"Lean", 1),
        "body": good[:-2] + bytes([good[-2] ^ 1]) + good[-1:],
    }
    for name, data in damage.items():
        assert data != good, name
        place.write_bytes(data)
        assert project.check() == COLD, name
        assert place.read_bytes() == good, name
    project.write({"Leaf.pr": CHAIN["Leaf.pr"].replace("fn private", "-- moved\nfn private")})
    for size in (0, 1, middle, len(good) - 1):
        for full in (False, True):
            status, message = project.check(limit=size, full=full)
            assert status != 0 or full, (size, message)
            assert place.read_bytes() == good, (size, full, status, message)
    status, message = project.check()
    assert status == 0 and "hit" not in message and place.read_bytes() != good, message
    assert project.check() == HIT
    return "damaged receipts, killed receipt writers and a full disk"


def misplaced_receipt(lab):
    """A sound receipt filed under another entry must not vouch for it."""
    project = Project(lab, dict(CHAIN, **{"Other.pr": "fn main() = ()\n"}))
    assert project.check() == COLD
    sound = project.receipt().read_bytes()
    project.receipt().unlink()
    assert project.check("Other.pr") == COLD
    project.receipt().write_bytes(sound)
    project.write({"Other.pr": "fn main() = println(absent)\n"})
    status, message = project.check("Other.pr")
    assert status != 0 and "E2000" in message, message
    return "misplaced receipts"


def interrupted_products(lab):
    """Kill unpacking and linking. Later commands must match a clean build."""
    step = SCENARIOS["private body"][0]
    project = Project(lab, step.files)
    build = ("build", ENTRY, "-o", APP)
    if not (lab.exe.parent / "frontend").exists():
        for size in (0, 1, 1 << 14):
            assert project.check(limit=size)[0] != 0, size
            assert not list(project.home.glob(".cache/prism/embedded/*-*")), size
    assert project.check() == COLD
    project.write({"Leaf.pr": step.files["Leaf.pr"].replace("41", "1")})
    assert project.run(*build)[0] == 0
    app = project.work / APP
    older = app.read_bytes()
    project.write(step.files)
    left = set()
    for size in (0, 1, len(older) // 2, len(older) - 1):
        assert project.run(*build, limit=size)[0] != 0, size
        assert not app.exists() or app.read_bytes() == older, size
        left.add("previous" if app.exists() else "absent")
    assert project.run(*build)[0] == 0
    assert sha(app.read_bytes()) == lab.clean(step)["executable"]
    return f"killed unpacking and linking (failed links left the output {', '.join(sorted(left))})"


def interrupted_store(lab):
    """A generation published by a failed writer would block every later one."""
    project = Project(lab, SCENARIOS["private body"][0].files)
    root = project.work / "objects"
    produce = ("store", "produce", root, ENTRY)
    assert project.check() == COLD

    def generations():
        found = [p for p in root.glob("*") if not p.name.startswith(".")]
        return {p.relative_to(root).as_posix(): p.read_bytes()
                for top in found for p in top.rglob("*") if p.is_file()}

    for size in (0, 1, 64, 200):
        for full in (False, True):
            status, message = project.run(*produce, limit=size, full=full)
            assert status != 0 and not generations(), (size, full, status, message)
    assert project.run(*produce)[0] == 0
    good = generations()
    assert good and project.run(*produce)[0] == 0 and generations() == good
    largest = max((name for name in good if "/objects/" in name), key=lambda name: len(good[name]))
    (root / largest).write_bytes(good[largest][:-1])
    namespace = largest.split("/")[0]
    for command in (("store", "read", root / namespace, "main"), produce):
        assert project.run(*command)[0] != 0, command
    return "killed store writers, a full disk and a corrupt object"


def against(lab, image, pool):
    """Compare a different compiler release on the parts both must agree on."""
    other = Compiler(image / "bin/prism")

    def compare(name):
        for step, clean, seen, field_name in lab.replay(other, SCENARIOS[name], ("diagnostics", "output")):
            expected(step, seen)
            assert field_name is None, (name, step.name, field_name, clean, seen)
    list(pool.map(compare, SCENARIOS))
    print(f"{len(SCENARIOS)} scenarios agree with {image}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("image", type=Path)
    parser.add_argument("--output", type=Path, help="keep the reduced reproducers here")
    comparison = parser.add_mutually_exclusive_group()
    comparison.add_argument("--compare", type=Path, help="also compare the clean answers to a pinned image")
    comparison.add_argument("--against", type=Path, help="compare with an independent compiler image")
    comparison.add_argument("--generate", type=int, metavar="SEED", help="test one generated edit history")
    comparison.add_argument("--replay", type=Path, help="replay one saved reproducer")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(WORKERS) as pool:
        lab = Laboratory(args.image.resolve(), Path(tmp).resolve())
        if args.generate is not None:
            return campaign(lab, args.generate, args.output or Path("target/invalidation"))
        if args.replay:
            replay(lab, args.replay)
            return print(f"{args.replay} reproduces")
        if args.against:
            return against(lab, args.against.resolve(), pool)
        output = args.output or lab.fresh("faults")
        output.mkdir(parents=True, exist_ok=True)
        warm = Compiler(lab.exe, reuse_core=True)
        for line in pool.map(lambda name: scenario(lab, warm, name), SCENARIOS):
            print(line)
        if args.compare:
            against(lab, args.compare.resolve(), pool)
        list(pool.map(lambda name: scenario(lab, Cached(lab.recalled), name), SCENARIOS))
        print("A complete cache key passes every scenario")
        for line in pool.map(lambda fault: challenge(lab, fault, output), FAULTS):
            print(line)
        for test in (damaged_receipts, misplaced_receipt, interrupted_products, interrupted_store):
            print(f"Survived {test(lab)}")


if __name__ == "__main__":
    main()
