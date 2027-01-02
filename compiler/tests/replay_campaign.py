"""Exercise the same generated guests on each host's installed debugger."""
import re


def programs(seed):
    n = seed % 89 + 1
    yield "Abort", f"""effect Stop
  never stop() : Int

fn nested() : Int ! {{Stop, IO}} =
  handle stop() with
    return x => x
    finally => println("cleanup")

fn main() =
  let answer = handle nested() with
    never stop() => {n}
    return x => x
  println(answer)
""", f"cleanup\n{n}\n"
    choices = range(1, 3 + seed % 3)
    resumes = " + ".join(f"k({i})" for i in choices)
    values = [n + i for i in choices]
    yield "Twice", f"""effect Pick
  pick() : Int

fn emit(x : Int) =
  let y = x + {n}
  println(y)
  y

fn main() =
  let result = handle emit(pick()) with
    pick() resume k => {resumes}
    return r => r
  println(result)
""", "".join(f"{v}\n" for v in [*values, sum(values)])
    yield "Fibers", f"""import Concurrent (..)

fn child() : Int ! {{Async(Int), IO}} =
  println("child")
  yield()
  {n}

fn scene() : Int ! {{Async(Int), IO}} =
  let task = fork(child)
  println("parent")
  await(task)

fn main() = println(run_async(scene))
""", f"parent\nchild\n{n}\n"


def compare(expected, actual, *, schedule=False):
    want, got = expected.splitlines(keepends=True), actual.splitlines(keepends=True)
    if len(got) > len(want):
        raise AssertionError("repeated effect")
    if len(got) < len(want):
        raise AssertionError("dropped event")
    if want != got:
        if schedule and sorted(want) == sorted(got):
            raise AssertionError("swapped schedule")
        raise AssertionError(f"output mismatch {got} != {want}")


def bindings(expected, view):
    values = re.findall(r"\by : Int = (-?\d+)", view)
    if values != expected.splitlines()[:2]:
        raise AssertionError("wrong variable")


def killed(check, observe):
    try:
        observe()
    except AssertionError as error:
        if str(error) != check:
            raise
        return
    raise AssertionError(f"surviving mutant: {check}")


def inspect(run, file, trace):
    script = "verify\ngoto 1\nlocals\ngoto 3\nlocals\nquit\n"
    view = run("exec", "debug", file, trace, stdin=script).stdout
    if not re.search(r"verified [1-9]\d* source stops", view) or "refused:" in view:
        raise AssertionError(view)
    return view


def mutants(run, work, name, source, expected):
    # Compile the mutants. Each must reach its own observation oracle.
    if name == "Abort":
        for label, body in [("repeated effect", '\n      println("cleanup")\n      println("cleanup")'),
                            ("dropped event", "()")]:
            mutant = work / "BadCleanup.pr"
            mutant.write_text(source.replace('println("cleanup")', body))
            output = run("run", mutant).stdout
            killed(label, lambda: compare(expected, output))
    elif name == "Twice":
        # Leave stdout identical while changing the visible binding.
        mutant = work / "BadScope.pr"
        mutant.write_text(source.replace("  println(y)\n  y",
                                         "  let z = y\n  let y = z + 1\n  println(z)\n  z"))
        trace = work / "wrong.trace"
        compare(expected, run("run", mutant, "--record", trace).stdout)
        view = inspect(run, mutant, trace)
        if not re.search(r"y : Int = \d+", view):
            raise AssertionError(view)
        killed("wrong variable", lambda: bindings(expected, view))
    elif name == "Fibers":
        mutant = work / "BadSchedule.pr"
        mutant.write_text(source.replace('  println("parent")', '  yield()\n  println("parent")'))
        output = run("run", mutant).stdout
        killed("swapped schedule", lambda: compare(expected, output, schedule=True))


def campaign(run, work, seed=45):
    for name, source, expected in programs(seed):
        file = work / f"{name}.pr"
        file.write_text(source)
        trace = work / f"{name}.trace"
        for mode in [("run", file), ("run", file, "--record", trace),
                     ("exec", "replay", file, trace)]:
            result = run(*mode)
            compare(expected, result.stdout, schedule=name == "Fibers")
            if result.stderr:
                raise AssertionError(result)
        view = inspect(run, file, trace)
        if name == "Twice":
            bindings(expected, view)
        for ordinal in range(1, len(expected.splitlines()) + 1):
            checkpoint = work / f"{name}-{ordinal}.kont"
            before = run("exec", "suspend", file, "--at-op", f"Console.print:{ordinal}",
                         "-o", checkpoint)
            if not checkpoint.is_file():
                raise AssertionError(f"{name} missed print {ordinal}")
            after = run("exec", "resume", file, checkpoint)
            compare(expected, before.stdout + after.stdout, schedule=name == "Fibers")
        mutants(run, work, name, source, expected)
