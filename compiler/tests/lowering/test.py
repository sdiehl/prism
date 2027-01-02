"""End-to-end native comparisons with independent effect lowering."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
import os
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(TESTS.parent / "scripts"), str(TESTS / "backend"), str(TESTS / "differential"),
                str(TESTS.parent / "benches")]
from build import ROOT, RUST, DRIVER, FRONT, COMPILER, build
from runtime import CC, RUNTIME, libraries
from rc_audit import counters, measure
import abi
import check_passes
import check as backend
import core
import native


def prepare():
    check_passes.check()
    abi.check()
    libraries()
    build()


def candidate(*args):
    p = subprocess.run([DRIVER, *args], capture_output=True, timeout=600, check=True,
                       env={**os.environ, "PRISM_FRONTEND": str(FRONT)})
    return p.stdout


def dump(phase, source, general):
    """One phase of a program, in the optimized or the general step convention."""
    return candidate(phase, *(["--general"] if general else []), "--lib", RUST / "lib", source)


def bodies(name, general):
    data = dump("lowered", core.fixture(name), general)
    return {f["name"]: f["body"] for f in json.loads(data)["core"]["fns"]}


def contains(node, key):
    if isinstance(node, dict):
        return key in node or any(contains(x, key) for x in node.values())
    return isinstance(node, list) and any(contains(x, key) for x in node)


def direct_resume(node):
    if isinstance(node, dict):
        if "Call" in node and node["Call"][0] == "$lower.resume":
            return node["Call"][1][0] != {"Var": "answer"}
        return any(direct_resume(x) for x in node.values())
    return isinstance(node, list) and any(direct_resume(x) for x in node)


def names_in(node, kind):
    if isinstance(node, dict):
        if kind in node:
            yield node[kind][0]
        for child in node.values():
            yield from names_in(child, kind)
    elif isinstance(node, list):
        for child in node:
            yield from names_in(child, kind)


def calls(node):
    return names_in(node, "Call")


def callback_engagement():
    case = TESTS / "lowering/cases/Callbacks.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        for name in ("captured_read", "suspended"):
            if "Data.List.map" not in calls(fs[name]):
                raise RuntimeError(f"unsafe callback specialization in {name}")
        changed, = calls(fs["changed"])
        # The fast entry can call the worker directly. The callback changes
        # inside that worker, where the recursive call still needs a frame.
        if "changing" not in calls(fs[changed]) or "$lower.bind" not in names_in(fs[changed], "Ctor"):
            raise RuntimeError("recursive callback replacement lost its step boundary")
        arities = {f["name"]: len(f["params"]) for f in data["core"]["fns"]}
        for captures, name in enumerate(("closed", "captured", "from_pattern")):
            worker, = calls(fs[name])
            if worker == "Data.List.map" or worker not in calls(fs[worker]):
                raise RuntimeError(f"expected a recursive worker for {name}")
            target, = [n for n in calls(fs[worker]) if n != worker]
            if arities[target] != captures + 1 or arities[worker] != captures + 1:
                raise RuntimeError(f"unexpected capture count for {name}")
            result = fs[target]
            while "Binds" in result:
                result = result["Binds"][-1]
            if ("Prim" in result) == general:
                raise RuntimeError(f"unexpected calling convention for {name}")


def callback_slots():
    case = TESTS / "lowering/cases/CallbackSlots.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        first, second = calls(fs["repeated"])
        if first == "walk" or first != second or first not in calls(fs[first]):
            raise RuntimeError("expected one shared recursive callback worker")
        left, right = calls(fs["local_calls"])
        if left != right or contains(fs["local_calls"], "App"):
            raise RuntimeError("expected two direct calls to the lifted callback")
        if list(calls(fs["escaping"])) != ["walk"]:
            raise RuntimeError("stored callback must preserve the original call")


def walk_engagement():
    case = TESTS / "lowering/cases/WalkReplay.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        for entry, command in (("Data.List.foldl", "$lower.fold"), ("Data.List.map", "$lower.map")):
            body = fs[entry]
            if (command in names_in(body, "Ctor")) == general or contains(body, "Lam") != general:
                raise RuntimeError(f"unexpected list continuation in {entry}, general={general}")


def list_engagement():
    case = TESTS / "lowering/cases/ListCallbacks.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        for name in ("named", "nested"):
            transform, select, fold = calls(fs[name])
            for worker in (transform, select, fold):
                edges = set(calls(fs[worker]))
                if worker not in edges or len(edges) != 2 or contains(fs[worker], "App"):
                    raise RuntimeError(f"expected recursive list worker with direct callback in {name}")
        if ("Call" in fs["accumulate"]) == general:
            raise RuntimeError("a tail fold should run directly only on the fast route")


def fold_engagement():
    case = TESTS / "lowering/cases/ListFolds.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        for entry, name in (("size", "length"), ("either", "any"), ("every", "all")):
            worker = "$list." + name
            if list(calls(fs[entry])) != [worker] or worker not in calls(fs[worker]):
                raise RuntimeError(f"missing specialized list loop in {entry}")
        if list(calls(fs["generic"])) != ["Data.Foldable.length"]:
            raise RuntimeError("specialized a dynamically selected Foldable instance")


def order_allowance():
    # Exhaust the shared worker budget with distinct String wrappers.
    # The Int lookup can only reach its recursive walk through another wrapper.
    pads = 85
    lines = ["import Data.Map (map_lookup_default, map_empty)"]
    for i in range(pads):
        lines.extend([
            f"fn wrap{i}(k : t, xs : Map(t, Int)) : Int given Ord(t) = map_lookup_default(k, {i}, xs)",
            f"fn early{i}(k : String, xs : Map(String, Int)) = wrap{i}(k, xs)",
        ])
    lines.extend(["fn late(k : Int, xs : Map(Int, Int)) = map_lookup_default(k, 42, xs)",
                  "fn main() ="])
    lines.extend(f'  println(early{i}("a", map_empty))' for i in range(pads))
    lines.append("  println(late(4, map_empty))")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "OrderPressure.pr"
        path.write_text("\n".join(lines) + "\n")
        fs = {f["name"]: f for f in json.loads(dump("lowered", path, False))["core"]["fns"]}
        wrapper, = calls(fs["late"]["body"])
        lookup, = calls(fs[wrapper]["body"])
        if len(fs[wrapper]["params"]) != 3 or len(fs[lookup]["params"]) != 2 or lookup not in calls(fs[lookup]["body"]):
            raise RuntimeError("late map lookup retained its comparison callback")


def recursive_allowance():
    # Fill the ordinary budget with nonrecursive calls before the two walks.
    # The last pad must fall back so the test actually reaches the reserve.
    pads = 60
    lines = ["import Data.List (filter, foldl)",
             "fn apply(f : (Int) -> Int, n : Int) = f(n)"]
    lines.extend(f"fn pad{i}(n : Int) = apply(\\(x) -> x + n + x + n + x + n + x + n + x + n + {i}, n)"
                 for i in range(pads))
    lines.extend([r"fn choose(xs : List(Int), n : Int) = filter(\(x) -> x > n, xs)",
                  r"fn reduce(xs : List(Int), n : Int) = foldl(\(a, b) -> a + b + n, 0, xs)",
                  "fn main() ="])
    lines.extend(f"  println(pad{i}(1))" for i in range(pads))
    lines.append("  println(reduce(choose([1, 2, 3], 1), 1))")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Pressure.pr"
        path.write_text("\n".join(lines) + "\n")
        bodies = walk_workers(path, ("choose", "reduce"), False)
        if "apply" in calls(bodies["pad0"]) or "apply" not in calls(bodies[f"pad{pads - 1}"]):
            raise RuntimeError("expected only early one-off workers to fit")


def walk_workers(path, entries, general):
    fs = {f["name"]: f["body"] for f in json.loads(dump("lowered", path, general))["core"]["fns"]}
    for entry in entries:
        worker, = calls(fs[entry])
        if worker not in calls(fs[worker]) or contains(fs[worker], "App"):
            raise RuntimeError(f"indirect callback in recursive worker for {entry}")
    return fs


def polymorphic_walks():
    case = TESTS / "lowering/cases/PolyWalk.pr"
    for general in (False, True):
        walk_workers(case, ("count", "backwards", "retain"), general)


def fusion_engagement():
    case = TESTS / "lowering/cases/ListFusion.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        for name in ("folded", "mapped"):
            worker, = calls(fs[name])
            edges = list(calls(fs[worker]))
            if edges.count(worker) != 1 or len(set(edges)) != 3:
                raise RuntimeError(f"expected one traversal with both callbacks in {name}")
        for name in ("trapped", "shared", "ordered"):
            if len(list(calls(fs[name]))) != 2:
                raise RuntimeError(f"unsafe fusion in {name}")


def constructor_engagement():
    # Driver dumps exercise O1. Ask for O2 explicitly to check the two
    # recursive loops and keep the general convention as a negative control.
    case = TESTS / "lowering/cases/ConstructorLoops.pr"
    for general in (False, True):
        mode = "machine-save-general" if general else "machine-save"
        report = subprocess.check_output([FRONT, mode, "--opt", "2", "--lib", RUST / "lib", case])
        _, lowered, _ = report.split(b"\n", 2)
        fs = {f["name"]: f["body"] for f in json.loads(lowered)["core"]["fns"]}
        # Find a private, tail-recursive text join reached by a separate
        # recursive collector. Do not depend on generated worker names.
        joins = {n for n, body in fs.items()
                 if list(calls(body)) == [n] and "Concat" in names_in(body, "StrBuiltin")}
        collects = any(n in calls(body) and joins.intersection(calls(body))
                       for n, body in fs.items() if n not in joins)
        if collects == general:
            raise RuntimeError("expected private text fold only on the fast route")
        if "repeated" not in calls(fs["repeated"]):
            raise RuntimeError("observed recursive answer cannot become an accumulator")
        workers = list(calls(fs["suspended"]))
        if general:
            if not any(n in calls(fs[n]) and contains(fs[n], "App") for n in workers):
                raise RuntimeError("suspending callback lost its general worker")
        elif not any("$lower.map" in names_in(fs[n], "Ctor") for n in workers):
            raise RuntimeError("suspending callback lost its map continuation")
        select, = calls(fs["select"])
        for entry in ("climb", select):
            if general:
                if entry not in calls(fs[entry]):
                    raise RuntimeError("general route unexpectedly transformed")
                continue
            loop, = calls(fs[entry])
            finish, *edges = calls(fs[loop])
            if loop not in edges or finish == loop or list(calls(fs[finish])) != [finish]:
                raise RuntimeError(f"missing tail recursion or private reversal in {entry}")


def ordering_engagement():
    case = TESTS / "lowering/cases/MapOrder.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f["body"] for f in data["core"]["fns"]}
        lookup, = calls(fs["numbers"])
        insert, = calls(fs["insert"])
        # The historical library inserts recursively. The current wrapper
        # starts a tail-recursive descent with an empty path.
        path = "Data.Map.rebuild_insert" in fs

        def recursive_worker(name):
            if path and name not in calls(fs[name]):
                name, = calls(fs[name])
            if name not in calls(fs[name]) or name.startswith("Data.Map."):
                raise RuntimeError("missing specialized recursive map worker")
            return name

        worker = recursive_worker(insert)
        if list(calls(fs["texts"])) != [lookup] or recursive_worker(lookup) != lookup:
            raise RuntimeError("missing payload-polymorphic lookup worker")
        if ("Call" in fs["numbers"]) == general:
            raise RuntimeError("lookup lost its calling convention")
        if path:
            if ("Call" in fs["insert"]) == general or "Data.Map.rebuild_insert" not in calls(fs[worker]):
                raise RuntimeError("insert lost its tail-recursive path worker")
        # The historical worker recurses below map_balance, but insert
        # itself tail-calls that worker. Only general lowering transfers.
        elif general:
            if fs["insert"].get("Return", {}).get("Ctor", [None])[0] != "$lower.transfer":
                raise RuntimeError("general insert did not transfer to its worker")
        elif fs["insert"].get("Call", [None])[0] != worker:
            raise RuntimeError("insert did not directly call its worker")
        integer, = calls(fs["integers"])
        if integer in (lookup, "Data.Map.map_lookup") or integer not in calls(fs[integer]):
            raise RuntimeError("inlined integer comparison stayed indirect")
        # A user-defined ordering can specialize only with its own comparator.
        # Its lookup and insert must never reuse the canonical String workers.
        reverse = set(calls(fs["descending"])) - {"Data.Map.map_empty"}
        workers = {recursive_worker(w) for w in reverse}
        if (len(reverse) != 2 or len(workers) != 2 or workers.intersection((lookup, worker))
                or any("$instance.backwards.cmp" not in calls(fs[w]) for w in workers)):
            raise RuntimeError("custom ordering lost its named comparison")


def key_order_engagement():
    case = TESTS / "lowering/cases/MapKeys.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f for f in data["core"]["fns"]}
        workers = set()
        for entry in ("ints", "descending", "pairs", "nested"):
            worker, = calls(fs[entry]["body"])
            if (worker in workers or len(fs[worker]["params"]) != 2
                    or worker not in calls(fs[worker]["body"])):
                raise RuntimeError(f"{entry} lost its distinct dictionary-free lookup")
            workers.add(worker)
            if not general and entry in ("ints", "pairs"):
                comparison, = set(calls(fs[worker]["body"])) - {worker}
                body = fs[comparison]["body"]
                if contains(body, "App") or contains(body, "Thunk"):
                    raise RuntimeError(f"{entry} still dispatches a comparison indirectly")


def forwarded_order_engagement():
    case = TESTS / "lowering/cases/ForwardOrder.pr"
    for general in (False, True):
        data = json.loads(dump("lowered", case, general))
        fs = {f["name"]: f for f in data["core"]["fns"]}

        def sole_call(name):
            target, = calls(fs[name]["body"])
            return target

        # Follow the actual edges, including the closure under foldl. No
        # assumptions about generated names or the order of definitions.
        wrapper = sole_call("first")
        default = sole_call(wrapper)
        lookup = sole_call(default)
        if (wrapper != sole_call("second") or wrapper == sole_call("descending")
                or [len(fs[n]["params"]) for n in (wrapper, default, lookup)] != [3, 3, 2]
                or lookup not in calls(fs[lookup]["body"])):
            raise RuntimeError("comparison did not propagate through both wrappers")
        reverse = sole_call(sole_call(sole_call("descending")))
        if "$instance.reversed.cmp" not in calls(fs[reverse]["body"]):
            raise RuntimeError("forwarding changed the selected dictionary")
        pairs = sole_call("from_pairs")
        nested = set(calls(fs[pairs]["body"])) - {"Data.List.foldl"}
        insert, = nested
        path = "Data.Map.rebuild_insert" in fs
        worker = sole_call(insert) if path else insert
        if (len(fs[pairs]["params"]) != 1 or len(fs[insert]["params"]) != 3
                or len(fs[worker]["params"]) != (4 if path else 3)
                or worker not in calls(fs[worker]["body"])):
            raise RuntimeError("captured comparison stayed indirect")


def lookup_engagement():
    case = TESTS / "lowering/cases/LookupLoans.pr"
    for general in (False, True):
        fs = {f["name"]: f for f in json.loads(dump("lowered", case, general))["core"]["fns"]}
        target, = calls(fs["lookup_number"]["body"])
        if list(calls(fs["lookup_text"]["body"])) != [target]:
            raise RuntimeError("same comparator needs one payload-polymorphic worker")
        if len(fs[target]["params"]) != 2 or target not in calls(fs[target]["body"]):
            raise RuntimeError("lookup retained an unused callback or lost its recursion")
        for name in ("lookup_number", "lookup_text"):
            if "Data.Map.map_lookup" in calls(fs[name]["body"]):
                raise RuntimeError("comparison stayed indirect")


def late_engagement():
    source = TESTS / "optimizer/cases/Sharing.pr"
    document = json.loads(dump("lowered", source, False))
    if document.pop("late", None) is not True:
        raise RuntimeError("optimized capture lost its late pass policy")
    with TemporaryDirectory() as folder:
        capture = Path(folder) / "input.lowered"

        def additions(fields):
            capture.write_text(json.dumps(fields))
            ir = candidate("emit", capture)
            body = ir.split(b"define i64 @prismfn_twice(", 1)[1].split(b"\n}", 1)[0]
            return body.count(b"call i64 @prism_rt_int_add(")

        if (additions(document), additions(dict(document, late=False)),
                additions(dict(document, late=True))) != (2, 2, 1):
            raise RuntimeError("expected only late simplification to share the addition")
        capture.write_text(json.dumps(dict(document, late="true")))
        try:
            candidate("emit", capture)
        except subprocess.CalledProcessError as error:
            if b"invalid late optimization policy" not in error.stderr:
                raise
        else:
            raise RuntimeError("accepted an invalid late policy")


def handler_budget(work):
    cases = [(RUST / "tests/cases/run/deep_effect_recursion.pr", b"100000\n"),
             (core.fixture("Cell"), b"42\n"), (core.fixture("Cleanup"), b"0\n")]
    ir = work / "threaded.ll"
    for source, output in cases:
        expected = dict(status=0, stdout=output.hex(), stderr="", files={})
        for mode in ("machine", "machine-general"):
            ir.write_bytes(subprocess.check_output(
                [FRONT, mode, "--opt", "2", "--lib", RUST / "lib", source], timeout=90))
            stats = measure(ir, RUNTIME, source, expected, allocations=True)
            if mode == "machine" and (stats["cells allocated"] or stats["calls"]):
                raise RuntimeError(f"{source.name} reached allocation or RC: {stats}")


def handler_engagement():
    def functions(case, general):
        mode = "lowered-general" if general else "lowered"
        source = TESTS / "lowering/cases" / (case + ".pr")
        raw = subprocess.check_output([FRONT, mode, "--opt", "2", "--lib", RUST / "lib", source],
                                      timeout=90)
        return {f["name"]: f["body"] for f in json.loads(raw)["core"]["fns"]}

    for case, count in (("OffsetReplay", 2), ("OffsetFallback", 0)):
        fast = functions(case, False)
        slow = functions(case, True)
        workers = set(fast) - set(slow)
        if len(workers) != count:
            raise RuntimeError(f"{case}: expected {count} offset workers, got {workers}")
        for worker in workers:
            if list(calls(fast[worker])) != [worker] or contains(fast[worker], "App"):
                raise RuntimeError(f"{case}: offset worker reentered the driver")

    for case, name in (("StateReplay", "action"), ("UnwindOrder", "abandoned")):
        for general in (False, True):
            variants = functions(case, general)
            if ("$lower.install" in names_in(variants[name], "Ctor")) != general:
                raise RuntimeError(f"{case}: unexpected state handler route in {name}")
            if case == "UnwindOrder" and "$lower.install" not in names_in(variants["resumed"], "Ctor"):
                raise RuntimeError("cleanup removed despite a live resumption")

    for case in ("ThreadReader", "ThreadState"):
        fast = functions(case, False)
        slow = functions(case, True)
        worker, arguments = fast["run"]["Call"]
        if set(fast) - set(slow) != {worker} or len(arguments) != 2:
            raise RuntimeError(f"{case}: expected one shared worker with an environment")
        if list(calls(fast[worker])) != [worker] or contains(fast[worker], "App"):
            raise RuntimeError(f"{case}: recursive worker reentered the driver")
        if "$lower.install" not in names_in(slow["run"], "Ctor"):
            raise RuntimeError(f"{case}: forced general bypassed the handler")
    for case, names in (("ThreadFallback", ["changed", "protected"]),
                        ("ThreadEscape", ["$lower.main"])):
        fast = functions(case, False)
        if any("$lower.install" not in names_in(fast[n], "Ctor") for n in names):
            raise RuntimeError(f"{case}: specialized a noncanonical handler")


def named_tail_engagement(general):
    mutual = TESTS / "lowering/cases/NamedTail.pr"
    entries = json.loads(dump("lowered", mutual, general))["core"]["fns"]
    ir = dump("llvm", mutual, general)
    for entry, target in (("left", "right"), ("right", "left")):
        body = next(f["body"] for f in entries if f["name"] == entry)
        if ("$lower.transfer" in names_in(body, "Ctor")) != general:
            raise RuntimeError(f"unexpected transfer in {entry}, general={general}")
        if not general:
            start = f"define i64 @prismfn_{entry}(".encode()
            caller = ir.split(start, 1)[1].split(b"\n}", 1)[0]
            if f"musttail call i64 @prismfn_{target}(".encode() not in caller:
                raise RuntimeError(f"{entry} did not tail-call {target}")


def engagement():
    handler_engagement()
    # Ask schedules read_env inside a handler and sequences its request.
    for general in (False, True):
        case = TESTS / "lowering/cases/BranchCall.pr"
        module = json.loads(dump("lowered", case, general))
        choose = next(f["body"] for f in module["core"]["fns"] if f["name"] == "choose")
        if ("$lower.bind" in names_in(choose, "Ctor")) != general:
            raise RuntimeError("unexpected driver frame around a completing conditional")
        named_tail_engagement(general)
        ask = bodies("Ask", general)
        transfer = "$lower.transfer" in names_in(ask["$lower.main"], "Ctor")
        frame = "$lower.bind" in names_in(ask["read_env"], "Ctor")
        delivered = "$lower.sequence" in calls(ask["read_env"])
        if (transfer, frame, delivered) != (general, general, not general):
            raise RuntimeError("expected frame reduction only on the optimized route")
    # Both branches resume before cleanup can be abandoned.
    branch = TESTS / "lowering/cases/ResumeBranches.pr"
    for general in (False, True):
        fs = json.loads(dump("lowered", branch, general))["core"]["fns"]
        run = next(f["body"] for f in fs if f["name"] == "run")
        if contains(run, "RefNew") != general:
            raise RuntimeError("unexpected cleanup guard on exhaustive resumes")
        if direct_resume(bodies("Choice", general)["$lower.main"]) == general:
            raise RuntimeError("expected direct multishot sites only on the fast route")
    late_engagement()
    ordering_engagement()
    key_order_engagement()
    forwarded_order_engagement()
    lookup_engagement()
    callback_engagement()
    callback_slots()
    list_engagement()
    fold_engagement()
    walk_engagement()
    recursive_allowance()
    order_allowance()
    polymorphic_walks()
    fusion_engagement()
    constructor_engagement()
    # A disabled optimization must not make differential comparisons vacuous.
    if (not direct_resume(bodies("Reader", False)["with_env"])
            or direct_resume(bodies("Reader", True)["with_env"])):
        raise RuntimeError("expected only the general convention to wrap the tail resume")
    if "Call" not in bodies("Identity", False)["main"]:
        raise RuntimeError("ordinary entry did not use a direct call")
    if "Call" in bodies("Identity", True)["main"]:
        raise RuntimeError("general lowering did not use the step convention")
    if contains(bodies("Choice", False), "RefNew") or not contains(bodies("Choice", True), "RefNew"):
        raise RuntimeError("unexpected abandonment guard for multishot choice")
    if not contains(bodies("Cleanup", False), "RefNew"):
        raise RuntimeError("lost abandonment guard around a finalizer")

    # Storing k rules out tail-resume elimination. Only the unrelated
    # finally distinguishes this from a module with no cleanup at all.
    stored = RUST / "tests/fixtures/tier_cross/cleanup_resume_stored.pr"
    guards = [contains(json.loads(dump("lowered", stored, general)), "RefNew")
              for general in (False, True)]
    if guards != [False, True]:
        raise RuntimeError("expected selective abandonment after unrelated cleanup")
    for name in ("PrefixAbort", "ThunkCleanup"):
        source = TESTS / "lowering/cases" / (name + ".pr")
        if not contains(json.loads(dump("lowered", source, False)), "RefNew"):
            raise RuntimeError(f"lost pending cleanup in {name}")


def dense_dispatch(ir):
    """Every arity has its own interval, including on the general effect route."""
    tags = set()
    groups = 0
    for body in ir.split(b"define internal i64 @prismap_")[1:]:
        switch = body.split(b"\n}", 1)[0]
        cases = [int(n) for n in re.findall(rb"i64 (\d+), label %closure\.", switch)]
        if not cases:
            continue
        if sorted(cases) != list(range(min(cases), min(cases) + len(cases))):
            raise RuntimeError("non-contiguous closure tags")
        if tags.intersection(cases):
            raise RuntimeError("closure tags overlap across arities")
        tags.update(cases)
        groups += 1
    stores = re.findall(rb"call ptr @prism_alloc_closure[^\n]*\n[^\n]*\n  store i64 (\d+),", ir)
    if groups < 2 or sorted(map(int, stores)) != sorted(tags):
        raise RuntimeError("mixed-arity closure allocations disagree with dispatch")


def compile_ir(source, work, ir):
    if source.name == "DenseDispatch.pr":
        dense_dispatch(ir)
    if source.name == "DeepFresh.pr":
        symbol = b"@prismfn_ZslowerZddrive("
        body = ir.split(b"define i64 " + symbol, 1)[-1].split(b"\n}", 1)[0]
        hops = [line for line in body.splitlines() if symbol in line]
        if not hops or any(b"musttail call" not in line for line in hops):
            raise RuntimeError("effect driver lost guaranteed tail recursion")
    bc = work / "program.bc"
    backend.assemble(ir, bc)
    return bc


def reference_output(path, work, route):
    exe = work / route
    subprocess.run([COMPILER, path, "-o", exe], check=True, capture_output=True,
                   timeout=90, env={**os.environ, "PRISM_EFFECT_ROUTE": route})
    return backend.observe(exe)


def variants(source, work, general, replay):
    # The installed worker lowers directly. Keep the capture reader as
    # an independent check of numbering, binding order and layouts.
    route = "machine-general" if general else "machine"
    direct = subprocess.run([FRONT, route, "--lib", RUST / "lib", source],
                            capture_output=True, timeout=300, check=True).stdout
    if replay is None:
        if direct != dump("llvm", source, general):
            raise RuntimeError("typed lowering differs from capture replay")
        yield "default", direct
        return
    # Replay identical post-effect bytes. Only the ownership strategy varies.
    capture = work / "input.lowered"
    capture.write_bytes(dump("lowered", source, general))
    for mode in ("conservative", "borrow", "reuse"):
        p = subprocess.run([replay, "--ownership", mode, "emit", capture],
                           capture_output=True, timeout=300,
                           env={**os.environ, "PRISM_CHECK_LEAKS": "1"})
        if p.returncode or p.stderr != backend.LEAKS:
            raise RuntimeError(f"{mode} emission failed: {p.stderr[-500:]!r}")
        if mode == "reuse" and direct != p.stdout:
            raise RuntimeError("typed lowering differs from reuse replay")
        yield mode, p.stdout


def rc_counts(work, path, ir, expected):
    bc = compile_ir(path, work, ir)
    exe = work / "rc"
    backend.link(RUNTIME, bc, exe, "-O0")
    run = subprocess.run([exe], capture_output=True, input=b"", check=True, timeout=10,
                         env={**os.environ, "PRISM_CHECK_LEAKS": "1", "PRISM_RC_STATS": "1"})
    err, counts = counters(run.stderr)
    if err != backend.LEAKS:
        raise RuntimeError(f"{path.name}: {err!r}")
    if expected != (run.stdout, b"", run.returncode):
        raise RuntimeError(f"{path.name}: arithmetic result changed")
    return counts


def rc_engagement(work, replay):
    # Check before Clang can remove operations. The same arithmetic ABI
    # must carry both immediate integers and promoted, shared heap values.
    for name in ("accum", "int_boundary"):
        path = RUST / "tests/cases/run" / f"{name}.pr"
        counts = rc_counts(work, path, dump("llvm", path, False), reference_output(path, work, "auto"))
        if name == "accum" and counts["calls"]:
            raise RuntimeError(f"immediate arithmetic reached runtime RC: {counts}")
        if name == "int_boundary" and not counts["cells"]:
            raise RuntimeError("promoted integers bypassed runtime RC")

    path = TESTS / "lowering/cases/LookupLoans.pr"
    expected = reference_output(path, work, "auto")
    for mode, ir in variants(path, work, False, replay):
        rc_counts(work, path, ir, expected)
        for symbol in (b"find_key", b"same_word"):
            body = ir.split(b"define i64 @prismfn_" + symbol + b"(", 1)[1].split(b"\n}", 1)[0]
            # The result predicate can still pass through a tagged-word guard.
            # Neither input should need a retain or release on the borrowed path.
            touched = re.search(rb"call void @prism_rc_(?:inc|dec)\.word\(i64 %arg", body)
            if bool(touched) != (mode == "conservative"):
                raise RuntimeError(f"{mode}: unexpected string ownership in {symbol!r}")

    path = TESTS / "lowering/cases/ArithmeticLoans.pr"
    expected = reference_output(path, work, "auto")
    cells = {mode: rc_counts(work, path, ir, expected)["cells"]
             for mode, ir in variants(path, work, False, replay)}
    if not all(0 < cells[mode] < cells["conservative"] for mode in ("borrow", "reuse")):
        raise RuntimeError(f"expected fewer heap operations on aliased arithmetic: {cells}")


def ownership_engagement(work, replay):
    # The handler fixture has no pure spine reader. Require an actual RC
    # reduction in a shared-input program, independent of the driver layout.
    cases = TESTS / "lowering/cases"
    reads = dict(variants(cases / "ReadTwice.pr", work, False, replay))
    retain = b"call void @prism_rc_inc.word("
    if reads["borrow"].count(retain) >= reads["conservative"].count(retain):
        raise RuntimeError("borrowing did not remove retains on the shared input")
    ir = dict(variants(cases / "BoxedChoice.pr", work, False, replay))
    recycle = b"call i64 @prism_reuse_token("
    driver = ir["reuse"].split(b"define i64 @prismfn_ZslowerZddrive(", 1)[1].split(b"\n}", 1)[0]
    if recycle not in driver:
        raise RuntimeError("no saved frame reuses its instruction")
    if recycle in ir["borrow"] or recycle not in ir["reuse"]:
        raise RuntimeError("expected constructor recycling only in reuse mode")


def check(path, runtime, levels, conventions, replay):
    try:
        with TemporaryDirectory() as folder:
            work = Path(folder)
            expected = reference_output(path, work, "auto")
            fallback = reference_output(path, work, "cells")
            if fallback != expected:
                raise RuntimeError(f"auto {expected!r}, cells {fallback!r}")
            if expected[2]:
                raise RuntimeError(f"reference failed {expected}")
            for general in conventions:
                for mode, ir in variants(path, work, general, replay):
                    bc = compile_ir(path, work, ir)
                    for level in levels:
                        exe = work / "program"
                        backend.link(runtime, bc, exe, level)
                        result = backend.observe(exe)
                        if result != expected:
                            name = "general" if general else "optimized"
                            raise RuntimeError(f"{mode} {name} {level} expected {expected!r}, got {result!r}")
    except subprocess.CalledProcessError as error:
        return f"FAIL {path.name} {error.stderr[-500:]!r}"
    except Exception as error:
        return f"FAIL {path.name} {error}"
    return f"PASS {path.name}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--suite", action="store_true")
    parser.add_argument("--ownership-matrix", action="store_true",
                        help="compare all ownership conventions on each captured program")
    parser.add_argument("--native", type=Path)
    parser.add_argument("-j", type=int, default=4)
    parser.add_argument("sources", nargs="*", type=Path)
    opts = parser.parse_args()
    if opts.build:
        prepare()
    runtime = RUNTIME
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        paths = [p.resolve() for p in opts.sources]
        if opts.native:
            if len(paths) != 1:
                parser.error("--native requires one source")
            candidate("build", paths[0], RUST / "lib", runtime, opts.native.resolve(), CC, "-O2")
            return
        if not paths:
            paths = [core.fixture(n) for n in core.CASES]
            paths += sorted((TESTS / "lowering/cases").glob("*.pr"))
            if opts.suite:
                paths += [RUST / "tests/cases/run" / f"{name}.pr" for name in (
                    "cleanup_outer_abort", "cleanup_parameter", "cleanup_parameter_once",
                    "deep_effect_recursion", "eff_closure_arg", "eff_eta_thunk",
                    "eff_fn_list", "eff_fuse", "eff_pending_arg",
                    "eff_poly_fn_arg", "eff_poly_handler_install", "eff_row_forward",
                    "eff_row_unwitnessed", "eff_two_handlers", "forward",
                    "handler_arms_answer_apart", "handler_funval", "handler_implicit_return",
                    "handler_partial_forward", "local_mono_multishot", "local_mono_state_rest",
                    "mask", "multishot_thunk_param", "named_handlers",
                    "sequence_with_handler", "shared_answer", "thunk_effect_absorb",
                    "trmc_under_multishot", "var_basic", "var_effects",
                    "var_in_handler", "var_interp", "var_string",
                    "var_under_handlers", "while_state", "with_handler",
                )]
                paths += [ROOT / "fixtures/link" / f"{n}.pr" for n in core.LINKED]
                paths += list(core.effect_modules(work))
                paths += [c.path for c in native.order_cases(work)]
        conventions = [True, False] if opts.suite else [False]
        replay = None
        if opts.ownership_matrix:
            # Keep the v39-built frontend and reference executables. Build
            # the ownership replay tool with the compiler under test, as for
            # the standalone emitter, and check every invocation for leaks.
            replay = work / "replay"
            host = Path(os.getenv("PRISM_HOST", ROOT / "target/standalone/bin/prism"))
            subprocess.run([host, "build", ROOT / "src/Driver.pr", "--backend-opt", "0",
                            "-o", replay], check=True)
            ownership_engagement(work, replay)
            rc_engagement(work, replay)
        if opts.suite:
            engagement()
            handler_budget(work)
        passed = 0
        with ThreadPoolExecutor(opts.j) as pool:
            for line in pool.map(lambda p: check(p, runtime, ["-O0", "-O2"], conventions, replay), paths):
                print(line, flush=True)
                passed += line.startswith("PASS")
        print(f"{passed}/{len(paths)} matched")
        if passed != len(paths):
            raise SystemExit(1)


if __name__ == "__main__":
    main()
