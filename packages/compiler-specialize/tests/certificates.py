"""Translate closed Prism receipts to data terms and have Lean's kernel check them."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from projection import CASES, PACKAGE, observe

MODELS = PACKAGE.parents[1] / "models"
# Only constructor names from this vocabulary, booleans and integers enter Lean.
TAGS = {tag: "." + tag[0].lower() + tag[1:] for tag in """
Plus Minus Times Divide Remainder Num Input Slot Binary IfLess Bind
Literal Dynamic Lookup Reference Fold Keep Select Branch Substitute Share
""".split()}


def term(node):
    if type(node) is int:
        return f"({node})"
    if type(node) is bool:
        return str(node).lower()
    tag = TAGS[node["$"]]
    args = [term(node[f"_{i}"]) for i in range(len(node) - 1)]
    return "(" + " ".join([tag, *args]) + ")"


def statement(packet, valid, fields=0):
    (program, facts), artifact = packet
    env = "(fun _ => none)"
    if type(fields) is not int or not 0 <= fields <= 32:
        raise ValueError("invalid field count")
    seen = set(range(fields))
    for key in range(fields):
        env = f"(put {env} ({key}) (some none))"
    for key, value in facts:
        if type(key) is not int or type(value) is not int or key in seen:
            raise ValueError("invalid fixed input")
        seen.add(key)
        env = f"(put {env} ({key}) (some (some ({value}))))"
    args = f"{env} {term(program)} {term(artifact['residual'])} {term(artifact['trace'])}"
    if not valid:
        return f"example : check {args} = false := by decide +kernel"
    # Instantiate the theorem, so every positive example proves equality
    # of observations for every dynamic input (including faulting inputs).
    return (f"example (x : Int) (ρ : Env) : "
            f"eval x (fill {env} ρ) {term(program)} = eval x ρ {term(artifact['residual'])} := "
            f"check_sound (t := {term(artifact['trace'])}) (by decide +kernel) x ρ")


def corrupt(cases):
    for field in ("_1", "_2"):
        case = deepcopy(cases["scale"])
        fold = case[1]["trace"]["_3"]["_1"]
        fold[field]["_0"] += 1
        yield case
    case = deepcopy(cases["scale"])
    fold = case[1]["trace"]["_3"]["_1"]
    fold["_1"], fold["_2"] = fold["_2"], fold["_1"]
    yield case
    case = deepcopy(cases["signed"])
    case[1]["trace"] = case[1]["trace"]["_2"]
    yield case
    case = deepcopy(cases["repeat"])
    case[0][1][0][1] += 1
    yield case
    case = deepcopy(cases["scale"])
    case[1]["trace"] = cases["guard"][1]["trace"]
    yield case
    case = deepcopy(cases["dead"])
    case[1]["trace"]["_2"] = False
    case[1]["trace"]["_3"] = cases["guard"][1]["trace"]["_2"]
    yield case
    case = deepcopy(cases["guard"])
    case[1]["trace"]["_2"].update({"$": "Fold", "_3": 0})
    case[1]["residual"]["_2"] = {"$": "Num", "_0": 0}
    yield case
    case = deepcopy(cases["shadow"])
    case[1]["trace"]["$"] = "Substitute"
    yield case
    case = deepcopy(cases["scale"])
    case[1]["residual"]["_3"]["_1"]["_0"] += 1
    yield case


CONTROL = {"Recur": ".next", "Finish": ".stop", "WriteValue": ".output", "LookupKey": ".read",
           "Continue": ".next", "Stop": ".stop", "Output": ".output", "RequestKey": ".read"}


def integer(n):
    if type(n) is not int:
        raise ValueError("expected integer")
    return f"({n})"


def answer(n):
    return "none" if n is None else f"(some {integer(n)})"


def bindings(entries):
    env = "(fun _ => none)"
    seen = set()
    for k, v in entries:
        if k in seen:
            raise ValueError("duplicate key")
        seen.add(k)
        env = f"(put {env} {integer(k)} (some {answer(v)}))"
    return env


def action(a):
    if a["$"] == "Fixed":
        return f"(.fixed {integer(a['_0'])} {answer(a['_1'])})"
    return CONTROL[a["$"]]


def traversal(packet, valid=True):
    (req, keys), module = packet
    f = req["program"]
    arms = f["arms"]
    base, *proofs = module["proofs"]
    traces = proofs[:len(arms)]
    peeled = proofs[len(arms):]
    if len(peeled) != module["unfolded"] or len(peeled) > len(req["prefix"]):
        raise ValueError("invalid prefix count")
    before, after, obligations = [], [], []
    s, cfg = bindings(req["facts"]), bindings(keys)
    for a, b, proof in zip(arms, module["actions"], traces, strict=True):
        width = integer(a["_0"])
        before.append(f"⟨{width}, {action(a)}, {term(a['_1'])}⟩")
        after.append(f"⟨{width}, {action(b)}, {term(proof['residual'])}⟩")
        if valid and b["$"] == "Fixed":
            key = integer(b["_0"])
            obligations.append(
                f"example (x : Int) (env : Env) : "
                f"eval x (fill (armFacts {s} {width}) env) {term(a['_1'])} = .value {key} := "
                f"fixed_key_total (s := {s}) (cfg := {cfg}) (a := {before[-1]}) (b := {after[-1]}) "
                f"(key := {key}) (answer := {answer(b['_1'])}) (t := {term(proof['trace'])}) "
                f"(by decide +kernel) rfl x env\n"
            )
    rows = [f"({integer(tag)}, [{','.join(map(integer, vs))}])" for tag, vs in req["prefix"]]
    steps = []
    for a, proof in zip(module["peeled"], peeled, strict=True):
        steps.append(f"⟨{action(a)}, {term(proof['residual'])}, {term(proof['trace'])}⟩")
    p = f"(⟨{term(f['empty'])}, [{','.join(before)}]⟩ : Program)"
    q = f"(⟨{term(base['residual'])}, [{','.join(after)}]⟩ : Program)"
    t = term(base["trace"])
    ts = "[" + ",".join(term(x["trace"]) for x in traces) + "]"
    known, us = f"([{','.join(rows)}] : List Row)", f"([{','.join(steps)}] : List Step)"
    if not valid:
        return f"example : accepts {s} {cfg} {p} {q} {t} {ts} {known} {us} = false := by decide +kernel"
    return "".join(obligations) + (f"example (live : Live) (rows : List Row) : walk {p} {s} {cfg} live ({known} ++ rows) = "
            f"steps {cfg} live (walk {q} empty {cfg} live ({known}.drop {us}.length ++ rows)) {us} := "
            f"traversal_sound (t := {t}) (ts := {ts}) (by decide +kernel) live rows")


def traversals(prism, work, generator):
    cases = []
    for mode in ("0", "1", "2", "allocation"):
        req, m = json.loads(observe(generator, mode, "traversal"))
        cases.append(((req, []), m))
    handlers = work / "handlers"
    subprocess.run([prism, "build", PACKAGE / "examples/Handlers.pr", "-o", handlers],
                   check=True, timeout=180)
    for mode in ("fixed", "live"):
        cases.append(json.loads(observe(handlers, mode, "traversal")))
    blocks = work / "blocks"
    subprocess.run([prism, "build", PACKAGE / "examples/Blocks.pr", "-o", blocks],
                   check=True, timeout=180)
    policies = []
    for policy in ("fresh", "reuse"):
        _, _, packet = observe(blocks, "3", "8", policy, "host", "tool", "lib", "rules",
                               "emit").split(b"\n", 2)
        artifact = json.loads(packet)
        policies.append(((artifact["request"], []), artifact["generated"]))
    valid = [traversal(c) for c in cases + policies]
    invalid = [traversal((policies[0][0], policies[1][1]), False)]
    for i, replacement in [(0, {"$": "Fixed", "_0": 5, "_1": 43}),
                           (1, {"$": "Fixed", "_0": 9, "_1": 0}),
                           (2, {"$": "Continue"}), (3, {"$": "Continue"}),
                           (4, {"$": "Fixed", "_0": 5, "_1": 42})]:
        c = deepcopy(cases[-1])
        c[1]["actions"][i] = replacement
        invalid.append(traversal(c, False))
    # Forge both the removed action and its literal derivation. Neither a
    # dynamic payload nor a division fault can reuse the first key's proof.
    for i in (4, 5):
        c = deepcopy(cases[-1])
        c[1]["actions"][i] = c[1]["actions"][0]
        c[1]["proofs"][i + 1] = c[1]["proofs"][1]
        invalid.append(traversal(c, False))
    c = deepcopy(cases[-1])
    c[0][1][0][1] += 1
    invalid.append(traversal(c, False))
    c = deepcopy(cases[2])
    c[0][0]["prefix"][0][1][0] += 1
    invalid.append(traversal(c, False))
    c = deepcopy(cases[2])
    c[1]["peeled"][0] = {"$": "Stop"}
    invalid.append(traversal(c, False))
    return valid, invalid


def qualify(prism, work):
    guest = work / "guest"
    subprocess.run([prism, "build", PACKAGE / "examples/Guest.pr", "-o", guest],
                   check=True, timeout=180)
    packets = {k: json.loads(observe(guest, k, "certificate")) for k in CASES}
    valid = [statement(case, True) for case in packets.values()]
    invalid = [statement(case, False) for case in corrupt(packets)]
    generator = work / "spines"
    subprocess.run([prism, "build", PACKAGE / "examples/Spines.pr", "-o", generator],
                   check=True, timeout=180)
    arms = observe(generator, "allocation", "certificate").splitlines()
    if len(arms) != 3:
        raise ValueError("incomplete allocation analysis")
    for line in arms:
        fields, packet = json.loads(line)
        valid.append(statement(packet, True, fields))
        packet[0][1][0][1] += 1
        invalid.append(statement(packet, False, fields))
    good, bad = traversals(prism, work, generator)
    valid.extend(good)
    invalid.extend(bad)
    path = work / "Receipts.lean"
    path.write_text("\n".join(["import Spine", "open Specialize Specialize.Spine",
                               "#print axioms Recording.replay_sound", "#print axioms traversal_sound",
                               "#print axioms fixed_key_total", "#print axioms check_sound", *valid, *invalid, ""]))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path],
                   cwd=MODELS, check=True, timeout=120)
    print(f"Lean checked {len(valid)} receipts and rejected {len(invalid)} mutations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prism", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        qualify(args.prism.resolve(), Path(tmp))
