"""Compose bounded resumption programs and compare five execution routes.

The mutable cell is outside each prompt. Every invocation returns through both
finalizers, while abandonment runs them once. A mask must bypass the poison
clause. Each recursive return adds one before the shared update.
"""
import argparse
from dataclasses import dataclass, replace, asdict
import json
from pathlib import Path
import random

from aliases import Case, batch
from check_aliases import classify
from resumptions import replace_once

ROUTES = ("interp", "rust", "cells", "fast", "general")


@dataclass(frozen=True)
class Program:
    law: Case
    mask: int
    depth: int
    forward: bool

    def render(self):
        src, _ = self.law.render()
        expr = f"dive({self.depth})" if self.depth else "pick()"
        if self.forward:
            expr = f"(handle {expr} with {{ return passed => passed }})"
        for _ in range(self.mask):
            expr = (f"(handle mask<Pick>({expr}) with {{ pick() resume poison => poison(999), "
                    "return passed => passed })")
        src = replace_once(src, "handle pick() with {\n        return n",
                           f"handle {expr} with {{\n        return n")
        shifted = replace(self.law, calls=tuple(x + self.depth for x in self.law.calls))
        return src, shifted.render()[1]

    def children(self):
        if self.forward:
            yield replace(self, forward=False)
        if self.depth:
            yield replace(self, depth=0)
            if self.depth > 1:
                yield replace(self, depth=self.depth // 2)
        if self.mask:
            yield replace(self, mask=self.mask - 1)
        for child in self.law.children():
            yield replace(self, law=child)


@dataclass(frozen=True)
class Interrupt:
    """Abandon while computing a resume argument, before the first k."""
    answer: int

    def render(self):
        return f"""effect Pick
  pick() : Int

fn main() =
  let answer =
    handle interrupted() with
      never stop() =>
        println("abandon")
        {self.answer}
      return x => x
  println(answer)
""", f"abandon\ncleanup\n{self.answer}\n".encode()

    def children(self):
        if self.answer:
            yield Interrupt(0)


def generate(seed, count):
    rng = random.Random(seed)
    # Deterministic coverage before the random tail. Direct aliases and
    # stored callback rows have dedicated controls in check_aliases.py.
    yield Interrupt(17)
    yield Program(Case((), shadow=False), 1, 0, True)
    yield Program(Case((2, 3), stored=True), 2, 3, True)
    yield Program(Case((1,), shared=True, direct_alias=True), 0, 1, False)
    yield Program(Case((1,), mutable=False, shadow=False), 0, 10000, False)
    for _ in range(count):
        calls = tuple(rng.randrange(5) for _ in range(rng.randrange(4)))
        def coin():
            return bool(rng.getrandbits(1))
        law = Case(calls, stored=coin(), shadow=coin(), shared=coin(), mutable=coin())
        yield Program(law, rng.randrange(3), rng.randrange(5), coin())


def render(samples):
    source, trace = batch(samples)
    if any(isinstance(s, Interrupt) for s in samples):
        source = replace_once(source, "fn run0()", """effect Stop
  never stop() : a

fn interrupted() =
  handle (handle pick() with {
      return x => x,
      finally => println("cleanup")
    }) with
    pick() resume k => k(stop())
    return v => v

fn run0()""")
    if any(isinstance(s, Program) and s.depth for s in samples):
        source = replace_once(source, "fn run0()", """fn dive(n : Int) : Int ! {Pick} =
  if n == 0 then
    pick()
  else
    dive(n - 1) + 1

fn run0()""")
    return source, trace


def proposals(samples):
    if len(samples) > 1:
        width = (len(samples) + 1) // 2
        while width:
            for i in range(0, len(samples), width):
                yield samples[:i] + samples[i + width:]
            width //= 2
    for i, sample in enumerate(samples):
        for child in sample.children():
            yield samples[:i] + [child] + samples[i + 1:]


def minimize(samples, reason, judge, budget):
    seen = {tuple(samples)}
    for _ in range(budget):
        child = next((p for p in proposals(samples) if tuple(p) not in seen), None)
        if child is None:
            break
        seen.add(tuple(child))
        if judge(child) == reason:
            samples = child
    return samples


def save(path, samples):
    source, trace = render(samples)
    path.with_suffix(".pr").write_text(source)
    path.with_suffix(".stdout").write_bytes(trace)
    path.with_suffix(".json").write_text(json.dumps([asdict(x) for x in samples], indent=2))


def main(args):
    suite = list(generate(args.seed, args.count))
    args.output.mkdir(parents=True, exist_ok=True)
    save(args.output / "Original", suite)
    with (args.output / "results.jsonl").open("w") as log:
        for level in args.levels:
            for route in args.routes:
                def judge(samples):
                    return classify(args, *render(samples), level, route)
                reason = judge(suite)
                row = dict(seed=args.seed, count=len(suite), level=level, route=route, failure=reason)
                print(json.dumps(row), file=log, flush=True)
                if reason:
                    reduced = minimize(suite, reason, judge, args.budget)
                    save(args.output / f"Reduced{level}{route}", reduced)
                    raise SystemExit(row)
                print(level, route, len(suite), "passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("reference", "observer", "frontend", "image", "output"):
        parser.add_argument(arg, type=lambda p: Path(p).resolve())
    parser.add_argument("--seed", type=int, default=38)
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--budget", type=int, default=24)
    parser.add_argument("--levels", type=int, choices=range(3), nargs="+", default=range(3))
    parser.add_argument("--routes", choices=ROUTES, nargs="+", default=ROUTES)
    args = parser.parse_args()
    args.ir_levels = ()
    main(args)
