"""Closed resumption laws. State lives outside both delimiters and is shared
by every invocation. Each invocation owns both finalizers. Discard runs both
once without running the return clause. There are no ambient inputs.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Case:
    calls: tuple
    stored: bool = False
    shadow: bool = True
    shared: bool = False
    mutable: bool = True
    direct_alias: bool = False

    def children(self):
        for flag in ("shadow", "stored", "shared"):
            if getattr(self, flag):
                yield replace(self, **{flag: False})
        for i, n in enumerate(self.calls):
            yield replace(self, calls=self.calls[:i] + self.calls[i+1:])
            if n:
                yield replace(self, calls=self.calls[:i] + (0,) + self.calls[i+1:])

    def render(self):
        # Keep lexical state outside the handled computation. State enclosed
        # by the prompt has different sharing semantics under multi-shot use.
        state = 10
        events = []
        total = 0
        clause = []
        if self.stored and self.calls:
            clause.extend(["let saved = (k, k)", "let first = fst(saved)", "let second = snd(saved)"])
        for i, n in enumerate(self.calls):
            resume = ("first", "second")[i % 2] if self.stored else "k"
            clause.append(f"let result{i} = {resume}({n})")
            state += n
            total += state if self.mutable else n
            suffix = f" {state}" if self.mutable else ""
            events.extend(["inner" + suffix, "outer" + suffix])
        if not self.calls:
            suffix = " 10" if self.mutable else ""
            events.extend(["inner" + suffix, "outer" + suffix])
        clause.append(" + ".join(f"result{i}" for i in range(len(self.calls))) or "0")
        events.append(f"answer {total}" + (f" state {state}" if self.mutable else ""))
        body = "\n        ".join(clause)
        update = "update" if self.shared else "bump"
        alias = "  let update = \\(n : Int) -> bump(n)\n" if self.shared else ""
        if self.direct_alias and self.shared:
            alias = "  let update = bump\n"
        prefix = ("  var state := 10\n"
                  "  let bump = \\(n : Int) -> let _ = state := state + n in state\n" + alias)
        field = " {state}" if self.mutable else ""
        final = " state {state}" if self.mutable else ""
        arg = "x" if self.shadow else "n"
        arm = f"{update}({arg})" if self.mutable else arg
        if self.shadow:
            arm = f"handle pick() with {{ pick() resume j => j(n), return x => {arm} }}"
        source = f"""effect Pick
  pick() : Int

fn main() =
{prefix if self.mutable else ""}  let answer =
    handle (handle (handle pick() with {{
        return n => {arm},
        finally => println("inner{field}")
      }}) with {{
        return m => m,
        finally => println("outer{field}")
      }}) with
      pick() resume k =>
        {body}
      return x => x
  println("answer {{answer}}{final}")
"""
        return source, ("\n".join(events) + "\n").encode()


def cases(*, include_aliases=True):
    for calls in [(), (2,), (2, 3), (3, 2), (2, 3, 1)]:
        yield Case(calls)
    yield Case((2, 3), stored=True, mutable=False)
    yield Case((2, 3), shadow=False)
    yield Case((2, 3), shared=True)
    if include_aliases:
        yield Case((2, 3), shared=True, direct_alias=True)
        yield Case((2, 3), stored=True)


def shrink(case, reason, classify):
    """Strictly decrease flags, call count or nonzero arguments, keeping failure class."""
    while True:
        child = next((c for c in case.children() if classify(c) == reason), None)
        if child is None:
            return case
        case = child


def batch(samples):
    sources = ["effect Pick\n  pick() : Int\n"]
    outputs = []
    entries = []
    for i, case in enumerate(samples):
        source, trace = case.render()
        entry = f"run{i}()"
        sources.append("fn " + entry + " =" + source.split("fn main() =", 1)[1])
        entries.append("  " + entry)
        outputs.append(trace)
    return "\n".join(sources + ["fn main() ="] + entries) + "\n", b"".join(outputs)
