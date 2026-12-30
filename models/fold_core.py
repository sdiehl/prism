"""Small, closed typed-Core reader for the production fold experiment."""

import json
import re
import subprocess
from pathlib import Path

MODELS = Path(__file__).resolve().parent
LITERAL = "Optimize.Constants.Literal"
OPTION = ("Option", LITERAL)
FUNCTIONS = {
    "Infer.IntegerRange.max_immediate": ("maximum", (), "Int"),
    "Infer.IntegerRange.fits_immediate": ("fits", ("Int",), "Bool"),
    "Optimize.Constants.immediate": ("immediate", ("Int",), OPTION),
    "Optimize.Constants.fold_int": ("fold", ("Str", "Int", "Int"), OPTION),
}
OPS = dict(
    Add="+",
    Sub="-",
    Mul="*",
    Eq="==",
    Ne="!=",
    Lt="<",
    Le="≤",
    Gt=">",
    Ge="≥",
    Div="Int.tdiv",
    Rem="Int.tmod",
)


def dump(prism, source, level, env=None, *, exports=None):
    data = subprocess.check_output(
        [prism, "dump", "core", "--json", "--opt", str(level), source.name],
        cwd=source.parent,
        env=env,
        text=True,
    )
    doc = json.loads(data)
    if doc["schema"] not in ("prism.typed-core/1", "prism.typed-core/2"):
        raise ValueError(doc["schema"])
    if exports is not None:
        exports[f"{source.name}@{level}"] = doc
    result = {}
    for fn in doc["functions"]:
        name, *body = fn["tokens"]
        if name in result:
            raise ValueError(name)
        result[name] = body
    return result


class Reader:
    def __init__(self, tokens):
        self.tokens = iter(tokens)
        self.names = {}

    def take(self, *expected):
        for want in expected:
            got = next(self.tokens)
            if type(got) != type(want) or got != want:
                raise ValueError((want, got))

    def ty(self):
        self.take("Source")
        t = next(self.tokens)
        if t == "Con":
            t = next(self.tokens)
            if t == "Option":
                self.take(1, "Con", LITERAL, 0)
                return OPTION
            self.take(0)
            if t == LITERAL:
                return t
        elif t in ("Int", "Bool", "Str"):
            return t
        raise ValueError(t)

    def binding(self, ty):
        name = next(self.tokens)
        if name in self.names or self.ty() != ty:
            raise ValueError(name)
        self.take("Identity")
        index = len(self.names)
        self.names[name] = index, ty
        return index

    def value(self, ty):
        if self.ty() != ty:
            raise ValueError(ty)
        kind = next(self.tokens)
        if kind == "Var":
            i, actual = self.names[next(self.tokens)]
            self.take(0)
            if actual == ty:
                return ("var", i)
        elif kind == ty and kind in ("Int", "Bool", "Str"):
            x = next(self.tokens)
            if type(x) == {"Int": int, "Bool": bool, "Str": str}[kind]:
                return (kind, x)
        elif kind == "Ctor":
            ctor = next(self.tokens)
            if ty == OPTION and ctor in ("Some", "None"):
                arity = int(ctor == "Some")
                self.take(arity, 1, "Type", "Con", LITERAL, 0, arity)
                return (ctor, self.value(LITERAL)) if arity else (ctor,)
            if ty == LITERAL and ctor in (
                "Optimize.Constants.Number",
                "Optimize.Constants.Truth",
            ):
                truth = ctor.endswith(".Truth")
                self.take(int(truth), 0, 1)
                return (
                    "bool" if truth else "int",
                    self.value("Bool" if truth else "Int"),
                )
        raise ValueError((ty, kind))

    def comp(self, expected=None):
        ty = self.ty()
        if expected is not None and expected != ty:
            raise ValueError((expected, ty))
        self.take("Empty")
        kind = next(self.tokens)
        if kind == "Return":
            node = ("ret", self.value(ty))
        elif kind == "Bind":
            t, rhs = self.comp()
            i = self.binding(t)
            node = ("bind", rhs, i, self.comp(ty)[1])
        elif kind == "If":
            node = ("if", self.value("Bool"), self.comp(ty)[1], self.comp(ty)[1])
        elif kind == "Prim":
            op = next(self.tokens)
            if op not in OPS or ty != (
                "Int" if op in ("Add", "Sub", "Mul", "Div", "Rem") else "Bool"
            ):
                raise ValueError(op)
            node = (op, self.value("Int"), self.value("Int"))
        elif kind == "StrBuiltin" and ty == "Bool":
            self.take("StrEq", 0, 2)
            node = ("Eq", self.value("Str"), self.value("Str"))
        elif kind == "Call":
            name, args, result = FUNCTIONS[next(self.tokens)]
            if ty != result:
                raise ValueError(name)
            self.take(0, len(args))
            node = ("call", name, *(self.value(a) for a in args))
        else:
            raise ValueError(kind)
        return ty, node

    def read(self, args=(), result="Int"):
        self.take(len(args))
        for t in args:
            self.binding(t)
        body = self.comp(result)[1]
        self.take(0, len(args))
        if tuple(self.ty() for _ in args) != args or self.ty() != result:
            raise ValueError("signature")
        self.take("Empty", 0)
        if list(self.tokens):
            raise ValueError("trailing data")
        return body


def inline(node, env, guarded=False):
    """Substitute total ANF bindings, checking partial operations at their use site."""

    def visit(n):
        return inline(n, env, guarded)

    match node:
        case ("var", i):
            return env[i]
        case ("bind", rhs, i, body):
            return inline(body, {**env, i: visit(rhs)}, guarded)
        case ("ret", v):
            return visit(v)
        case ("if", test, yes, no):
            cond = visit(test)
            # Lean division is total. Only translate divisions dominated by
            # a guard that proves their actual denominator is nonzero.
            match cond:
                case ("if", _, ("Ne", denominator, ("Int", 0)), ("Bool", False)):
                    safe = denominator
                case _:
                    safe = guarded
            return ("if", cond, inline(yes, env, safe), visit(no))
        case (("Div" | "Rem") as op, a, b):
            if visit(b) != guarded:
                raise ValueError("unguarded division or remainder")
            return op, visit(a), visit(b)
        case (tag, *args):
            return (tag, *(visit(v) if isinstance(v, tuple) else v for v in args))
    raise ValueError(node)


def emit(node):
    match node:
        case ("param", name):
            return name
        case ("Int", n):
            return f"({n} : Int)"
        case ("Bool", b):
            return str(b).lower()
        case ("Str", s) if re.fullmatch("[A-Za-z]+", s):
            return json.dumps(s)
        case ("if", test, yes, no):
            return f"(if {emit(test)} then {emit(yes)} else {emit(no)})"
        case ("None",):
            return "none"
        case ("call", name):
            return name
        case ("call", name, arg):
            return f"({name} {emit(arg)})"
        case (("Some" | "int" | "bool") as ctor, x):
            return f"({('some' if ctor == 'Some' else '.' + ctor)} {emit(x)})"
        case ("Div" | "Rem", a, b):
            return f"({OPS[node[0]]} {emit(a)} {emit(b)})"
        case (op, a, b) if op in OPS and op not in ("Div", "Rem"):
            expr = f"({emit(a)} {OPS[op]} {emit(b)})"
            return f"(decide {expr})" if op in ("Lt", "Le", "Gt", "Ge") else expr
    raise ValueError(node)


def definitions(functions):
    lines = [
        "-- Generated by verify_rewrites.py from unoptimized typed Core.",
        "namespace Production",
        "",
        "inductive Literal where",
        "  | int (n : Int)",
        "  | bool (b : Bool)",
    ]
    for key, (name, args, result) in FUNCTIONS.items():
        body = Reader(functions[key]).read(args, result)
        names = ["op", "x", "y"] if len(args) == 3 else ["n"]
        params = "".join(
            f" ({n} : {'String' if t == 'Str' else t})" for n, t in zip(names, args)
        )
        term = emit(inline(body, {i: ("param", n) for i, n in enumerate(names)}))
        term = term.replace(" else (if ", " else\n  (if ")
        out = "Option Literal" if result == OPTION else result
        lines.extend(
            [
                "",
                f"/-- Extracted from `{key}`. -/",
                f"def {name}{params} : {out} :=",
                "  " + term,
            ]
        )
    return "\n".join([*lines, "", "end Production", ""])
