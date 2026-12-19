#!/usr/bin/env python3
"""List every recursive call cycle in the compiler and the bound on its depth.

Build unoptimized LLVM IR, one module per crate, then run this script:

    CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=target/audit \\
        RUSTFLAGS="--emit=llvm-ir,link -C codegen-units=1" \\
        cargo build --workspace --lib
    python3 scripts/recursion_audit.py target/audit            # rewrite the table
    python3 scripts/recursion_audit.py target/audit --check    # compare with it

The call graph holds direct calls only. Work scheduled on the heap driver is
polled through a vtable and so never forms a cycle here: every cycle listed is
recursion on the native stack. A cycle is reported once per set of functions,
with closures and generic arguments erased.

Each cycle is matched against RULES in order. The first match names what bounds
the cycle's depth. A cycle classed `open` follows a structure whose depth no
limit bounds. A cycle that matches no rule fails the run.

A walk that descends through a gate runs on the native stack until the gate's
budget is spent, so it does form a cycle here. Such a cycle is bounded only if
every path around it passes the gate: the run fails when recursion remains
after the functions matching GATE are removed from the cycle.
"""

import argparse
import collections
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TABLE = os.path.join(ROOT, "docs", "internal", "stack_cycles.tsv")
CRATES = [
    "prism-common",
    "prism-syntax",
    "prism-core",
    "prism-store",
    "prism-lineage",
    "prism-native",
    "prism-cli",
    "prism-compiler",
]
OURS = re.compile(r"\bprism_[a-z]+::")
DEFINE = re.compile(r'^define .*?@"?([^"(\s]+)"?\(')
CALL = re.compile(r'\b(?:call|invoke)\b[^@\n]*?@"?([A-Za-z_$.0-9]+)"?\(')
HASH = re.compile(r"\[[0-9a-f]{6,}\]")
CLOSURE = re.compile(r"::\{(?:closure|shim)[^}]*\}")
# The functions that move a walk to the heap once its native budget is spent.
GATE = re.compile(
    r"worklist::Stk as prism_common::worklist::Descend>::descend"
    r"|typed::Depth>::descend|tc::session::Tc>::solve_goal"
)
SHOWN = 4
WIDTH = 120

# (class, bound, pattern). Order matters: the first matching rule wins.
RULES = [
    ("cutoff", "MAX_SUSPEND_DEPTH", r"eval::kont::"),
    ("cutoff", "MAX_INSTANCE_DEPTH", r"Tc>::resolve$|super_path_d|check_superclass_cycles"),
    ("cutoff", "MAX_CLOSURE_DEPTH", r"verify::store::"),
    ("cutoff", "MAX_SYNTH_DEPTH", r"type_query::synthesize"),
    (
        "cutoff",
        "MAX_INSTANCE_DEPTH, the nesting of a resolved dictionary",
        r"tc::product::Dict|render_dicts?$|lint::check_dict|reach_dict|dict_value",
    ),
    ("fuel", "NATIVE_DEPTH, then the heap copy or comparison", r"copy_within|order::cmp_"),
    (
        "fuel",
        "NATIVE_DEPTH, then the heap release",
        r"<prism_core::core::typed::CoreType as core::ops::drop::Drop>"
        r"|<prism_core::types::ty::(Type|EffRow) as core::ops::drop::Drop>"
        r"|Vec<prism_core::core::typed::CoreType> as core::ops::drop::Drop"
        r"|prism_core::types::ty::Type\)?> as core::ops::drop::Drop",
    ),
    (
        "fuel",
        "NATIVE_STACK_BYTES, then the heap release",
        r"<prism_core::core::cbpv::(Comp|Value) as core::ops::drop::Drop>"
        r"|<prism_core::core::typed::(TypedComp|TypedValue) as core::ops::drop::Drop>",
    ),
    (
        "teardown",
        "constant: children are moved to a heap queue before the glue runs",
        r"<prism_syntax::ast::(Expr|Pattern|Ty)[^ ]* as core::ops::drop::Drop>"
        r"|<prism_core::core::typed::fuse::StreamExpr as core::ops::drop::Drop>"
        r"|<prism_core::types::repr::Repr as core::ops::drop::Drop>"
        r"|<prism_compiler::tc::coverage::Pat as core::ops::drop::Drop>"
        r"|<prism_compiler::eval::(Fields|EnvMap) as core::ops::drop::Drop>"
        r"|prism_syntax::ast::\w+(<[^>]*>)?> as core::ops::drop::Drop",
    ),
    (
        "library",
        "logarithmic in the collection size",
        r"^core::slice::sort|clone_subtree|^<imbl|imbl_sized_chunks",
    ),
    (
        "host",
        "directory or package nesting on disk",
        r"cli::(run|lineage|check_world)::collect_|load_project_rec"
        r"|visit_dependency_licenses|mdbook::(collect|walk|package_bundle_html)"
        r"|bootstrap::support_imports",
    ),
    (
        "fuel",
        "NATIVE_DEPTH, then the heap work stack",
        r"typed::Depth>::descend|types::structure::(row|type)_within",
    ),
    ("fuel", "UNIFY_NATIVE_DEPTH, then the heap work stack", r"tc::session::Tc>::solve_goal"),
    (
        "fuel",
        "NATIVE_STACK_BYTES, then the heap work stack",
        r"worklist::Stk as prism_common::worklist::Descend>::descend",
    ),
    ("cutoff", "DEPTH in the optimizer validator", r"opt::validate::Machine"),
    ("cutoff", "LEXICAL_DEPTH", r"effect_lower::state::lexical_instantiation"),
    (
        "cutoff",
        "the JSON reader's nesting limit, the only source of these trees",
        r"scheme_canon::(WireType|Names)|bootstrap::Node",
    ),
    (
        "cutoff",
        "constant: the nested front end runs without the step that re-enters",
        r"driver::front::|driver::elaborated",
    ),
    (
        "teardown",
        "constant: children are moved to a heap queue before the glue runs",
        r"<prism_syntax::kind::Kind as core::ops::drop::Drop>"
        r"|<prism_compiler::verify::logic::LogicExpr as core::ops::drop::Drop>"
        r"|<prism_compiler::eval::node::(Node|Atom|HandleInfo) as core::ops::drop::Drop>"
        r"|<prism_core::core::typed::fuse::Step as core::ops::drop::Drop>"
        r"|<prism_core::core::typed::violation::(Solve|Build)Error as core::ops::drop::Drop>"
        r"|<prism_core::core::native_shape::NativeShape as core::ops::drop::Drop>",
    ),
    ("open", "length of one token", r"logos::Logos"),
    ("open", "nesting of string interpolations", r"lex::(emit|split_interp)"),
    (
        "open",
        "depth of a kind",
        r"kind::Kind|KindWire|kind_(arity|value|from_wire|to_wire)|demand_var_kinds",
    ),
    (
        "open",
        "depth of a pattern",
        r"ast::Pattern|pat_binds|orpat::|pattern|binders$|add_pattern_subterms",
    ),
    (
        "open",
        "depth of a written type",
        r"ast::Ty\b|::ann_|ty_vars|ty_row_vars|synonyms::|aliases::|derive::ty_"
        r"|reject_coeffect|written_type|properties::dependencies|surface_cons"
        r"|signature_vars|dump_syntax::(ty_value|eff_label|row_value)"
        r"|check_annot|convert_annot|check_known_types|check_labels|derive::",
    ),
    ("open", "depth of a checker type", r"types::ty::\w+>::(each_child|for_each_arg|map_args)"),
    (
        "open",
        "depth of a contract term",
        r"verify::(check|normalize|smtlib|wf|logic)::",
    ),
    (
        "open",
        "depth of an expression",
        r"ast::Expr|ast::HandlerArm|syntax::desugar|prism_syntax::sugar::|dump_syntax::"
        r"|docs::typespans|index::(typed|edges)|verify::(totality|ranking|locals)"
        r"|driver::dump::(ResolvedNode|resolved_node)|bootstrap::Node",
    ),
    (
        "open",
        "depth of a runtime value",
        r"eval::Rv\b|eval::(Machine|mobility)|BTreeMap<prism_common::sym::Sym, "
        r"\(alloc::vec::Vec",
    ),
    (
        "open",
        "depth of a Core type",
        r"typed::build::|typed::verify::(compat|subst)|RenameRow|Worded|SubtractEffect"
        r"|::widen_|stripped_type|map_rows_|specialize::unify|_rigid_vars|_row_vars"
        r"|core::shape::|type_has_active_var|NativeShape|types::repr::Repr|emit::wide::"
        r"|residual_type|cells_tail|reify::row_vars|uniformity::(row_tail|arrow_payloads"
        r"|forced_source_type)|typed::CoreType|types::sig::|Properties>::core_fact",
    ),
    (
        "open",
        "depth of a checker type",
        r"types::ty::|tc::session::Tc>|tc::(subsume|context|env|infer)::|scheme_canon"
        r"|types::variance|elaborate::(subst_ty|show::)|show_for_type|ensure_show"
        r"|types::for_each_row_tail|diag::TypeError",
    ),
    (
        "open",
        "depth of a Core term",
        r"core::typed::|core::cbpv::|core::(json|identity_json|opt|traverse|builtins)::"
        r"|compiler::core::|eval::(node|atoms?)|codegen::emit|off_platform_builtins"
        r"|semantic_patch|driver::(dump|prune)::|debug::op_desc|CardExpr|LogicExpr",
    ),
    ("open", "nesting of imported modules", r"driver::front::|driver::elaborated"),
    ("open", "depth of rendered markup", r"docs::mdbook::"),
]


def strip_generics(name):
    out, depth = [], 0
    for ch in name:
        if ch == "<":
            depth += 1
        elif ch == ">":
            depth -= 1
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def short(name):
    """A stable display name: no hashes, closures or generic arguments."""
    name = CLOSURE.sub("", HASH.sub("", name))
    if not name.startswith("<"):
        return strip_generics(name)
    depth, end = 0, 0
    for end, ch in enumerate(name):
        depth += (ch == "<") - (ch == ">")
        if depth == 0:
            break
    inner, rest = name[1:end], strip_generics(name[end + 1 :])
    if " as " in inner:
        ty, tr = inner.split(" as ", 1)
        return f"<{strip_generics(ty)} as {strip_generics(tr)}>{rest}"
    return f"<{strip_generics(inner)}>{rest}"


def call_graph(target):
    edges = collections.defaultdict(set)
    for crate in CRATES:
        found = glob.glob(os.path.join(target, "debug", "build", crate, "*", "out", "*.ll"))
        found += glob.glob(
            os.path.join(target, "debug", "deps", crate.replace("-", "_") + "-*.ll")
        )
        if not found:
            sys.exit(f"no LLVM IR for {crate} under {target}")
        current = None
        with open(max(found, key=os.path.getmtime), errors="replace") as ir:
            for line in ir:
                if line.startswith("define "):
                    match = DEFINE.match(line)
                    current = match.group(1) if match else None
                    if current:
                        edges[current]
                elif line.startswith("}"):
                    current = None
                elif current and ("call " in line or "invoke " in line):
                    match = CALL.search(line)
                    if match and not match.group(1).startswith("llvm."):
                        edges[current].add(match.group(1))
    return edges


def cycles(edges):
    """Strongly connected components with a cycle, by an iterative search."""
    index, low, on_stack, stack, found, counter = {}, {}, set(), [], [], 0
    for root in list(edges):
        if root in index:
            continue
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack.add(root)
        work = [(root, iter(edges[root]))]
        while work:
            node, callees = work[-1]
            for callee in callees:
                if callee not in edges:
                    continue
                if callee not in index:
                    index[callee] = low[callee] = counter
                    counter += 1
                    stack.append(callee)
                    on_stack.add(callee)
                    work.append((callee, iter(edges[callee])))
                    break
                if callee in on_stack:
                    low[node] = min(low[node], index[callee])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
                if low[node] == index[node]:
                    members = []
                    while True:
                        member = stack.pop()
                        on_stack.discard(member)
                        members.append(member)
                        if member == node:
                            break
                    if len(members) > 1 or node in edges[node]:
                        found.append(members)
    return found


def demangle(names):
    tool = os.environ.get("LLVM_CXXFILT", "llvm-cxxfilt")
    out = subprocess.run(
        [tool], input="\n".join(names), capture_output=True, text=True, check=True
    )
    return dict(zip(names, out.stdout.split("\n")))


def classify(members):
    for kind, bound, pattern in RULES:
        if any(re.search(pattern, HASH.sub("", name)) for name in members):
            return kind, bound
    return None


def bypasses_gate(members, names, edges):
    """Whether recursion remains among `members` once every gate is removed."""
    kept = {name for name in members if not GATE.search(HASH.sub("", names[name]))}
    if len(kept) == len(members):
        return False
    inner = {name: [callee for callee in edges[name] if callee in kept] for name in kept}
    return bool(cycles(inner))


def rows(target):
    edges = call_graph(target)
    found = cycles(edges)
    names = demangle(sorted({name for members in found for name in members}))
    table, unmatched, ungated = {}, [], []
    for members in found:
        full = sorted({names[name] for name in members})
        if not any(OURS.search(name) for name in full):
            full_class = classify(full)
            if full_class is None or full_class[0] != "library":
                continue
        verdict = classify(full)
        shown = sorted({short(name) for name in full} - {""})
        ours = [name for name in shown if OURS.search(name)]
        if not ours and verdict and verdict[0] != "library":
            ours = sorted({HASH.sub("", name)[:WIDTH] for name in full if OURS.search(name)})
        shown = ours or shown
        label = " + ".join(shown[:SHOWN])
        if len(shown) > SHOWN:
            label += f" + {len(shown) - SHOWN} more"
        if verdict is None:
            unmatched.append(label)
            continue
        if verdict[0] == "fuel" and bypasses_gate(members, names, edges):
            ungated.append(label)
        table[label] = verdict
    if ungated:
        sys.exit("cycles that recurse around their gate:\n" + "\n".join(sorted(ungated)))
    if unmatched:
        sys.exit("cycles that match no rule:\n" + "\n".join(sorted(unmatched)))
    return [f"{kind}\t{bound}\t{label}" for label, (kind, bound) in sorted(table.items())]


def main():
    parser = argparse.ArgumentParser(description="List recursive call cycles.")
    parser.add_argument("target", help="the cargo target directory holding the IR")
    parser.add_argument("--check", action="store_true", help="fail if the table is stale")
    args = parser.parse_args()
    lines = sorted(rows(args.target))
    text = "class\tbound\tcycle\n" + "\n".join(lines) + "\n"
    if args.check:
        with open(TABLE) as table:
            if table.read() != text:
                sys.exit(f"{TABLE} is stale: rerun without --check")
        return
    with open(TABLE, "w") as table:
        table.write(text)
    counts = collections.Counter(line.split("\t", 1)[0] for line in lines)
    for kind, count in sorted(counts.items()):
        print(f"{count:4} {kind}")


if __name__ == "__main__":
    main()
