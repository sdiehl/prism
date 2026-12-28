"""Render mdBook chapters and prism-index-v1 from one self-hosted library check."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

CLASSES = ["kw", "ctor", "op", "ty", "lit", "num", "str", "com"]
KINDS = {"fn": "value", "data": "type", "newtype": "type", "type-synonym": "synonym"}
GROUPS = {
    "Types": {"type", "synonym"},
    "Effects": {"effect"},
    "Type Classes": {"class"},
    "Instances": {"instance"},
    "Functions and Values": {"value", "const"},
}


def digest(*parts):
    return sha256("\0".join(parts).encode()).hexdigest()


def pack(spans):
    # The viewer rebases byte offsets to UTF-16 when decoding prism-index-v1.
    end = 0
    result = []
    for a, b, tag in sorted(spans):
        if a >= end and b > a:
            result.extend((a - end, b - a, tag))
            end = b
    return " ".join(map(str, result))


def comments(text):
    # Attach only adjacent doc blocks, ignoring ordinary implementation comments.
    return {
        m.end(): re.sub(r"^-- ?", "", m[0], flags=re.M).removeprefix("| ").strip()
        for m in re.finditer(r"^-- \|[^\n]*\n(?:--(?! \|)[^\n]*\n)*", text, re.M)
    }


def page(module, definitions):
    name = "Base" if module.get("prelude") else module["dotted"]
    parts = [
        f"# {name}",
        f"<!-- Generated from {module['path']} by the self-hosted compiler. -->",
        module.get("doc"),
    ]
    for group, kinds in GROUPS.items():
        rows = [d for _, d in definitions if d["kind"] in kinds and d["vis"] != "private"]
        if not rows:
            continue
        parts.append(f"## {group}")
        for d in rows:
            title = d["name"]
            if group == "Functions and Values":
                mode, body = "sig", f"{title} : {d['ty']}"
            else:
                mode, body = "def", d["source"]
                if d["kind"] == "instance":
                    body = body.splitlines()[0]
            parts.extend([f"### `{title}`", f"```prism,{mode},h-{d['hash']}\n{body}\n```", d.get("doc")])
    text = "\n\n".join(filter(None, parts)) + "\n"
    if name != "Base":
        text = re.sub(r"^```prism(?:,no_run|,compile_fail)?$", rf"\g<0>,mod={name}", text, flags=re.M)
    return text


def definitions(module, items, facts):
    text = module["source"]
    raw = text.encode()
    docs = comments(text)
    # Convert comment end positions once, before slicing at compiler byte offsets.
    by_line = {len(text[:end].encode()): doc for end, doc in docs.items()}
    if text.startswith("-- |") and docs:
        module["doc"] = by_line.pop(min(by_line))
    owner = module["dotted"]
    for item in items:
        kind = item["kind"]
        if kind == "import":
            continue
        name = item["name"]
        vis = (
            "opaque"
            if item.get("vis") == "opaque"
            else ("public" if item.get("vis") or kind == "instance" or owner == "Prelude" else "private")
        )
        key = (
            name
            if owner == "Prelude" or kind == "instance"
            else owner + ("@" if vis == "private" else ".") + name
        )
        a, b = item["span"]
        source = raw[a:b].decode()
        d = dict(
            id=key,
            name=name,
            module=owner,
            kind=KINDS.get(kind, kind),
            vis=vis,
            source=source,
            span=dict(start=a, end=b),
            hash=digest(key, source),
        )
        doc = by_line.get(raw.rfind(b"\n", 0, a) + 1)
        if doc:
            d["doc"] = doc
        members = []
        for member in item.get("ctors", item.get("ops", item.get("methods", []))):
            lo, hi = member["span"]
            members.append(dict(name=member["name"], start=lo - a, end=hi - a))
        if members and kind != "instance":
            d["members"] = members
        if kind in ("fn", "const") and name not in facts:
            raise ValueError(f"missing checked signature for {key}")
        if kind in ("fn", "const"):
            d["ty"] = facts[name][0]
            if effect_row(d["ty"]):
                d["effects"] = effect_row(d["ty"])
        yield item, d


def exports(rows, private=False):
    table = {}
    for _, d in rows:
        if private or d["vis"] != "private":
            table[d["name"]] = d
            if d["kind"] != "instance" and (private or d["vis"] != "opaque"):
                for member in d.get("members", []):
                    table[member["name"]] = d
    return table


def imports(items, tables):
    names = {}
    for item in items:
        if item["kind"] == "import":
            path = ".".join(item["path"])
            for name, d in tables[path].items():
                names[path + "." + name] = d
                if item.get("glob") or name in item.get("names", []):
                    names[name] = d
    return names


def walk(tree):
    if isinstance(tree, list):
        for x in tree:
            yield from walk(x)
    elif isinstance(tree, dict):
        yield tree
        for x in tree.values():
            yield from walk(x)


def variable_sites(tree, bound=frozenset()):
    """Free value occurrences only. A local can mask a library function."""
    if isinstance(tree, list):
        for sub in tree:
            yield from variable_sites(sub, bound)
    elif isinstance(tree, dict):
        kind = tree.get("kind")
        if kind == "var" and "span" in tree and tree["name"] not in bound:
            yield tuple(tree["span"])
        local = set()
        for param in tree.get("params", []):
            if isinstance(param, str):
                local.add(param)
            elif "name" in param:
                local.add(param["name"])
        if kind == "let":
            local.add(tree.get("name"))
        for node in walk(tree.get("pat")):
            if node.get("kind") == "var":
                local.add(node["name"])
        for key, value in tree.items():
            if key != "pat":
                yield from variable_sites(value, bound | local if key in ("body", "guard") else bound)


def builtins(text):
    for line in text.splitlines():
        kind, name, *sig = line.split("\t")
        if kind == "value":
            yield dict(name=name, kind="value", signature=sig[0])
        elif name in {"Fail", "IO"}:
            yield dict(name=name, kind="effect", signature="Effect")
        else:
            yield dict(
                name=name,
                kind="type",
                signature="Type",
                doc="The unit type, inhabited by ()." if name == "Unit" else "",
            )


def signature_spans(defs, symbols, run, tmp, edges):
    # Lex all signatures in one batch. No second type lexer in the viewer.
    nominal = {d["id"] for d in defs if d["kind"] in ("type", "synonym")}
    fields = [
        (d, key, prefix)
        for d in defs
        for key, prefix in (("ty", "ty"), ("effects", "eff"))
        if d.get(key)
    ]
    file = tmp / "Signatures.pr"
    file.write_text("".join(d[key] + "\n" for d, key, _ in fields))
    tokens = sorted(json.loads(run("tokens", file)))
    start = 0
    for d, key, prefix in fields:
        raw = d[key].encode()
        refs, spans = [], []
        for i in range(bisect_left(tokens, [start]), len(tokens)):
            a, b, cls = tokens[i]
            if a >= start + len(raw):
                break
            lo, hi = a - start, b - start
            word = raw[lo:hi].decode()
            if word == "forall":
                cls = "kw"
            if cls in CLASSES:
                spans.append((lo, hi, CLASSES.index(cls)))
            if word in symbols:
                target = symbols[word]
                refs.append(dict(start=lo, end=hi, target=target))
                if key == "ty" and target in nominal and target != d["id"]:
                    edges.add((d["id"], target, "uses-type"))
        d[prefix + "_refs"] = refs
        d[prefix + "_tokens"] = pack(spans)
        start += len(raw) + 1


def effect_row(sig):
    body = sig.split(" given ")[0]
    if not body.endswith("}") or " ! {" not in body:
        return ""
    return body.rsplit(" ! ", 1)[1]


def annotate(rows, facts, tokens, names, edges, types, primitives):
    tokens.sort()
    for item, d in rows:
        a, b = item["span"]
        raw = d["source"].encode()
        colors, refs, hovers = [], [], []
        sites = set(variable_sites(item))
        params = {p["name"] for p in item.get("params", []) if isinstance(p, dict) and "name" in p}
        bindings, uses = {}, {}
        checks = [d["name"]]
        if d["kind"] == "instance":
            checks = [d["name"] + "." + m["name"] for m in item["methods"]]
        nodes = {}
        for key in checks:
            sig, spans = facts.get(key, ("", []))
            nodes.update({(x, y): ty for x, y, ty in spans})
            for label in re.findall(r"(?:^|, )([\w.]+)", effect_row(sig)[1:].split("|")[0]):
                target = names.get(label)
                edges.add((d["id"], target["id"] if target else label, "performs"))
        for node in walk(item):
            if node.get("kind") == "handle":
                for arm in node.get("arms", []):
                    target = names.get(arm.get("op"))
                    if target:
                        edges.add((d["id"], target["id"], "handles"))
        for i in range(bisect_left(tokens, [a]), len(tokens)):
            x, y, cls = tokens[i]
            if x >= b:
                break
            if y > b:
                continue
            lo, hi = x - a, y - a
            if cls in CLASSES:
                colors.append((lo, hi, CLASSES.index(cls)))
            if cls not in ("id", "ctor", "ty"):
                continue
            word = raw[x - a : y - a].decode()
            if word in params:
                bindings.setdefault(word, (lo, hi))
            if (x, y) in nodes:
                ty = nodes[x, y]
                tag = types.setdefault(ty, len(types))
                hovers.append((lo, hi, tag))
                uses.setdefault(word, tag)
            if word[0].islower() and (x, y) not in sites:
                continue
            target = names.get(word)
            if not target:
                if word in primitives:
                    refs.append(dict(start=lo, end=hi, target=word))
                continue
            if target is d:
                continue
            refs.append(dict(start=lo, end=hi, target=target["id"]))
            kind = {"type": "uses-type", "synonym": "uses-type", "value": "calls", "const": "calls"}.get(
                target["kind"]
            )
            if target["kind"] == "class" and item.get("class") == word:
                kind = "instance-of"
            if kind:
                edges.add((d["id"], target["id"], kind))
        for name, span in bindings.items():
            if name in uses:
                hovers.append((*span, uses[name]))
        d.update(tokens=pack(colors), types=pack(hovers), refs=refs)


def expand_constants(defs, edges):
    # Source refs keep the written name. Calls follow the inlined constant.
    constants = {d["id"]: [] for d in defs if d["kind"] == "const"}
    for src, dst, kind in edges:
        if kind == "calls" and src in constants:
            constants[src].append(dst)
    for src, dst, kind in list(edges):
        if kind != "calls" or dst not in constants:
            continue
        edges.remove((src, dst, kind))
        todo, seen = [dst], set()
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in constants:
                todo.extend(constants[name])
            else:
                edges.add((src, name, kind))


def generate(frontend, lib, out, index, tmp):
    def run(*args):
        return subprocess.check_output([frontend, *args], text=True)

    files = {"Prelude": lib / "prelude.pr"}
    for file in sorted((lib / "std").rglob("*.pr")):
        files[".".join(file.relative_to(lib / "std").with_suffix("").parts)] = file
    entry = tmp / "Reference.pr"
    entry.write_text("".join(f"import {m}\n" for m in files if m != "Prelude") + "fn main() = ()\n")
    facts = defaultdict(dict)
    for line in run("reference", "--lib", lib, entry).splitlines():
        row = json.loads(line)
        if len(row) != 4:
            raise ValueError(f"library inference failed: {row}")
        owner, name, sig, nodes = row
        facts["Prelude" if owner == "Base" else owner][name] = sig, nodes
    modules, items, rows = {}, {}, {}
    for name, file in files.items():
        ast = json.loads(run(file))
        module = dict(
            dotted=name,
            path="lib/" + file.relative_to(lib).as_posix(),
            source=ast["source"]["text"],
            prelude=name == "Prelude",
        )
        modules[name] = module
        items[name] = ast["items"]
        rows[name] = list(definitions(module, items[name], facts[name]))
    compiler = ast["compiler"]
    root = digest(*(digest(m, module["source"]) for m, module in modules.items()))
    scheme = "prism-source-v1"
    if out:
        out.mkdir(parents=True, exist_ok=True)
        lines = [
            "# Standard Library",
            "",
            "Signatures are inferred by the self-hosted Prism compiler.",
            "",
            f"Source digest (`{scheme}`, Prism {compiler}) — `{root}`",
            "",
            "## Modules",
            "",
        ]
        for name, module in modules.items():
            title = "Base" if name == "Prelude" else name
            file = title.lower().replace(".", "-") + ".md"
            intro = module.get("doc", "").split("\n\n")[0].replace("\n", " ")
            lines.append(f"- [{title}](./{file})" + (" - " + intro if intro else ""))
            (out / file).write_text(page(module, rows[name]))
        (out / "index.md").write_text("\n".join(lines) + "\n")
    if index:
        tables = {name: exports(ds) for name, ds in rows.items()}
        base = imports(items["Prelude"], tables) | tables["Prelude"]
        primitives = list(builtins(run("--primitives")))
        symbols = {p["name"]: p["name"] for p in primitives}
        edges, types = set(), {}
        for name, file in files.items():
            names = base | imports(items[name], tables) | exports(rows[name], True)
            annotate(
                rows[name], facts[name], json.loads(run("tokens", file)), names, edges, types, symbols
            )
        defs = [d for ds in rows.values() for _, d in ds]
        if len({d["id"] for d in defs}) != len(defs):
            raise ValueError("duplicate definition id")
        symbols.update({d["id"]: d["id"] for d in defs})
        signature_spans(defs, symbols, run, tmp, edges)
        expand_constants(defs, edges)
        payload = dict(
            envelope=dict(
                format="prism-index-v1",
                scheme=scheme,
                compiler=compiler,
                contract=root,
                title="Standard Library",
                tests="empty",
            ),
            modules=list(modules.values()),
            defs=defs,
            builtins=primitives,
            token_classes=CLASSES,
            type_table=list(types),
            edges=[{"from": a, "to": b, "kind": k} for a, b, k in sorted(edges)],
        )
        index.parent.mkdir(parents=True, exist_ok=True)
        index.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n")
        print(f"{len(modules)} modules, {len(defs)} definitions, {len(edges)} edges")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontend", required=True, type=Path)
    parser.add_argument("--lib", required=True, type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--index", type=Path)
    args = parser.parse_args()
    if not args.out and not args.index:
        parser.error("provide --out or --index")
    with TemporaryDirectory() as tmp:
        generate(args.frontend, args.lib, args.out, args.index, Path(tmp))
