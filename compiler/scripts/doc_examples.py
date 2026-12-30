"""Check prepared Markdown or an mdBook preprocessor stream using a standalone image."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
from html import escape
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory, NamedTemporaryFile
import textwrap
import time
import tomllib

PATH_DEPENDENCY = re.compile(r'path_dependency\(\s*"[^"]*",\s*"([^"]+)"')


@dataclass(frozen=True)
class Example:
    location: str
    source: str
    mode: str
    expected: str | None
    cacheable: bool


def prepare(code, module):
    lines = ["" if line == "#" else line.removeprefix("# ") for line in code.splitlines()]
    imports = []
    while lines and (not lines[0].strip() or lines[0].lstrip().startswith("import ")):
        imports.append(lines.pop(0))
    if module and module != "Prelude" and not any(
            re.match(rf"\s*import\s+{re.escape(module)}\b", line) for line in imports):
        imports.insert(0, f"import {module} (..)")
    body = "\n".join(lines)
    if not re.search(r"(?m)^(?:(?:pub|assume|total|replayable|opaque) )*(?:fn|type|class|instance|effect|newtype|alias|test|logic|pattern)\s", body):
        body = "fn main() =\n" + textwrap.indent(body, "  ")
    return "\n".join([*imports, body, ""])


FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})([^\n]*)\n(.*?)^ {0,3}\1[ \t]*$", re.M | re.S)


def examples(path, markdown):
    blocks = list(FENCE.finditer(markdown))
    for index, block in enumerate(blocks):
        attrs = re.split(r"[,\s]+", block[2].strip())
        if attrs[0] != "prism" or {"ignore", "def", "sig"}.intersection(attrs):
            continue
        where = f"{path}:{markdown.count(chr(10), 0, block.start()) + 2}"
        module = next((a[4:] for a in attrs if a.startswith("mod=")), "")
        expected = None
        if index + 1 < len(blocks):
            other = blocks[index + 1]
            if other[2].strip() == "output" and not markdown[block.end():other.start()].strip():
                expected = other[3]
        mode = "compile_fail" if "compile_fail" in attrs else "check"
        if mode == "check" and expected is not None and "no_run" not in attrs:
            mode = "run"
        yield Example(where, prepare(block[3], module), mode, expected, "no_cache" not in attrs)


def chapter_list(items):
    for item in items:
        if isinstance(item, dict) and "Chapter" in item:
            chapter = item["Chapter"]
            yield chapter
            yield from chapter_list(chapter.get("sub_items", []))


def inject_references(items, source):
    """Follow sibling module links from generated reference indexes once."""
    chapters = list(chapter_list(items))
    seen = {chapter.get("path") for chapter in chapters}
    for chapter in chapters:
        path = chapter.get("source_path") or chapter.get("path") or ""
        if not re.fullmatch(r"(?:stdlib|packages/[A-Za-z0-9._-]+)/index[.]md", path):
            continue
        root = source
        if path == "stdlib/index.md" and os.getenv("PRISM_DOC_REFERENCE"):
            root = Path(os.environ["PRISM_DOC_REFERENCE"]).resolve()
            chapter["content"] = (root / path).read_text()
        links = re.findall(r"^- \[([^\]]+)\]\(\./([\w.-]+[.]md)\)", chapter["content"], re.M)
        children = chapter.setdefault("sub_items", [])
        for name, page in links:
            relative = (Path(path).parent / page).as_posix()
            if relative in seen:
                continue
            file = (root / relative).resolve()
            if not file.is_relative_to(root):
                raise ValueError(f"chapter outside source tree: {file}")
            children.append({"Chapter": dict(
                name=name, path=relative, source_path=relative, content=file.read_text(),
                number=[*(chapter.get("number") or []), len(children) + 1],
                parent_names=[*chapter.get("parent_names", []), chapter["name"]], sub_items=[])})
            seen.add(relative)


def visible_spans(code, source, spans):
    """Map prepared UTF-8 offsets back through injected imports, indent and hidden lines."""
    shown, segments = [], []
    cursor = offset = 0
    prepared = source.encode()
    # Consume each original line exactly once, even when identical lines recur.
    for line in code.splitlines():
        hidden = line == "#" or line.startswith("# ")
        raw = ("" if line == "#" else line.removeprefix("# ")).encode()
        while cursor < len(prepared):
            end = prepared.index(b"\n", cursor)
            actual = prepared[cursor:end]
            cursor = end + 1
            if actual == raw or actual == b"  " + raw or not (actual.strip() or raw.strip()):
                break
        else:
            raise ValueError("prepared snippet lost a source line")
        if hidden:
            continue
        shown.append(line)
        if raw.strip():
            segments.append((end - len(raw), end, offset))
        offset += len(raw) + 1
    visible = "\n".join(shown)
    mapped = {}
    for row in spans:
        lo, hi = row["start"], row["end"]
        start = next((v + lo - a for a, b, v in segments if a <= lo < b), None)
        end = next((v + hi - a for a, b, v in segments if a < hi <= b), None)
        if start is not None and end is not None and start < end:
            mapped[start, end] = {**row, "start": start, "end": end}
    return visible, sorted(mapped.values(), key=lambda r: (r["start"], -r["end"]))


def typed_html(text, spans):
    data = text.encode()
    result, stack = [], []
    pos = 0
    for row in spans:
        start, end = row["start"], row["end"]
        while stack and stack[-1] <= start:
            limit = stack.pop()
            result.append(escape(data[pos:limit].decode()) + "</span>")
            pos = limit
        if stack and end > stack[-1]:
            continue
        result.append(escape(data[pos:start].decode()))
        level = ' data-level="hole"' if row.get("level") == "hole" else ""
        result.append(f'<span class="prism-type-span" tabindex="0"{level} data-type="' +
                      escape(row["type"], quote=True) + '">')
        stack.append(end)
        pos = start
    while stack:
        limit = stack.pop()
        result.append(escape(data[pos:limit].decode()) + "</span>")
        pos = limit
    return "".join(result) + escape(data[pos:].decode())


def package_of(path):
    match = re.match(r"^packages/([a-zA-Z0-9_-]+)/", path or "")
    return match[1] if match else ""


def render_chapters(items, failures, contexts):
    for item in items:
        if not isinstance(item, dict) or "Chapter" not in item:
            continue
        chapter = item["Chapter"]
        content = chapter["content"]
        modules, reports = contexts.get(package_of(chapter["path"]), ({}, {}))
        fragments = {case.location: case for case in examples(chapter["path"], content)}

        def render(block):
            line = content.count("\n", 0, block.start()) + 2
            case = fragments.get(f"{chapter['path']}:{line}")
            if not case:
                attrs = re.split(r"[,\s]+", block[2].strip())
                if attrs[0] != "prism":
                    return block[0]
                classes = " ".join(a for a in attrs[1:] if re.fullmatch(r"(?:ignore|sig|def|h-[0-9a-f]+)", a))
                return f'<pre><code class="language-prism {classes}">{escape(block[3].rstrip(chr(10)))}</code></pre>'
            if case.location in failures:
                kind = "err"
            elif case.mode == "compile_fail":
                kind = "cfail"
            elif "no_run" in block[2]:
                kind = "norun"
            elif re.search(r"(?m)^fn main\s*\(", case.source):
                kind = "run"
            else:
                kind = "check"
            spans = reports.get(case.location, [])
            visible, mapped = visible_spans(block[3], case.source, spans)
            source = escape(case.source, quote=True).replace("\n", "&#10;")
            typed = attrs = ""
            if mapped and kind != "err":
                payload = json.dumps(dict(format="prism-typespans-v1", spans=mapped), ensure_ascii=False)
                attrs = f' data-typespans="{escape(payload, quote=True)}"'
                typed = " prism-typed"
            return (f'<pre><code class="language-prism {kind}{typed}" data-prism-source="{source}"{attrs}>'
                    f'{typed_html(visible, mapped) if typed else escape(visible)}</code></pre>')

        chapter["content"] = FENCE.sub(render, content)
        if fragments and modules:
            bundle = json.dumps(modules).replace("<", r"\u003c")
            chapter["content"] += f'\n<script class="prism-modules" type="application/json">{bundle}</script>\n'
        render_chapters(chapter.get("sub_items", []), failures, contexts)


def chapters(items):
    for chapter in chapter_list(items):
        yield from examples(chapter["path"], chapter["content"])


def local_dependencies(package):
    """Dependency paths, read from either manifest without running a compiler."""
    if (package / "prism.pr").is_file():
        return PATH_DEPENDENCY.findall((package / "prism.pr").read_text())
    if not (package / "prism.toml").is_file():
        return []
    config = tomllib.loads((package / "prism.toml").read_text())
    return [dep["path"] for dep in config.get("dependencies", {}).values()
            if isinstance(dep, dict) and "path" in dep]


def package_roots(folder):
    """Use the same local package closure in native checks and browser edits."""
    boundary = folder.parent.resolve()
    roots, pending = [], [folder.resolve()]
    while pending:
        package = pending.pop()
        if not package.is_relative_to(boundary):
            raise ValueError(f"package outside documentation workspace: {package}")
        source = (package / "src").resolve()
        if not source.is_relative_to(package):
            raise ValueError(f"source outside package: {source}")
        if source in roots:
            continue
        roots.append(source)
        pending.extend((package / path).resolve() for path in local_dependencies(package))
    return roots


def module_sources(roots):
    modules = {}
    for root in roots:
        if not root.is_dir():
            raise ValueError(f"missing module directory: {root}")
        for file in sorted(root.rglob("*.pr")):
            if not file.resolve().is_relative_to(root.resolve()):
                raise ValueError(f"module outside root: {file}")
            name = ".".join(file.relative_to(root).with_suffix("").parts)
            if name != "Main" and re.fullmatch(r"[A-Z]\w*(?:[.][A-Z]\w*)*", name):
                modules.setdefault(name, file.read_text())
    return modules


def identity(image):
    # The evaluator runs in Playground mode with a fixed trace, seed, empty
    # stdin and no host arguments. Hash the runner too, including its flags.
    h = hashlib.sha256(Path(__file__).read_bytes())
    for directory in ("bin", "runtime", "lib/packages"):
        for file in sorted((image / directory).rglob("*")):
            if file.is_file():
                h.update(file.relative_to(image).as_posix().encode() + b"\0")
                with file.open("rb") as stream:
                    h.update(hashlib.file_digest(stream, "sha256").digest())
    return h.hexdigest()


IMPORT = re.compile(r"\bimport\b\s*([A-Z]\w*(?:[.][A-Z]\w*)*)?")


def dependencies(source, graph):
    # Over-approximate imports, including those in string literals. Unrecognised
    # forms conservatively depend on the entire module search path.
    seen, pending = set(), ["Prelude"]
    pending.extend(imports(source))
    while pending:
        name = pending.pop()
        if not name:
            return sorted(graph)
        if name not in seen:
            seen.add(name)
            pending.extend(graph.get(name, ()))
    return sorted(seen)


def imports(text):
    # Prose in doc comments frequently mentions "import" without a module.
    text = re.sub(r"(?m)^[ \t]*--.*$", "", text)
    for match in IMPORT.finditer(text):
        yield None if text[match.end():].lstrip().startswith(".") else match[1]


def fingerprints(modules):
    return {k: hashlib.sha256(v.encode()).hexdigest() for k, v in modules.items()}


def read_report(path, key):
    try:
        record = json.loads(path.read_bytes())
        status, output, spans = record["report"]
        if (status in ("ok", "rejected") and isinstance(output, str)
                and isinstance(spans, list) and record["digest"] == checksum(key, record["report"])):
            return status, output, spans
    except (OSError, ValueError, TypeError, KeyError):
        pass
    return None


def checksum(key, report):
    return hashlib.sha256(json.dumps([key, report]).encode()).hexdigest()


def output_lines(text):
    # The reference doctest format compares lines without trailing spaces.
    return [line.rstrip() for line in text.splitlines()]


def run(cases, image, cache, jobs, timeout, contexts):
    started = time.monotonic()
    if cache:
        cache = cache / identity(image)
        cache.mkdir(parents=True, exist_ok=True)
    standard = module_sources([image / "lib/std"])
    standard["Prelude"] = (image / "lib/prelude.pr").read_text()
    hashes = fingerprints(standard)
    graph = {name: list(imports(text)) for name, text in standard.items()}
    inputs = {}
    for package, (modules, _) in contexts.items():
        edges = graph.copy()
        for name, text in modules.items():
            edges[name] = edges.get(name, []) + list(imports(text))
        inputs[package] = edges, fingerprints(modules)

    tasks, keys = {}, []
    for i, case in enumerate(cases):
        package = package_of(case.location)
        edges, local = inputs[package]
        closure = [(name, hashes.get(name), local.get(name))
                   for name in dependencies(case.source, edges)]
        # A run also checks its input. An expectation is never part of the key.
        execute = case.mode == "run"
        reuse = not execute or case.cacheable
        key = checksum(case.source, [closure, None if reuse else i])
        keys.append(key)
        if execute or key not in tasks:
            tasks[key] = (package, case.source, execute, reuse)

    def evaluate(key):
        package, source, execute, reuse = tasks[key]
        modules = contexts[package][0]
        tool = image / "bin/frontend"
        args = ["doc-run" if execute else "doc-check", "--lib", str(image / "lib")]
        digest = checksum(key, args[0])
        receipt = cache / digest if cache and reuse else None
        if receipt:
            cached = read_report(receipt, digest)
            if cached:
                return (*cached, True)
        with TemporaryDirectory() as tmp:
            for name, content in modules.items():
                path = Path(tmp, *name.split(".")).with_suffix(".pr")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
            Path(tmp, "Main.pr").write_text(source)
            env = dict(PATH=os.defpath, HOME=tmp, PRISM_HOME=str(image), LC_ALL="C")
            deadline = time.monotonic() + timeout
            try:
                result = subprocess.run([tool, *args, "Main.pr"], env=env,
                                        cwd=tmp, stdin=subprocess.DEVNULL, capture_output=True,
                                        text=True, timeout=timeout)
                # For an intentional typed hole, require a checked replacement
                # at this exact site. Do not accept a parse or name failure.
                if (not execute and result.returncode == 1 and "unsupported declaration" in result.stdout
                        and re.search(r"\?\w+", source)):
                    holes = subprocess.run([image / "bin/prism", "check", "--at-hole", "--json", "Main.pr"],
                                           env=env, cwd=tmp, stdin=subprocess.DEVNULL,
                                           capture_output=True, text=True, timeout=deadline - time.monotonic())
                    if holes.returncode == 0:
                        sites = json.loads(holes.stdout)
                        if sites and all(site["candidates"] for site in sites):
                            spans = [dict(start=h["start"], end=h["end"], type=h["expected"], level="hole")
                                     for h in sites]
                            result = None
            except subprocess.TimeoutExpired:
                return "error", "timeout", [], False
        if result is None:
            status, output = "ok", ""
        elif result.returncode == 0:
            report = json.loads(result.stdout)
            status, output, spans = "ok", report["output"], report["spans"]
            if report.get("cacheable") is False:
                receipt = None
        elif not execute and result.returncode == 1 and result.stdout.startswith("["):
            diagnostics = json.loads(result.stdout)
            if not diagnostics or any(d.get("schema") != "prism.diagnostic/1"
                                      or d.get("primary") is None for d in diagnostics):
                return "error", result.stdout, [], False
            status, output, spans = "rejected", result.stdout, []
        else:
            return "error", result.stderr or result.stdout or str(result.returncode), [], False
        if receipt:
            with NamedTemporaryFile(mode="w", dir=cache, delete=False) as out:
                report = [status, output, spans]
                json.dump(dict(report=report, digest=checksum(digest, report)), out)
            os.replace(out.name, receipt)
        return status, output, spans, False

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = dict(zip(tasks, pool.map(evaluate, tasks)))
    errors = []
    for case, key in zip(cases, keys):
        status, output, spans, _ = results[key]
        contexts[package_of(case.location)][1][case.location] = spans
        if status != ("rejected" if case.mode == "compile_fail" else "ok"):
            errors.append(f"{case.location}: {case.mode} got {status}: {output}")
        elif case.mode == "run" and output_lines(case.expected) != output_lines(output):
            errors.append(f"{case.location}: expected {case.expected!r}, got {output!r}")
    hits = sum(row[3] for row in results.values())
    runs = sum(task[2] and not results[key][3] for key, task in tasks.items())
    print(f"{len(cases)} examples, {len(tasks)-hits-runs} checks, {runs} runs, "
          f"{hits} cached, {time.monotonic()-started:.2f}s", file=sys.stderr)
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--modules", action="append", type=Path, default=[])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--mdbook", action="store_true")
    parser.add_argument("files", nargs="*")
    args = parser.parse_args()
    if args.mdbook:
        if args.files[:1] == ["supports"]:
            return
        context, book = json.load(sys.stdin)
        items = book["items"] if "items" in book else book["sections"]
        if "root" in context:
            source = context.get("config", {}).get("book", {}).get("src", "src")
            inject_references(items, (Path(context["root"]) / source).resolve())
        cases = chapters(items)
    else:
        if not args.files:
            parser.error("provide Markdown files or --mdbook")
        cases = (x for path in args.files for x in examples(path, Path(path).read_text()))
    if args.jobs < 1 or not 0 < args.timeout < float("inf"):
        parser.error("jobs and timeout must be positive")
    cases = list(cases)
    contexts = {}
    for package in dict.fromkeys(package_of(case.location) for case in cases):
        roots = list(args.modules)
        if package and args.mdbook and "root" in context:
            roots.extend(package_roots(Path(context["root"]).parent / "packages" / package))
        contexts[package] = module_sources(roots), {}
    errors = run(cases, args.image.resolve(), args.cache, args.jobs, args.timeout, contexts)
    for error in errors:
        print(error, file=sys.stderr)
    if errors and (not args.mdbook or os.getenv("PRISM_MDBOOK_STRICT") == "1"):
        raise SystemExit(1)
    if args.mdbook:
        render_chapters(items, {e.split(": ", 1)[0] for e in errors}, contexts)
        json.dump(book, sys.stdout)


if __name__ == "__main__":
    main()
