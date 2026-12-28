"""Profile a closed program on each machine route. Compare against a clean link."""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from frame_cost import run, ROOT

sys.path.insert(0, str(ROOT / "scripts"))
import seed
from runtime import CC

HERE = Path(__file__).resolve().parent
COMMANDS = dict(returned=1, suspended=5, transfer=1, install=2, bind=2, apply=3)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"unrecognized runtime at {old}")
    return text.replace(old, new)


def instrument(tmp, constructors, llvm):
    rt = tmp / "rt"
    seed.sources("runtime", rt)
    tags = {}
    for name, width in COMMANDS.items():
        tag, arity = constructors["$lower." + name]
        if arity != width or type(tag) is not int or tag in tags.values():
            raise ValueError("unexpected driver layout")
        tags[name] = tag
    header = "".join(f"#define TAG_{name.upper()} {tag}\n" for name, tag in tags.items())
    probe = (HERE / "continuation_probe.c").read_text()
    mem = (rt / "prism_mem.c").read_text()
    mem = once(mem, "long prism_live_cells = 0;", "long prism_live_cells = 0;\n" + header + probe)
    mem = once(mem, "prism_live_cells++;",
               "prism_live_cells++; if (peak < prism_live_cells) peak = prism_live_cells;")
    mem = once(mem, "prism_closures++;", "prism_closures++; captures += n_words;")
    mem = once(mem, "static void prism_alloc_report(void) {",
               "static void prism_alloc_report(void) {\n    report_samples();")
    (tmp / "mem.c").write_text(mem)
    # Match only exact helper ABI symbols. Preserve musttail call/return adjacency.
    guard = False
    out = []
    seen = set()
    hooks = {"@prismfn_ZslowerZddrive(": "sample_command",
             "@prismfn_ZslowerZdsequence(": "sample_delivery"}
    pending = None
    for line in llvm.splitlines():
        if line.startswith("define "):
            guard = "@prismfn_ZslowerZdguard(" in line
            pending = next((hook for symbol, hook in hooks.items() if symbol in line), None)
        if not (guard and "@prism_ref_get(" in line):
            line = re.sub(r"@prism_(taq_snoc|taq_concat|taq_uncons|ref_get|ref_new|ref_set)\(",
                          r"@probe_\1(", line)
        out.append(line)
        if pending and line == "entry:":
            if pending in seen:
                raise ValueError("duplicate helper")
            out.append(f"  call void @{pending}(i64 %arg0)")
            seen.add(pending)
            pending = None
    if seen != set(hooks.values()):
        raise ValueError("missing machine helper")
    out.extend("declare void @" + hook + "(i64)" for hook in hooks.values())
    # The guard's polling read stays uninstrumented.
    if any("@prism_ref_get(" in line for line in out):
        out.append("declare i64 @prism_ref_get(i64)")
    (tmp / "probe.ll").write_text("\n".join(out) + "\n")


def execute(tmp, rt, name, expected):
    extra = ["-I", "rt", "mem.c"] if name == "probe" else []
    run([CC, "-O0", "-Wno-override-module", name + ".ll", *extra, rt / "libprism_rt.a",
         rt / "libprism_libm.a", "-lm", "-pthread", "-o", name], tmp)
    p = run(["./" + name], tmp, PRISM_CHECK_LEAKS="1", PRISM_ALLOC_STATS="1", PRISM_EFFOP_STATS="1")
    if p.stdout != expected:
        raise ValueError((name, p.stdout[:200], expected[:200]))
    samples = {}
    counters = {}
    for line in p.stderr.decode().splitlines():
        if line.startswith("sample "):
            _, key, n = line.split()
            samples[key] = int(n)
        else:
            match = re.fullmatch(r"prism: (\d+) (.+)", line)
            if not match:
                raise ValueError(line)
            counters[match[2]] = int(match[1])
    if counters.get("cells leaked") != 0:
        raise ValueError(counters)
    return counters, samples


def profile(front, image, source, expected, level, general):
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp / "Input.pr").write_bytes(source)
        mode = "machine-save-general" if general else "machine-save"
        p = run([front, mode, "--opt", str(level), "--lib", image / "lib", "Input.pr"], tmp)
        _, doc, ir = p.stdout.split(b"\n", 2)
        (tmp / "clean.ll").write_bytes(ir)
        clean, _ = execute(tmp, image / "runtime", "clean", expected)
        instrument(tmp, json.loads(doc)["constructors"], ir.decode())
        counters, samples = execute(tmp, image / "runtime", "probe", expected)
        if clean != counters or not samples:
            raise ValueError((clean, counters))
        samples["driver_steps"] = sum(samples[k] for k in
                                      ("returned", "suspended", "transfers", "installs", "binds", "arrows"))
        return dict(mode=mode, level=level, counters=counters, samples=samples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("front", "image", "source", "expected"):
        parser.add_argument(key, type=lambda s: Path(s).resolve())
    parser.add_argument("--level", type=int, choices=range(3), default=2)
    args = parser.parse_args()
    for general in (False, True):
        print(json.dumps(profile(args.front, args.image, args.source.read_bytes(),
                                 args.expected.read_bytes(), args.level, general)), flush=True)
