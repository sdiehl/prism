"""Reproduce the implicit namespace with the installed predecessor.

The ABI transition starts with the published library's typed groups. Each row
contains a binding, optional constraints and the group bytes after the object
header (no claimed member digest). Constants have a signature and literal
instead. These are checked inputs like the runtime, not a general elaborator
for changes to the prelude. Never rebind old groups to a different library.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build import ROOT
from native_bootstrap import environment, link_tools
from runtime import CC
from rebuild import tree_digest
import seed

# The v2 library root and group contracts apply only to this exact input.
LIBRARY = "5d068864cb8a14a99fd2980090f72f4da5c2a61184e581080f052bea496da4f8"
ROWS = "aa657fb0b29fb4f4313482c16a25ed2884ec0394d7f4c333f8d5a5ab52ff0cc4"


def render(rows, schemes):
    if sha256(rows).hexdigest() != ROWS:
        raise ValueError("implicit namespace differs from the published ABI")
    entries = rows.decode().splitlines()
    expected = {s[5:].split("\t")[0].replace("@", ".") for s in entries if s.startswith("type ")}
    checked = {s.split("\t")[0].removeprefix("<prelude>.") for s in schemes.splitlines()}
    if expected | {"Empty.main"} != checked:
        raise ValueError("checked prelude declarations differ from the typed groups")
    quoted = json.dumps("\n".join(entries), ensure_ascii=False).replace("{", "\\{").replace("}", "\\}")
    return ("-- | Implicit namespace and checked signatures from the pinned library.\n"
            "-- Regenerate with scripts/semantic_prelude.py.\n"
            f"pub let implicit_rows =\n  {quoted}\n")


RELEASE_LIBRARY = "79c722e7b3ca06df5c605ac0cb3b7b2ef2d49523fa09bc6065c46ec46eddfb70"


def require_library(lib, *, release=False):
    pair = tree_digest(lib / "prelude.pr") + tree_digest(lib / "std")
    if sha256(pair.encode()).hexdigest() != (RELEASE_LIBRARY if release else LIBRARY):
        raise ValueError("cannot reuse the published ABI for a changed library")


# Only signatures can be compared across elaborators. No row aliases a
# published body hash to the successor's different dictionary representation.
PUBLISHED_SCHEMES = "9ca6d442ed4ffa45c8a1c4ecfba0ec6ef026e55e72d5c019776b374d827e34c8"
PUBLISHED_ROOT = "3a609dd926de4622d8c1df11bd50c2cfa791730dd0017b4d63e8f67a1580b056"


def compatibility(source):
    literal = source.read_text().split("pub let implicit_rows =", 1)[-1].strip()
    rows = json.loads(literal.replace(r"\{", "{").replace(r"\}", "}")) + "\n"
    if sha256(rows.encode()).hexdigest() != ROWS:
        raise ValueError("implicit namespace differs from the published ABI")
    return rows.splitlines()


def migration(source, abi, root):
    rows = compatibility(source)
    raw = seed.checked(ROOT / "scripts/published.abi", PUBLISHED_SCHEMES)
    old = [line.split("\t") for line in raw.read().decode().splitlines()]
    if [key for key, _, _ in old] != [r.split("\t")[0][5:] for r in rows if r.startswith("type ")]:
        raise ValueError("incomplete prelude signature mapping")
    header, *entries = abi.splitlines()
    if header != "prism.checked-schemes/1":
        raise ValueError("unexpected checked schemes")
    current = dict(row.split("\t") for row in entries)
    if len(entries) != len(current):
        raise ValueError("duplicate checked declaration")
    report = [f"prism.library-migration/1\t{seed.STANDARD}\t{PUBLISHED_ROOT}\t{root}"]
    for key, name, before in old:
        after = current.get(name)
        status = "removed" if after is None else "same-scheme" if before == after else "changed"
        if root == PUBLISHED_ROOT and status != "same-scheme":
            raise ValueError(f"published signature differs for {name}")
        report.append(f"{key}\t{name}\t{before}\t{after or '-'}\t{status}")
    return "\n".join(report) + "\n"


def generate(previous, lib, work, env):
    require_library(lib)
    path = ROOT / "vendor/prelude.groups"
    seed.checked(path, seed.GROUPS)
    work.mkdir()
    for name in ("Common/Content", "Reports/Problem", "Common/Refusal", "Store/Object", "Store/Tags", "Semantic/Group"):
        local = work / (name + ".pr")
        local.parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT / "src" / (name + ".pr"), local)
    shutil.copyfile(ROOT / "scripts/Ambient.pr", work / "Ambient.pr")
    (work / "Empty.pr").write_text("fn main() = ()\n")
    worker = previous / "bin/frontend"
    if not worker.is_file():
        worker = work / "bin/frontend"
        worker.parent.mkdir()
        worker.symlink_to(previous / "bin/prism")
    schemes = subprocess.check_output([worker, "schemes", "--lib", lib, "Empty.pr"],
                                      cwd=work, env=env, text=True)
    subprocess.run([previous / "bin/prism", "build", "Ambient.pr", "--backend-opt", "0",
                    "-o", "ambient"], cwd=work, env=env, check=True)
    rows = subprocess.check_output([work / "ambient", lib / "prelude.pr", path], cwd=work, env=env)
    return render(rows, schemes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        env = environment(base, link_tools(base))
        del env["PRISM_FRONTEND"]
        env["PRISM_CC"] = str(Path(shutil.which(CC)).absolute())
        seed.sources("lib", base / "lib")
        text = generate(args.previous.resolve(), base / "lib", base / "generator", env)
        output = ROOT / "src/Semantic/Prelude.pr"
        if args.check:
            if output.read_text() != text:
                raise SystemExit("stale semantic prelude")
        else:
            output.write_text(text)
