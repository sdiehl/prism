"""Build static assets for the browser worker from a standalone installation."""
import argparse
import gzip
import json
from pathlib import Path
import shutil
import subprocess

from doc_examples import module_sources, package_roots

ROOT = Path(__file__).resolve().parents[1]


def assemble(image, out, library=None):
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run([image / "bin/prism", "build", "src/Browser.pr", "--backend", "wasm",
                    "-o", out / "browser.wasm"], cwd=ROOT, check=True)
    support(image, out, library)


def support(image, out, library=None):
    for script in ("runner.mjs", "worker.mjs", "engine.mjs"):
        shutil.copyfile(ROOT / "browser" / script, out / script)
    (out / "runner.js").write_text('export {createSnippetRunner} from "./runner.mjs";\n')
    shutil.copyfile(ROOT / "src/Runtime/wasm/host.mjs", out / "host.mjs")
    shutil.copyfile(image / "runtime/prism_runtime.wasm", out / "prism_runtime.wasm")
    library = library or image / "lib"
    files = []
    for path in sorted((library / "std").rglob("*.pr")):
        files.extend(["lib/" + path.relative_to(library).as_posix(), path.read_text()])
    payload = dict(prelude=(library / "prelude.pr").read_text(), files=files)
    (out / "library.json").write_text(json.dumps(payload, ensure_ascii=False))
    for name in ("browser.wasm", "prism_runtime.wasm", "library.json"):
        data = (out / name).read_bytes()
        print(f"{name}: {len(data)} bytes ({len(gzip.compress(data))} gzip)")


def package_assets(packages, site):
    """Keep package sources out of editor URLs and the initial worker download."""
    dest = site / "pkg/modules"
    dest.mkdir(parents=True, exist_ok=True)
    for folder in sorted(packages.glob("*/src")):
        if (site / "packages" / folder.parent.name).is_dir():
            payload = module_sources(package_roots(folder.parent))
            (dest / (folder.parent.name + ".json")).write_text(json.dumps(payload, ensure_ascii=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lib", type=Path, help="Library sources used for book examples")
    parser.add_argument("--packages", type=Path, help="Source packages for rendered reference pages")
    args = parser.parse_args()
    site = args.out.resolve()
    assemble(args.image.resolve(), site / "pkg", args.lib)
    if args.packages:
        package_assets(args.packages, site)
    (site / "play").mkdir(exist_ok=True)
    shutil.copyfile(ROOT / "browser/index.html", site / "play/index.html")
