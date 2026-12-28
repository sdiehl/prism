"""Compare the generated playground catalog in Chrome against the original Wasm interpreter."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

from wasm_stack import in_browser


def compare(book, web, browser, selected):
    generated = (web / "src/examples.ts").read_text()
    sources, _ = json.JSONDecoder().raw_decode(generated.split("export const examples: Record<string, string> = ")[1])
    if selected:
        sources = {name: sources[name] for name in selected}
    with tempfile.TemporaryDirectory() as tmp:
        site = Path(tmp)
        shutil.copytree(book / "pkg", site / "pkg")
        shutil.copytree(web / "pkg", site / "legacy")
        (site / "examples.json").write_text(json.dumps(sources))
        shutil.copy(Path(__file__).parent / "wasm/catalog.html", site / "stack.html")
        passed = set()
        for row in in_browser(site, browser):
            print(json.dumps(row), flush=True)
            if row["ok"]:
                passed.add(row["name"])
        failed = sources.keys() - passed
        print(f"{len(passed)}/{len(sources)} matched. Failures: {', '.join(sorted(failed))}", file=sys.stderr)
        return bool(failed)


if __name__ == "__main__":
    sys.exit(compare(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], sys.argv[4:]))
