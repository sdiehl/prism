"""Validate both rendered views of a self-hosted standard library check."""

import json
from pathlib import Path
import re
import sys


def verify(pages, file):
    index = json.loads(file.read_text())
    header = index["envelope"]
    assert header["format"] == "prism-index-v1"
    assert header["scheme"] == "prism-source-v1"
    contents = (pages / "index.md").read_text()
    assert header["contract"] in contents
    links = dict(re.findall(r"^- \[([^\]]+)\]\(\./([\w.-]+\.md)\)", contents, re.M))
    sources, documents = {}, {}
    for module in index["modules"]:
        name = module["dotted"]
        sources[name] = module["source"].encode()
        title = "Base" if module["prelude"] else name
        documents[name] = (pages / links.pop(title)).read_text()
    assert not links, links
    ids = {d["id"] for d in index["defs"]}
    assert len(ids) == len(index["defs"])
    for d in index["defs"]:
        key = d["id"]
        span = d["span"]
        source = sources[d["module"]][span["start"] : span["end"]]
        assert source.decode() == d["source"], key
        for m in d.get("members", []):
            assert source[m["start"] : m["end"]].decode() == m["name"], key
        for ref in d["refs"]:
            assert source[ref["start"] : ref["end"]].decode(), key
        page = documents[d["module"]]
        assert (f"h-{d['hash']}" in page) == (d["vis"] != "private"), key
        if "ty" in d and d["vis"] != "private":
            assert f"{d['name']} : {d['ty']}" in page, key
    print(f"Checked {len(ids)} declarations across {len(sources)} reference pages")


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
