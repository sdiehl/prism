"""Record a bounded allocation query, then replay with only the trace available."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from why_alloc import HERE, build_tool, run, stage

PACKAGE = HERE.parents[1] / "packages/compiler-profile"


def graph(driver, generation, name, subject, scheme, proofs):
    def read(digest):
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise ValueError("invalid object address")
        return (generation / "objects" / digest[:2] / digest[2:]).read_bytes().decode()

    shown = json.loads(run(driver, "store", "show", generation, name, "--json"))
    root = (generation / "index/names").read_text()
    files = (generation / "index/deps").read_text()
    index = read(root.splitlines()[1].split("\t")[2])
    objects = {}
    for line in files.splitlines():
        if line.startswith("file\t"):
            key = line.split("\t")[-1]
            objects[key] = read(key)
            for part in objects[key].splitlines():
                stamp = part.split("\t")[-1]
                if stamp not in objects:
                    objects[stamp] = read(stamp)
    return shown["address"], [root, files, index, shown["object"], objects, subject, scheme, proofs]


def snapshot(driver, source, work):
    frontend = driver.with_name("frontend")
    library = driver.parents[1] / "lib"
    store = work / "store"
    snapshot = run(driver, "store", "snapshot", store, source).decode()
    info = dict(line.split("\t") for line in snapshot.splitlines())
    pin = info["root"], info["projection"]
    generation = Path(info["generation"])
    # Collect every tool output from a fresh checkout of this generation.
    tree = work / "checkout"
    run(driver, "store", "checkout", generation, tree)
    projection = (generation / "index/deps").read_text().splitlines()
    entry_name, = [parts[1] for line in projection if (parts := line.split("\t"))[0] == "file"
                   and parts[2] == ""]
    entry = tree / entry_name
    schemes = run(frontend, "schemes", "--lib", library, entry).decode()
    proofs = json.loads(run(frontend, "obligations", "--lib", library, entry))

    def lookup(name):
        subject = name if "." in name else f"{entry.stem}.{name}"
        scheme, = [json.loads(row.split("\t")[1]) for row in schemes.splitlines()
                   if row.startswith(subject + "\t")]
        return graph(driver, generation, name, subject, scheme, proofs)

    return pin, generation, entry, lookup


def refused(reason, *command):
    result = subprocess.run(command, capture_output=True, timeout=60)
    assert result.returncode == 1 and not result.stdout and reason.encode() in result.stderr, result


def controls(driver, client, work):
    source = work / "Contracts.pr"
    shutil.copyfile(PACKAGE / "examples/Contracts.pr", source)
    pin, generation, _, lookup = snapshot(driver, source, work)
    path = work / "input"

    def query(name):
        address, packet = lookup(name)
        path.write_text(json.dumps(packet))
        cmd = [client, "query", *pin, name, "main", path]
        answer = json.loads(run(*cmd))
        assert answer["address"] == address and answer["core"] == packet[3]
        assert answer["module_file"] == source.name and name in answer["declaration"]
        return answer

    assert query("same")["dictionaries"][0]["Con"][0] == "Eq"
    assert query("main")["effects"] == [["IO", []]]
    assert query("probe_even")["group"] == ["def probe_even", "def probe_odd"]
    inc = query("inc")
    assert inc["obligations"][0][0] == "Contracts.inc ensures 1"
    assert inc["callers"] == ["def main"]
    cmd = [client, "query", *pin, "inc", "main", path]
    refused("no dependency path", client, "query", *pin, "inc", "probe_odd", path)
    _, stale = lookup("inc")
    objects = stale[4]
    objects[next(iter(objects))] += "!"
    path.write_text(json.dumps(stale))
    refused("stale source object", *cmd)
    for slot, message in [(0, "different project"), (1, "different project"),
                          (2, "different Core index"), (3, "stale Core"), (5, "scheme subject")]:
        _, packet = lookup("inc")
        packet[slot] += "!"
        path.write_text(json.dumps(packet))
        refused(message, *cmd)

    # Check the claimed dependency path against actual linked-address changes.
    source.write_text(source.read_text().replace("x + 1", "x + 2"))
    edit = run(driver, "store", "snapshot", work / "store", source).decode()
    new = dict(line.split("\t") for line in edit.splitlines())["generation"]
    changes = json.loads(run(driver, "diff", generation, new, "--json"))
    assert {r["id"]: r["status"] for r in changes["entries"]} == {"inc": "changed", "main": "cone"}
    assert inc["impact"] == ["def main", "def inc"]


def capture(driver, client, tool, source, name, work, *, lowered=None):
    pin, _, entry, lookup = snapshot(driver, source, work)
    address, packet = lookup(name)
    body, profile = work / "body", work / "profile"
    run(sys.executable, HERE / "why_alloc.py", name, entry.name, "--backend", "prism",
        "--tool", tool, "--installed", driver, "--ownership", body, "--runs", "1", "-o", profile,
        *(["--lowered", lowered] if lowered else []), cwd=entry.parent)
    report = run(driver, "why", "alloc", name, entry.name, "-O0", "--profile", profile, "--json", cwd=entry.parent)
    events = [["definition", name, packet], ["why-alloc", address, report.decode()],
              ["ownership", address, body.read_text()], ["profile", address, profile.read_text()]]
    path = work / "events"
    path.write_text(json.dumps(events))
    cmd = [client, "record", *pin, name, "main", path]
    digest, trace = run(*cmd).removesuffix(b"\n").split(b"\n", 1)
    if name == "emit":
        for invalid in [events[:-1], events + [events[0]], list(reversed(events)),
                        [*events[:3], ["read_file", address, "/dev/null"]]]:
            path.write_text(json.dumps(invalid))
            refused("request", *cmd)
        stale = json.loads(profile.read_text())
        stale["build"]["compiler"] = "other"
        path.write_text(json.dumps([*events[:3], ["profile", address, json.dumps(stale)]]))
        refused("different compiler", *cmd)
    return pin, digest.decode(), trace


def branches(driver, client, tool, work):
    # Only the outer adapter can read files. On macOS also confine the
    # process to its executable, runtime libraries and supplied recordings.
    prefix = []
    if sys.platform == "darwin":
        prefix = ["/usr/bin/sandbox-exec", "-D", f"CLIENT={client}", "-D", f"DIR={work}", "-p",
                  '(version 1)(deny default)(import "system.sb")(allow process-exec (literal (param "CLIENT")))'
                  '(allow file-read* (literal (param "CLIENT")) (subpath (param "DIR"))'
                  ' (subpath "/usr/lib") (subpath "/System") (literal "/dev/null"))'
                  '(allow sysctl-read)(allow file-write-data (literal "/dev/stdout"))']
    recordings = {}
    for label, expr in [("base", "x + 1"), ("same", "1 + x"), ("different", "x + 2")]:
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            (folder / "Leaf.pr").write_text(f"pub fn adjust(x : Int) = {expr}\n")
            source = folder / "Main.pr"
            source.write_text("import Leaf (adjust)\n\ntype Output = Wrapped(Int)\n"
                              "fn wrap(n : Int) = Wrapped(adjust(n))\nfn main() = println(wrap(2))\n")
            pin, digest, raw = capture(driver, client, tool, source, "wrap", folder)
        path = work / label
        path.write_bytes(raw)
        recordings[label] = (*pin, digest, path)
        exact = run(*prefix, client, "replay", *recordings[label], cwd=work, env={})
        assert json.loads(exact) == json.loads(raw)[-1]

    base = recordings["base"]
    refused("expected one changed body", client, "branch", *base, *base)
    # Re-record a valid request under another workload. The pin is valid,
    # but attributing the difference solely to this edit would be unsound.
    root, layout, _, path = recordings["same"]
    events = json.loads(path.read_bytes())[5]
    profile = json.loads(events[3][2])
    profile["workload"] = "0" * 64
    events[3][2] = json.dumps(profile)
    other = work / "other"
    other.write_text(json.dumps(events))
    stamp, raw = run(client, "record", root, layout, "wrap", "main", other).rstrip(b"\n").split(b"\n", 1)
    other.write_bytes(raw)
    refused("different toolchain or workload", client, "branch", *base, root, layout, stamp.decode(), other)
    for label in ("same", "different"):
        report = json.loads(run(*prefix, client, "branch", *base, *recordings[label], cwd=work, env={}))
        assert report["first_request"] == ["definition", "wrap"]
        assert report["dependency"] == "def Leaf.adjust" and report["owner"] == "Leaf.pr"
        assert report["before"] != report["after"]
        assert report["invalidated"] == ["def wrap", "def main"]
        assert report["same_output"] == (label == "same")
        print("branch", label, report)


def exercise(driver, work, tool, witness):
    if tool:
        stage(work / "src")
    else:
        tool = build_tool(work, driver)
    client = work / "decision"
    run(driver, "build", PACKAGE / "src/Decision.pr", "--backend-opt", "0", "-o", client)
    with TemporaryDirectory() as tmp:
        controls(driver, client, Path(tmp).resolve())
    with TemporaryDirectory() as tmp:
        branches(driver, client, tool, Path(tmp).resolve())
    source = work / "src/EmitterProbe.pr"
    shutil.copyfile(HERE / source.name, source)
    sample = work / "Emitter.pr"
    shutil.copyfile(PACKAGE / "examples/Emitter.pr", sample)
    for entry, name in [(sample, "emit"), (source, "Backend.Emit.string_data")]:
        with TemporaryDirectory() as temp:
            pin, digest, trace = capture(driver, client, tool, entry, name, Path(temp).resolve())
        path = work / "trace"
        path.write_bytes(trace)
        raw = run(client, "replay", *pin, digest, path, cwd=work, env={"PATH": ""})
        refused("digest differs", client, "replay", *pin, "wrong", path)
        refused("wrong recording", client, "replay", pin[0], "wrong", digest, path)
        result = json.loads(raw)
        assert result["impact"][0] == "def main" and result["impact"][-1] == "def " + name
        rows = result["decision"]["sites"]
        assert sum(r["fresh_bytes"] or 0 for r in rows) > 0
        if name == "emit":
            assert [r["classification"] for r in rows] == [
                "static_refusal", "runtime_uniqueness_miss", "static_refusal", "reuse_hit"]
            assert rows[2]["parent"]["live_after"]
            if witness:
                assert all(str(p).encode() not in trace for p in (Path.home(), work, Path(temp), HERE))
                witness.mkdir(mode=0o700)
                (witness / "trace.json").write_bytes(trace)
                (witness / "pins").write_text(" ".join((*pin, digest)) + "\n")
        else:
            assert result["impact"] == ["def main", "def Backend.Emit.emit_module",
                                        "def Backend.Emit.generate", "def Backend.Emit.string_data"]
        located = next(r for r in rows if r["origin_id"] and r["fresh_bytes"])
        print(name, len(rows), "sites,", sum(r["fresh_bytes"] for r in rows), "bytes,", located)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--tool", type=Path)
    parser.add_argument("--witness", type=Path, help="export only the synthetic recording")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        exercise(args.driver.absolute(), Path(folder).resolve(), args.tool and args.tool.absolute(), args.witness)
