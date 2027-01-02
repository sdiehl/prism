"""Exercise release compatibility with an installed successor, outside its tree."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def interrupted_publications(image, root, env, run, origin):
    # Interpose only on this test's durable writes. Stop immediately after
    # a successful rename, leaving exactly the bytes a dead writer leaves.
    if not (image / "bin/store-host").is_file():
        # The first commands populated this private cache from the copied
        # executable. Invoke its own store role through the original symlink.
        embedded, = (root / ".cache/prism/embedded").iterdir()
        assert (embedded / "bin/store-host").samefile(image / "bin/prism")
        image = embedded
    home = root / "interrupted"
    tools = home / "bin"
    tools.mkdir(parents=True)
    for part in ("lib", "runtime", "bin/frontend"):
        (home / part).symlink_to(image / part)
    proxy = tools / "store-host"
    proxy.write_text("""#!/bin/sh
set -eu
"$REAL_HOST" "$@"
if [ "$1" = replace ] && [ "$3" = "$STOP" ]; then
    echo stopped > "$MARK"
    exit 99
fi
""")
    proxy.chmod(0o755)
    registry = root / "store/pkg"
    mark = root / "stopped"
    publish = ("pkg", "publish", "Lib.pr", "--origin", origin, "--tag")
    for i, name in enumerate(("next.log", "next.index", "next.sig", "pending",
                              "log", "index.sig", "index")):
        tag = f"fault{i}"
        env.update(PRISM_HOME=str(home), REAL_HOST=str(image / "bin/store-host"),
                   STOP=str(registry / name), MARK=str(mark))
        stopped = run(*publish, tag, fail=True)
        assert mark.is_file(), (name, stopped.stderr)
        mark.unlink()
        for key in ("PRISM_HOME", "REAL_HOST", "STOP", "MARK"):
            del env[key]
        pending = registry / "pending"
        committed = not name.startswith("next.")
        assert pending.exists() == committed
        assert (f"Lib@{tag} ".encode() in run("pkg", "audit").stdout) == committed
        if name == "pending":
            saved = pending.read_bytes()
            pending.write_bytes(saved[:-1])
            run("pkg", "audit", fail=True)
            run(*publish, "bad", fail=True)
            assert pending.read_bytes() == saved[:-1]
            pending.write_bytes(saved)
        run(*publish, f"after{i}")
        assert not pending.exists()
        assert (f"Lib@{tag} ".encode() in run("pkg", "audit").stdout) == committed


# Frame tags from src/Runtime/replay.c.
DEFINITIONS, INTENT = 253, 254


def journal_frames(data):
    """Split a durable journal into observations and its index and intent tags."""
    at = len(b"prism.durable/1\n") + 64
    plain, tags = data[:at], []
    while at < len(data):
        size = int.from_bytes(data[at:at + 8], "little")
        assert int.from_bytes(data[at + 8:at + 16], "little") == size ^ (2**64 - 1), at
        end = at + 16 + size + 64
        assert end <= len(data), at
        if data[at + 16] in (DEFINITIONS, INTENT):
            tags.append(data[at + 16])
        else:
            plain += data[at:end]
        at = end
    return plain, tags


def exercise(image, root):
    driver = image / "bin/prism"
    env = dict(PATH=os.environ["PATH"], HOME=str(root), PRISM_STORE_PATH=str(root / "store"))

    def run(*args, fail=False, stdin=b""):
        p = subprocess.run([driver, *args], cwd=root, env=env, input=stdin,
                           capture_output=True, timeout=90)
        if not (0 < p.returncode < 126 if fail else p.returncode == 0):
            raise AssertionError((args, p.returncode, p.stdout[:240], p.stderr[:540]))
        return p

    source = root / "Main.pr"
    lib = root / "Lib.pr"
    lib.write_text("pub fn incremented(a : Int) = a + 1\n")
    source.write_text("import Lib (incremented)\nfn mid(a : Int) = incremented(a)\nfn main() = println(mid(1))\n")
    index = json.loads(run("index", "Main.pr", "-o", "-").stdout)
    rows = {r["id"]: r for r in index["defs"]}
    assert set(r["dotted"] for r in index["modules"]) == {"Main", "Lib"}
    incremented = rows["Lib.incremented"]
    assert incremented["name"] == "incremented" and incremented["module"] == "Lib"
    span = incremented["span"]
    assert incremented["source"] == lib.read_bytes()[span["start"]:span["end"]].decode()
    impact = json.loads(run("patch", "impact", "Main.pr", "Lib.incremented").stdout)
    assert {i["name"] for i in impact["importers"]} == {"main", "mid"}
    assert impact["target"]["digest"] == incremented["hash"]
    qualified = json.loads(run("index", "Main.pr", "--as-library", "-o", "-").stdout)
    assert {r["dotted"] for r in qualified["modules"]} == {"Main", "Lib"}
    assert any(r["id"] == "Lib.incremented" and r["span"] for r in qualified["defs"])
    hidden = json.loads(run("index", "Main.pr", "--no-source", "-o", "-").stdout)
    assert all(row["source"] is None for row in hidden["defs"] + hidden["modules"])
    other = root / "other"
    other.mkdir()
    (other / "Main.pr").write_text(source.read_text())
    (other / "Lib.pr").write_text(lib.read_text().replace("+ 1", "+ 2"))
    impact = json.loads(run("diff", "Main.pr", "other/Main.pr", "--json").stdout)
    assert {d["id"]: d["status"] for d in impact["entries"]} == {
        "Lib.incremented": "changed", "mid": "cone", "main": "cone"}, impact
    review = run("diff", "Main.pr", "other/Main.pr").stdout
    assert b"1 changed" in review and b"2 affected (main, mid)" in review, review
    assert b"~ Lib.incremented" in review and b"~ main" not in review, review
    assert b"- fn incremented(a : Int) = a + 1" in review and b"+ fn incremented(a : Int) = a + 2" in review, review
    run("diff", "Main.pr", fail=True)
    print("module metadata and source impact passed", flush=True)

    if shutil.which("ssh-keygen"):
        key = root / "signer"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
        allowed = root / "allowed"
        allowed.write_text("dev@example.invalid " + key.with_suffix(".pub").read_text())
        env.update(PRISM_SIGN_KEY=str(key), PRISM_SIGN_ALLOWED_SIGNERS=str(allowed),
                   PRISM_SIGN_IDENTITY="dev@example.invalid")
        origin = "ssh://git@example.invalid/project"
        dep = root / "BaseValue.pr"
        dep.write_text("pub fn delta() = 1\n")
        lib.write_text("import BaseValue (delta)\npub fn incremented(a : Int) = a + delta()\n")
        run("pkg", "publish", "Lib.pr", "--origin", origin, "--tag", "v1")
        interrupted_publications(image, root, env, run, origin)
        lib.unlink()
        dep.unlink()
        manifest = root / "prism.toml"
        manifest.write_text('[package]\nname="sample"\nversion="1.0.0"\nauthors=["Test"]\n'
                            'maintainers=["Test"]\nlicense="MIT"\n[bin]\nentry="Main.pr"\n')
        before = manifest.read_bytes()
        run("pkg", "add", origin + "@bad", fail=True)
        sig = root / "store/pkg/index.sig"
        signature = sig.read_bytes()
        sig.write_bytes(b"invalid")
        run("pkg", "add", origin + "@v1", fail=True)
        assert manifest.read_bytes() == before and not (root / "prism.lock").exists()
        sig.write_bytes(signature)
        run("pkg", "add", origin + "@v1")
        assert "Lib" in manifest.read_text()
        assert len(list((root / "vendor").glob("*.bundle"))) == 1
        shutil.rmtree(root / "store")
        assert run("run", "Main.pr").stdout == b"2\n"
        # Existing Git manifests use the release already pinned by the old CLI.
        lock = root / "prism.lock"
        pin = next((root / "vendor").glob("*.bundle")).stem
        lock.write_text(lock.read_text().replace("hash " + pin, f"git {origin} v1"))
        manifest.write_bytes(before + f'\n[dependencies]\nLib = {{ git = "{origin}", version = "v1" }}\n'.encode())
        run("check", "Main.pr")
        manifest.write_text(manifest.read_text().replace('"v1"', '"v2"'))
        run("check", "Main.pr", fail=True)
        manifest.unlink()
        print("signed add and offline build passed", flush=True)

    source.write_text("fn main() = println(read_line())\n")
    # Generated with the published v0.39.0 Rust driver. Its committed length
    # excludes the deliberately torn UTF-8 append at the end of the file.
    old = root / "old"
    prefix = (
        b'C78:sha256:d8d8d936073bbc53c90704c965204f7c5d40a7335a7115bb6d67b6ceba0faf3e\n'
        b'S3:fooC75:sha256:cc2ff6621519334f01b6d055d96f4d8d4ef04939734d1f8aa28d5675fdf4177c\n'
        b'O0:C75:sha256:26b000804976d24e3e8e798dc9c28010f63ab9e687baa4315bb492b0c861eb44\n'
        b'O0:'
    )
    old.write_bytes(prefix + b"C80:\xc3")
    stamp = root / "old.idx"
    stamp.write_text(f"prism-replay-idx-v1\n{len(prefix)}\n")
    assert run("exec", "replay", "Main.pr", "old").stdout == b"foo\n"
    run("exec", "migrate", "Main.pr", "old", "-o", "new")
    run("exec", "migrate", "Main.pr", "old", "-o", "new", fail=True)
    assert run("run", "Main.pr", "--durable", "new", stdin=b"other\n").stdout == b""
    assert run("run", "Main.pr", "--durable", "fresh", stdin=b"foo\n").stdout == b"foo\n"
    # A new recording also holds a definition index and an intent before each
    # write (the line and its newline). A migrated journal has neither, and its
    # observations must match.
    migrated, tags = journal_frames((root / "new").read_bytes())
    assert tags == [], tags
    recorded, tags = journal_frames((root / "fresh").read_bytes())
    assert tags == [DEFINITIONS, INTENT, INTENT], tags
    assert migrated == recorded
    assert old.read_bytes() == prefix + b"C80:\xc3"
    source.write_text('fn main() = println("changed")\n')
    run("exec", "migrate", "Main.pr", "old", "-o", "bad", fail=True)
    assert not (root / "bad").exists()
    source.write_text("fn main() = println(read_line())\n")
    stamp.write_text("prism-replay-idx-v1\n82\n")
    run("exec", "migrate", "Main.pr", "old", "-o", "partial")
    assert run("run", "Main.pr", "--durable", "partial", stdin=b"other\n").stdout == b"foo\n"
    stamp.write_text("prism-replay-idx-v1\n81\n")
    run("exec", "migrate", "Main.pr", "old", "-o", "bad", fail=True)
    assert not (root / "bad").exists()
    print("legacy migration and interrupted recovery passed", flush=True)

    source.write_text("fn main() = println(arg(0))\n")
    p = run("--opt", "2", "run", "--backend-opt=0", "Main.pr", "--", "--no-inline")
    assert p.stdout == b"--no-inline\n"
    result = run("--time-compile", "dump", "core", "--json", "Main.pr", "--dump-core", "phases",
                 "--passes", "late:Simplify,Inline,Cse", "--no-inline", "--opt-stats", "--verify-opt")
    assert b"verify-opt simplify bounded=" in result.stderr
    assert b"command elapsed" in result.stderr and b"opt simplify" in result.stderr
    assert sorted(x.name for x in (root / "phases").iterdir()) == [
        "0-linked.json", "1-simplify.json", "2-share.json"]
    assert json.loads((root / "phases/2-share.json").read_bytes()) == json.loads(result.stdout)
    run("run", "Main.pr", "--passes", "late:Invented", fail=True)
    run("check", "--query-threads", "0", "Main.pr", fail=True)
    source.write_text("fn helper(x : Int) = x\nfn main() =\n  let helper = 42\n  println(helper)\n")
    run("--deny-warnings", "check", "Main.pr", fail=True)
    run("check", "Main.pr", "--deny-warnings", "--no-warn-shadowing")
    source.write_text("fn alpha(n : Int) = n + 1\nfn beta(n : Int) = n + 1\nfn main() = println(alpha(beta(1)))\n")
    denied = run("check", "Main.pr", "--warn-dupes=strict", fail=True)
    assert b"duplicates" in denied.stderr
    run("check", "Main.pr", "--warn-dupes=off")
    print("inherited flags and checked pass plan passed", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
