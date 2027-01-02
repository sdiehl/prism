"""Exercise installed binaries, including the absence of replayed writes."""
from itertools import product
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory


PROGRAM = """fn main() =
  println(arg(0))
  println(args_count())
  println(getenv("COLOR"))
  println(file_exists("input"))
  println(read_file("input"))
  let data = read_file_bytes("raw")
  prim_write_bytes("saved", data)
  println(read_line())
  println(read_int())
  println(read_line())
  eprintln("stderr")
  println(0.125)
  append_file("sentinel", "!")
  remove_file("input")
  exit(7)
"""
EXPECTED = (7, "arg\n1\nsecret_fixture_value\ntrue\nλ\nline\n9223372036854775807\n\n0.125\n".encode(), b"stderr\n")
ARM = platform.machine().lower() in ("arm64", "aarch64")


def exercise(prism, root):
    source = root / "Main.pr"
    source.write_text(PROGRAM)
    trace = root / "session"
    sentinel = root / "sentinel"

    def run(*args, stdin=b"", token="offline"):
        p = subprocess.run([prism, *args], cwd=root, input=stdin, capture_output=True,
                           env=dict(os.environ, HOME=str(root), COLOR=token), timeout=120)
        return p.returncode, p.stdout, p.stderr

    # An oversized index must trap before low-word truncation. A guest
    # trap closes the trace just like an explicit nonzero exit.
    trap = root / "Trap.pr"
    trap.write_text("fn main() = println(array_get(array_new(1, 42), 18446744073709551616))\n")
    fault = run("run", trap, "--record", "trap.trace")
    assert fault == (1, b"", b"fatal: array index out of bounds\n"), fault
    for backend in (["llvm", "native"] if ARM else ["llvm"]):
        assert run("run", trap, "--backend", backend) == fault, backend
        assert run("exec", "replay", trap, "trap.trace", "--backend", backend) == fault, backend

    def reject(*args):
        code, out, err = run(*args)
        assert code and not out and b"E7501" in err and b"secret_fixture_value" not in err, (code, out, err)

    source.write_text('''fn main() =
  println(arg(0))
  println(getenv("COLOR"))
  println(read_file("project-input"))
  println(0.125)
  append_file("effects", "!")
''')
    (root / "project-input").write_text("data")
    assert run("run", source, "--lineage", "run.prl")[0]
    assert run("run", source, "--record", "test", "--durable", "log")[0]
    expected = (0, b"arg\nprivate\ndata\n0.125\n", b"")
    recorded = run("run", source, "--record", "run.trace", "--lineage", "run.prl", "--", "arg", token="private")
    assert recorded == expected, recorded
    sidecar = (root / "run.prl").read_text()
    graph = json.loads(sidecar)
    assert graph["variant"] == "run" and "private" not in sidecar
    assert {"request", "compiler-identity", "source-root", "stdlib-root", "trace", "argv",
            "stdout", "env-read", "input-file", "file-write"} <= {n["kind"] for n in graph["nodes"]}
    checked = run("lineage", "verify", "run.prl")
    assert checked[0] == 0, checked
    assert run("exec", "replay", source, "run.trace") == expected
    (root / "project-input").write_text("changed")
    replay = run("lineage", "verify", "--replay", "run.prl", "--certify", "proof")
    assert replay[0] == 0, replay
    assert run("lineage", "check-cert", "proof", "run.prl")[0] == 0
    assert (root / "effects").read_text() == "!"
    (root / "project-input").write_text("data")
    (root / "run.trace").write_bytes(b"changed")
    assert run("lineage", "verify", "--replay", "run.prl", "--certify", "bad")[0]
    assert not (root / "bad").exists()
    assert run("lineage", "verify", "run.prl")[0]
    journal = root / "journal"
    durable = ("run", source, "--durable", journal, "--", "arg")
    assert run(*durable, token="private") == expected
    content = journal.read_bytes()
    assert journal.stat().st_mode & 0o077 == 0
    magic = b"prism.durable/1\n"
    for cut in (1, len(magic), len(magic) + 1, len(magic) + 63):
        journal.write_bytes(content[:cut])
        assert run(*durable, token="private") == expected
        assert journal.read_bytes() == content
    for damaged in (b"!", magic + b"!"):
        journal.write_bytes(damaged)
        reject(*durable)
        assert journal.read_bytes() == damaged
    (root / "project-input").unlink()
    # A committed prefix through the file read must use the original file,
    # emit only the remaining output and perform the final append once.
    offset = len(b"prism.durable/1\n") + 64
    while content[offset + 16] != 5:
        offset += 80 + int.from_bytes(content[offset:offset + 8], "little")
    offset += 80 + int.from_bytes(content[offset:offset + 8], "little")
    journal.write_bytes(content[:offset])
    (root / "effects").write_text("!")
    assert run(*durable) == (0, b"data\n0.125\n", b"")
    assert journal.read_bytes() == content
    journal.write_bytes(content[:-5])  # incomplete final RETURN
    assert run(*durable) == (0, b"", b"")
    assert journal.read_bytes() == content
    assert (root / "effects").read_text() == "!!"
    journal.write_bytes(content[:-1] + bytes([content[-1] ^ 1]))
    reject(*durable)
    assert (root / "effects").read_text() == "!!"
    source.write_text(PROGRAM)

    for options in ([], ["--record", trace]):
        (root / "input").write_text("λ")
        (root / "raw").write_bytes(b"\x00\xff")
        sentinel.write_text("")
        result = run("run", *options, source, "--", "arg", token="secret_fixture_value",
                     stdin=b"line\n9223372036854775807\n")
        assert result == EXPECTED, result
        assert sentinel.read_text() == "!" and not (root / "input").exists()
        assert (root / "saved").read_bytes() == b"\x00\xff"
    assert not trace.stat().st_mode & 0o077
    (root / "raw").unlink()
    (root / "saved").unlink()
    code, listing, errors = run("exec", "timeline", source, trace)
    assert (code, errors) == (0, b""), (code, errors)
    *rows, costs = listing.splitlines()
    assert len(rows) == 32 and b"32 events" in costs, listing
    assert all(b"Main.pr:" in row and b"in main step " in row for row in rows), listing
    assert b"exit at " in rows[-1] and b"Main.pr:16:" in rows[-1], rows[-1]
    assert b"secret_fixture_value" not in listing
    replay = ("exec", "replay", source, trace)
    for backend in (["llvm", "native"] if ARM else ["llvm"]):
        for opt, flags in product(("-O0", "-O1", "-O2"), ([], ["--general"])):
            result = run(*replay, "--backend", backend, opt, *flags)
            assert result == EXPECTED, (backend, opt, result)
            assert sentinel.read_text() == "!" and not (root / "saved").exists()
    original = trace.read_bytes()
    reject("run", "--record", trace, source)
    assert trace.read_bytes() == original
    for bad in (original[:-1], original + b"x", original.replace(b"secret_fixture_value", b"replaced_placeholder")):
        trace.write_bytes(bad)
        reject(*replay)
    trace.write_bytes(original)
    source.write_text(PROGRAM.replace("COLOR", "OTHER"))
    reject(*replay)
    # Recompute the public checksum with the installed runtime. A fresh
    # checksum must not turn a divergent request into a valid observation.
    helper = root / "Digest.pr"
    helper.write_text('fn main() = println(buf_hash(read_file_bytes("body")))\n')
    assert run("build", helper, "-o", root / "digest")[0] == 0

    def reseal(body):
        (root / "body").write_bytes(body)
        digest = subprocess.check_output([root / "digest"], cwd=root).strip()
        assert len(digest) == 64
        trace.write_bytes(body + digest)

    source.write_text(PROGRAM)
    trace.chmod(0o644)
    reject(*replay)
    trace.chmod(0o600)
    body = original[:-64]
    assert b"COLOR" in body
    reseal(body.replace(b"COLOR", b"OTHER"))
    code, out, err = run(*replay)
    assert code and b"argument mismatch" in err and b"secret_fixture_value" not in out + err, (code, out, err)
    # A wrong opcode with a valid checksum must identify its position.
    start = len(b"prism.native.trace/1\n") + 64
    reseal(body[:start] + b"\x01" + body[start + 1:])
    code, out, err = run(*replay)
    assert code and not out and b"event 1" in err and b"observed arg" in err, err
    reseal(body + b"x")
    code, _, err = run(*replay)
    assert code and b"unused observations" in err, err
    assert sentinel.read_text() == "!"

    # Unavailable calls fail to link even if the program would write first.
    source.write_text('fn main() =\n  append_file("sentinel", "wrong")\n  system("true")\n')
    reject("run", "--record", "unsupported", source)
    assert sentinel.read_text() == "!" and not (root / "unsupported").exists()

    for i, program in enumerate(('println(read_file("absent"))', 'println(read_int())',
                                 'println(write_file("missing/out", "value"))')):
        source.write_text(f"fn main() = {program}\n")
        name = f"error{i}"
        expected = run("run", source)
        assert expected[0] == (1 if i < 2 else 0), expected
        assert run("run", "--record", name, source) == expected
        (root / "absent").write_text("live")
        (root / "missing").mkdir(exist_ok=True)
        actual = run("exec", "replay", source, name, stdin=b"24\n")
        assert actual == expected, (actual, expected)
        assert not (root / "missing/out").exists()
        (root / "missing").rmdir()

    source.write_text("fn main() =\n  println(prim_wall_now())\n  println(prim_mono_now())\n  println(entropy())\n  println(rand())\n")
    result = run("run", "--record", "clock", source, "--backend", "native" if ARM else "llvm")
    assert result[0] == 0 and len(result[1].splitlines()) == 4, result
    assert run("exec", "replay", source, "clock") == result

    fixture = Path(__file__).parent / "differential/traces/ResumeOrder.pr"
    source.write_bytes(fixture.read_bytes())
    first = run("run", "--record", "multi", source)
    assert first == (0, b"3\n", b""), first
    events = root / "events"
    assert events.read_text().endswith("cleanup\n")
    events.write_bytes(b"untouched")
    assert run("exec", "replay", source, "multi", "--general", "-O2") == first
    assert events.read_bytes() == b"untouched"
    print("native input, output, status, route parity and trace refusals passed")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
