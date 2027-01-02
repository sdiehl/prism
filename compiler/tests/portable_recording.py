"""Run on every relocation host. The frozen recording must never need a rebuild."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


GOLDEN = Path(__file__).resolve().parent / "fixtures/v0.45.0.prt"
MAGIC = b"prism.recording/1\n"
TRACE = b"prism.native.trace/1\n"


def exercise(prism, root):
    def run(*args, data=b"", reject=False, **env):
        proc = subprocess.run([prism, *args], cwd=root, input=data, capture_output=True,
                              env=dict(os.environ, HOME=str(root), **env), timeout=120)
        if reject:
            if proc.returncode <= 0 or proc.stdout:
                raise AssertionError((args, proc))
        elif proc.returncode:
            raise AssertionError((args, proc.stderr))
        return proc.stdout

    source = root / "Main.pr"
    source.write_text("fn main() = println(read_line())\n")
    run("run", source, "--record", "yes", data=b"yes\n")
    run("run", source, "--record", "masked", "--private-inputs", data=b"stdin-credential\n")
    assert b"stdin-credential" not in (root / "masked").read_bytes()
    assert b"cannot replay" in run("exec", "review", "masked")
    inventory = run("exec", "review", "yes")
    assert b"read_line" in inventory and b"yes" not in inventory
    run("exec", "branch", source, "yes", "--at", "1", "--reply", '"timeout"', "-o", "child")
    run("exec", "export", source, "yes", "-o", "run.prt")
    run("exec", "export", source, "child", "-o", "timeout.prt", "--parent", "run.prt")
    run("exec", "export", source, "yes", "-o", "run.prt", reject=True)
    run("exec", "export", source, "yes", "-o", "same", "--parent", "run.prt", reject=True)
    run("exec", "export", source, "yes", "--redact", "1", "-o", "private")
    assert b"yes" not in (root / "private").read_bytes()
    assert b"cannot replay" in run("exec", "open", "private")
    assert b"yes" not in run("exec", "open", "private", "--source")
    run("exec", "export", source, "yes", "--redact", "5", "-o", "bad", reject=True)
    source.write_text('fn main() = println(getenv("Test_tOkEn"))\n')
    run("exec", "export", source, "yes", "-o", "wrong", reject=True)
    secret = "unique-fixture-credential"
    assert secret.encode() in run("run", source, "--record", "hidden", Test_tOkEn=secret)
    run("exec", "export", source, "hidden", "-o", "hidden.prt")
    for name in ("hidden", "hidden.prt"):
        assert secret.encode() not in (root / name).read_bytes()
    assert b"redacted" in run("exec", "open", "hidden.prt")
    run("run", source, "--durable", "log", Test_tOkEn=secret, reject=True)
    assert secret.encode() not in (root / "log").read_bytes()
    source.write_text('fn main() =\n  append_file("out", "!")\n  println(read_line())\n')
    run("run", source, "--record", "writes", data=b"\x1b[31mred\n")
    run("exec", "export", source, "writes", "-o", "writes.prt")
    (root / "writes").unlink()
    (root / "out").unlink()
    source.unlink()
    replay = run("exec", "open", "writes.prt")
    assert b"append_file" in replay and b"red" in replay and b"\x1b" not in replay
    assert not (root / "out").exists()
    for name in ("yes", "child", "hidden"):
        (root / name).unlink()
    offline = dict(PRISM_CC="/does/not/exist")
    assert b'"yes" -> "timeout"' in run("exec", "open", "timeout.prt", "--parent", "run.prt", **offline)
    run("exec", "open", "timeout.prt", "--parent", "private", reject=True)
    (root / "run.prt").unlink()
    assert b'print "timeout"' in run("exec", "open", "timeout.prt", **offline)
    assert b"loaded 4 observations" in run("exec", "open", "timeout.prt", "--debug", data=b"n\nb\nq\n")
    assert b"println(read_line())" in run("exec", "open", GOLDEN, "--source", **offline)
    saved = GOLDEN.with_name("v0.45.0-timeout.prt")
    assert b'print "timeout"' in run("exec", "open", saved, **offline)
    assert b'"yes" -> "timeout"' in run("exec", "open", saved, "--parent", GOLDEN, **offline)
    malformed(run, root)


def malformed(run, root):
    helper = root / "Hash.pr"
    helper.write_text('fn main() = println(buf_hash(read_file_bytes("body")))\n')
    run("build", helper, "-o", "digest")

    def seal(body):
        (root / "body").write_bytes(body)
        return body + subprocess.check_output([root / "digest"], cwd=root).strip()

    def reject(data):
        (root / "invalid").write_bytes(data)
        run("exec", "open", "invalid", "--source", reject=True)

    valid = GOLDEN.read_bytes()
    for invalid in (valid[:-1], valid + b"x", valid.replace(b"yes", b"XXX"), bytes(524289)):
        reject(invalid)
    body = valid[:-64]
    offset = len(MAGIC)
    reject(seal(body.replace(MAGIC, b"prism.recording/2\n")))
    reject(seal(body[:offset] + b"0" * 64 + body[offset + 64:]))
    pos = offset + 64
    reject(seal(body[:pos] + b"\xff" * 8 + body[pos + 8:]))
    # Independently reseal both layers. The decoder still has to check
    # framing, wire types, the terminal event and the observation budget.
    start = body.index(TRACE)
    header = body[start:start + len(TRACE) + 64]
    empty = bytes(25)
    finish = bytes([18]) + empty
    for frames in (b"", finish * 2, b"\xff" + empty + finish,
                   bytes([12]) + empty + finish, (bytes([15]) + empty) * 4096 + finish):
        trace = seal(header + frames)
        reject(seal(body[:start - 8] + len(trace).to_bytes(8, "little") + trace))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(directory))
    print("portable recordings, redaction, detached branches and refusal controls passed")
