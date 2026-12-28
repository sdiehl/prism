"""Exercise compiled placement across two processes on a trusted loopback socket."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import select
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory

from backends import BUILD_SECONDS, HOST, ROOT, ROUTES

FIXTURE = ROOT.parent / "prism/examples/fixtures/net/teleport_tcp.pr"
COMPOUND = ROOT / "tests/machine/cases/CompoundTeleport.pr"
TIMEOUT = 15
ENV = dict(os.environ, PRISM_CHECK_LEAKS="1")
CLEAN = b"prism: 0 cells leaked\n"
STEPS = [f"step {i}\n".encode() for i in range(1, 11)]
PREFIX, SUFFIX = b"".join(STEPS[:5]), b"".join(STEPS[5:])


def build(host, source, flags, binary):
    subprocess.run([host, "build", *flags, source, "-o", binary],
                   check=True, cwd=binary.parent, timeout=BUILD_SECONDS)
    return binary


def run(program, *args):
    result = subprocess.run([program, *args], cwd=program.parent, env=ENV,
                            capture_output=True, timeout=TIMEOUT, check=True)
    assert result.stderr.endswith(CLEAN), result.stderr
    return result.stdout, result.stderr.removesuffix(CLEAN)


@contextmanager
def receiver(program, flags=()):
    with subprocess.Popen([program, "receive", *flags], cwd=program.parent, env=ENV,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            if not select.select([child.stderr], [], [], TIMEOUT)[0]:
                raise TimeoutError("no listener")
            line = child.stderr.readline()
            assert line.startswith(b"address 127.0.0.1:"), line
            yield child, line.split()[1].decode()
        finally:
            if child.poll() is None:
                child.kill()


def finish(child, wanted):
    out, err = child.communicate(timeout=TIMEOUT)
    assert (child.returncode, out, err) == (0, *wanted), (child.returncode, out, err)
    return out


def exchange(binary, sender, flags=(), foreign=False):
    with receiver(binary, flags) as (child, address):
        sent, report = run(sender, "send", address, *flags)
        assert (sent, report) == (PREFIX, b"place Ok(())\n"), (sent, report)
        if foreign:
            finish(child, (b"", b"land Teleport.Foreign\n" + CLEAN))
        else:
            landed = finish(child, (SUFFIX, b"land ok\n" + CLEAN))
            whole = run(binary, "whole")
            assert (sent + landed, b"") == whole, whole


def refuse(binary, frame, expected):
    with receiver(binary) as (child, address):
        with socket.create_connection(("127.0.0.1", int(address.split(":")[1])), TIMEOUT) as s:
            if frame:
                s.sendall(frame)
        finish(child, (b"", expected + b"\n" + CLEAN))


def capture(binary):
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(TIMEOUT)
        addr = f"127.0.0.1:{listener.getsockname()[1]}"
        sent = run(binary, "send", addr)
        assert sent == (PREFIX, b"place Ok(())\n"), sent
        with listener.accept()[0] as peer:
            peer.settimeout(TIMEOUT)
            with peer.makefile("rb") as stream:
                frame = stream.read()
    assert len(frame) - 4 == int.from_bytes(frame[:4], "big")
    sent, report = run(binary, "send", addr)
    assert sent == PREFIX and b"Teleport.Undelivered" in report, report
    return frame[4:]


def framed(data):
    return len(data).to_bytes(4, "big") + data


def compound_fixture(original):
    """Use the same socket transport with the compound capture from the local test."""
    local = COMPOUND.read_text()
    types = local[local.index("type Priority"):local.index("fn resume_job")]
    start = original.index("-- The author certifies")
    end = original.index("-- The cut.", start)
    rest = "fn rest(from : Job) : Unit ! {IO} = tick(step(from), last_step)\n\n"
    tail = original[end:].replace("from : StepId", "from : Job")
    return original[:start] + types + rest + tail.replace("cut(StepId(", "cut(job(")


def word(n):
    return n.to_bytes(8, sys.byteorder)


def refusals(binary, digest):
    for frame, failure in [
        (b"", b"receive Net.Closed"),
        (b"\0\0\0\x40short", b"receive Net.Closed"),
        (b"\0\x10\0\1", b"receive Net.Limit"),
        (bytes(4), b"receive Net.Invalid"),
        (framed(b"garbage!"), b"land Teleport.Malformed"),
    ]:
        refuse(binary, frame, failure)
    envelope = capture(binary)
    # Restarting the sender must not repeat a delivery identity.
    other = capture(binary)
    start = len(b"PRMOVE\2\0") + 2 + 2 * 64
    assert envelope[:start] == other[:start]
    assert envelope[start + 8:-64] == other[start + 8:-64]
    assert envelope[start:start + 8] != other[start:start + 8]
    refuse(binary, framed(envelope[:-1] + bytes([envelope[-1] ^ 1])), b"land Teleport.Malformed")

    # Recompute the public checksum so tests reach the checks underneath it.
    # The last four words are dispatch tag, capture count, StepId tag
    # and its Int. A big Int has an even header followed by magnitude limbs.
    body = envelope[:-64]
    assert body[:8] == b"PRMOVE\2\0"
    for data, failure in [
        (body[:8] + b"\0" + body[9:], b"Foreign"),
        (body[:9] + b"\0" + body[10:], b"Uncertified"),
        (body[:-32] + word(0) + body[-24:], b"Uncertified"),
        (body[:-24] + word(2) + body[-16:], b"Uncertified"),
        (body[:-16] + word(1) + body[-8:], b"Malformed"),
        (body[:-8] + word(4) + word(1), b"Malformed"),
        (body[:-8] + word(6) + word(1 << 62), b"Malformed"),
        (body[:-8] + word(8) + word(1) + word(0), b"Malformed"),
        (body[:-8] + word((1 << 64) - 2), b"Malformed"),
        (body[:-8] + bytes(8), b"Malformed"),
        (body[:-1], b"Malformed"),
        (body + b"x", b"Malformed"),
    ]:
        (binary.parent / "payload").write_bytes(data)
        checksum, err = run(digest)
        assert not err and len(checksum) == 64
        refuse(binary, framed(data + checksum), b"land Teleport." + failure)


def main():
    if not __debug__:
        raise SystemExit("This test requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path, nargs="?", default=HOST)
    parser.add_argument("flags", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    host = args.host.resolve()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "Input.pr"
        original = FIXTURE.read_text()
        changed = original.replace("let last_step : Int = 10", "let last_step : Int = 11")
        assert changed != original
        helper = root / "Digest.pr"
        helper.write_text('fn main() = print(buf_hash(read_file_bytes("payload")))\n')
        digest = build(host, helper, [], root / "digest")
        for name, flags in ROUTES.items():
            source.write_text(original)
            binary = build(host, source, flags + args.flags, root / name)
            exchange(binary, binary)
            exchange(binary, binary, ["slow"])
            refusals(binary, digest)
            source.write_text(changed)
            other = build(host, source, flags + args.flags, root / f"{name}-foreign")
            exchange(binary, other, foreign=True)
            source.write_text(compound_fixture(original))
            compound = build(host, source, flags + args.flags, root / f"{name}-compound")
            exchange(compound, compound)
            exchange(compound, compound, ["slow"])
            print(f"{name} passed TCP placement, compound captures and refusals", flush=True)


if __name__ == "__main__":
    main()
