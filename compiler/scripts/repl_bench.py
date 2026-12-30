"""Compare interactive REPLs from the current directory via a pseudo-terminal.

python3 scripts/repl_bench.py "$(which prism)" target/single/prism
"""
import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import pty
import select
import signal
import statistics
import tempfile
import termios
import time


# Check changed submissions as well as hits in the compiled Core cache.
CASES = [
    ("first range", "[1..1000]", b"999, 1000]"),
    ("repeat range", "[1..1000]", b"999, 1000]"),
    ("short range", "[1..100]", b"99, 100]"),
    ("repeat short", "[1..100]", b"99, 100]"),
    ("arithmetic", "20 + 22", b"42 : Int"),
    ("changed arithmetic", "20 + 23", b"43 : Int"),
    ("repeat arithmetic", "20 + 23", b"43 : Int"),
    ("println", 'println("foo")', b"() : Unit ! {IO}"),
    ("changed println", 'println("Hello world")', b"() : Unit ! {IO}"),
    ("repeat println", 'println("Hello world")', b"() : Unit ! {IO}"),
]


def sample(binary, env, pause):
    start = time.monotonic()
    pid, fd = pty.fork()
    if not pid:
        termios.tcsetwinsize(0, (35, 110))
        os.execve(binary, [str(binary), "repl"], env)

    buf = b""

    def until(marker):
        nonlocal buf
        deadline = start + 30
        while marker not in buf:
            if not select.select([fd], [], [], max(0, deadline - time.monotonic()))[0]:
                raise TimeoutError((marker, buf[-200:]))
            chunk = os.read(fd, 8192)
            if not chunk:
                raise EOFError(buf[-200:])
            # Respond to the Rust editor's cursor and keyboard queries.
            if b"\x1b[6n" in chunk:
                os.write(fd, b"\x1b[6;8R")
            if b"\x1b[?u" in chunk:
                os.write(fd, b"\x1b[?0u")
            buf += chunk
        buf = buf.split(marker, 1)[1]
        return (time.monotonic() - start) * 1000

    try:
        until(b"prism> ")
        os.write(fd, b"z")
        echo = until(b"z")
        os.write(fd, b"\x7f")
        if pause:
            time.sleep(pause)
        times = []
        for _, expression, marker in CASES:
            start = time.monotonic()
            os.write(fd, expression.encode() + b"\r")
            until(marker)
            times.append(until(b"prism> "))
        os.write(fd, b":quit\r")
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            done, status = os.waitpid(pid, os.WNOHANG)
            if done:
                pid = None
                if status:
                    raise RuntimeError(status)
                return echo, *times
            if select.select([fd], [], [], 0.01)[0]:
                try:
                    chunk = os.read(fd, 8192)
                    if b"\x1b[6n" in chunk:
                        os.write(fd, b"\x1b[6;8R")
                except OSError as exc:
                    if exc.errno != errno.EIO:
                        raise
        raise TimeoutError("REPL did not quit")
    finally:
        if pid:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", nargs="+", type=Path)
    parser.add_argument("-n", type=int, default=5)
    parser.add_argument("--pause", type=float, default=0,
                        help="seconds between first key echo and first submission")
    parser.add_argument("--output", type=Path, help="save raw samples and executable identities")
    args = parser.parse_args()
    if args.n < 1 or args.pause < 0:
        parser.error("expected positive repetitions and a nonnegative delay")
    records = []
    for binary in args.binaries:
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(PATH=os.environ["PATH"], HOME=tmp, TMPDIR=tmp, TERM="xterm-256color")
            identity = hashlib.sha256(binary.read_bytes()).hexdigest()
            sample(binary.resolve(), env, args.pause)  # warm filesystem caches
            rows = [sample(binary.resolve(), env, args.pause) for _ in range(args.n)]
            labels = ["key echo", *(name for name, _, _ in CASES)]
            if hashlib.sha256(binary.read_bytes()).hexdigest() != identity:
                raise RuntimeError("REPL executable changed during trial")
            records.append(dict(binary=str(binary.resolve()), sha256=identity, pause=args.pause,
                                samples_ms=[dict(zip(labels, row)) for row in rows]))
            medians = map(statistics.median, zip(*rows))
            times = ", ".join(f"{name} {ms:.1f}" for name, ms in zip(labels, medians))
            print(f"{binary} median ms: {times}", flush=True)

    if args.output:
        with args.output.open("x") as out:
            json.dump(records, out, indent=2)


if __name__ == "__main__":
    main()
