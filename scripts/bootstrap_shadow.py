"""Exercise a pinned native worker against the authoritative syntax exports."""

import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time

import lexperf as lex

CLI = Path("target/release/prism")
SOURCE = "benches/syntax_worker.pr"
TOKEN_PHASE = "syntax-tokens"
SURFACE_PHASE = "surface-syntax"
PHASES = (TOKEN_PHASE, SURFACE_PHASE)
SELF = (
    "lib/std/Syntax/Lex.pr",
    "lib/std/Syntax/Layout.pr",
    "lib/std/Syntax/Parse.pr",
    SOURCE,
)
PACKAGE_INPUTS = (
    "packages/lint/src/Pragma.pr",
    "packages/spectra/src/Theme.pr",
    "packages/tc/src/Tc.pr",
    "packages/typst/src/Typst.pr",
    "packages/tzdb/src/Tzdb.pr",
)
BLOCK_DEPTH = 128
BRACKET_DEPTH = 2048
INTERPOLATION_DEPTH = 64
TIMEOUT = 60
MAX_RESPONSE = 1024
MAX_INPUT = 4 * 1024 * 1024
MAX_OUTPUT = 128 * 1024 * 1024


def dump(phase, path):
    return subprocess.run(
        [CLI, "dump", phase, path], capture_output=True, timeout=TIMEOUT, check=True
    ).stdout.removesuffix(b"\n")


class Worker:
    def __init__(self, process):
        self.process = process
        self.pending = b""
        self.metrics = {}

    def receive(self):
        deadline = time.monotonic() + TIMEOUT
        pipe = self.process.stdout
        while b"\n" not in self.pending:
            room = MAX_RESPONSE - len(self.pending)
            if not room:
                raise ValueError("oversized worker response")
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not select.select([pipe], [], [], remaining)[0]:
                raise TimeoutError("no worker response")
            chunk = os.read(pipe.fileno(), room)
            if not chunk:
                raise ValueError("truncated or oversized worker response")
            self.pending += chunk
        line, self.pending = self.pending.split(b"\n", 1)
        return line.decode()

    def send(self, mode):
        command = mode.encode()
        if (
            not command
            or len(command) >= MAX_RESPONSE
            or b"\n" in command
            or b"\r" in command
        ):
            raise ValueError("invalid worker command")
        self.process.stdin.write(command + b"\n")
        self.process.stdin.flush()
        return self.receive()


@contextmanager
def worker(command, header):
    started = time.perf_counter()
    with tempfile.TemporaryFile() as errors, subprocess.Popen(
        command,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=errors,
        env={**os.environ, "PRISM_CHECK_LEAKS": "1"},
    ) as process:
        client = Worker(process)
        try:
            if client.receive() != header:
                raise ValueError("incompatible worker protocol")
            client.metrics["launch_seconds"] = time.perf_counter() - started
            yield client
            process.stdin.close()
            deadline = time.monotonic() + TIMEOUT
            # wait4 reports this worker alone, excluding compiler subprocesses.
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    process.returncode = os.waitstatus_to_exitcode(status)
                    break
                if time.monotonic() >= deadline:
                    raise TimeoutError("worker failed to stop")
                time.sleep(0.01)
            errors.seek(0)
            log = errors.read()
            if process.returncode or b"prism: 0 cells leaked" not in log.splitlines():
                raise RuntimeError(log.decode(errors="replace"))
            if client.pending or process.stdout.read(1):
                raise ValueError("extra worker response")
            client.metrics["peak_rss_bytes"] = usage.ru_maxrss * (
                1 if sys.platform == "darwin" else lex.KIB
            )
        finally:
            if process.poll() is None:
                process.kill()


def core_session(binary, frames, directory):
    """Exercise both edit protocols in one process, including recovery."""
    source = directory / "core.bin"
    rows = []
    with worker([binary, source, "serve"], "coreprobe 1 2") as client:
        for mode, frame in frames:
            expected = subprocess.check_output(
                [binary, frame, mode, "1"], timeout=TIMEOUT
            )
            if not expected.endswith(b"ok\n"):
                raise ValueError(f"invalid reference for {frame}")
            data = frame.read_bytes()
            for invalid in (data[:3], bytes(len(data)), data + b"x"):
                source.write_bytes(invalid)
                if client.send(mode) != "invalid":
                    raise ValueError(f"accepted malformed {mode} frame")
            start = time.perf_counter()
            source.write_bytes(data)
            line = client.send(mode)
            for i, want in enumerate(expected.decode().splitlines()):
                if i:
                    line = client.receive()
                if line != want:
                    raise ValueError(f"wrong edit at {frame} line {i}")
            elapsed = time.perf_counter() - start
            rows.append(
                dict(
                    source=lex.file_identity(frame),
                    mode=mode,
                    seconds=elapsed,
                    result=lex.bytes_identity(expected, mode),
                )
            )
    return dict(rows=rows, **client.metrics)


def check_invalid_frames(client, source, output, schemas, doc):
    """Reject malformed frames in the same process as the subsequent valid request."""
    tokens, surface = schemas
    wrong_schema = {"schema": "unknown\nok\n" + "x" * MAX_RESPONSE}
    wrong_digest = dict(doc, source=dict(digest="bad", text=""))
    invalid = "error invalid token frame"
    cases = (
        (tokens, b"{}", invalid),
        (surface, b"\xff", "error invalid UTF-8"),
        (tokens, b" " * (MAX_INPUT + 1), "error frame too large"),
        (surface, json.dumps(wrong_schema).encode(), invalid),
        (tokens, json.dumps(wrong_digest).encode(), "error source digest mismatch"),
        ("unknown", b"{}", "error unknown schema"),
    )
    output.unlink(missing_ok=True)
    for mode, frame, expected in cases:
        source.write_bytes(frame)
        if client.send(mode) != expected or output.exists():
            raise ValueError(f"invalid request did not produce {expected!r}")
    return len(cases)


def check_lex_errors(client, source, output, schemas, doc):
    """Both entry points must preserve the lexical rejection code."""
    fixtures = lex.ROOT / "tests/fixtures/syntax"
    checked = []
    for path in sorted(fixtures.glob("malformed_*.syntax-diagnostics.json")):
        artifact = json.loads(path.read_bytes())
        diagnostic = artifact["diagnostics"][0]
        if diagnostic["phase"] != "lex":
            continue
        request = dict(doc, source=artifact["source"])
        source.write_bytes(json.dumps(request).encode())
        code = diagnostic["code"]
        for mode in schemas:
            if client.send(mode) != f"error {code}" or output.exists():
                raise ValueError(f"{path} {mode} did not preserve {code}")
        checked.append(code)
    if not checked:
        raise ValueError("no lexical rejection fixtures")
    return checked


def stress_inputs(directory):
    brackets = directory / "brackets.pr"
    brackets.write_text(
        "fn deep() = " + "(" * BRACKET_DEPTH + "1" + ")" * BRACKET_DEPTH + "\n"
    )
    interpolation = directory / "interpolation.pr"
    interpolation.write_text(
        "fn deep() = "
        + '"λ{' * INTERPOLATION_DEPTH
        + '"x"'
        + '}"' * INTERPOLATION_DEPTH
        + "\n"
    )
    blocks = directory / "blocks.pr"
    lines = ["fn blocks() ="]
    for level in range(1, BLOCK_DEPTH + 1):
        indent = "    " * (level - 1)
        lines.append(indent + "  match 1 of")
        lines.append(indent + "    _ =>")
    lines.append("    " * BLOCK_DEPTH + "  0")
    blocks.write_text("\n".join(lines) + "\n")
    return [*PACKAGE_INPUTS, brackets, interpolation, blocks]


def diagnostics(directory, paths):
    # Move the known faults across real module boundaries and deep expressions.
    # The Rust diagnostic supplies the byte offset and message for each new text.
    fixtures = lex.ROOT / "tests/fixtures/syntax"
    harness = directory / "diagnose"
    subprocess.run(
        [CLI, fixtures / "consumers/diag_check.pr", "-o", harness],
        check=True,
        timeout=TIMEOUT,
    )
    source = directory / "invalid.pr"
    frame = directory / "diagnostic.json"
    rows = []
    for fixture in sorted(fixtures.glob("malformed_*.syntax-diagnostics.json")):
        fault = json.loads(fixture.read_bytes())
        diag = fault["diagnostics"][0]
        if diag["phase"] != "lex":
            continue
        for path in paths:
            prefix = Path(path).read_bytes() + "\n-- λ\r\n".encode()
            source.write_bytes(prefix + fault["source"]["text"].encode())
            frame.write_bytes(dump("syntax-diagnostics", source))
            [actual] = json.loads(frame.read_bytes())["diagnostics"]
            if (
                actual["code"] != diag["code"]
                or actual["span"][0] != len(prefix) + diag["span"][0]
            ):
                raise ValueError(f"wrong Rust rejection for {path} + {fixture.name}")
            verdict = subprocess.check_output(
                [harness, frame], timeout=TIMEOUT
            ).decode()
            if not verdict.startswith(f"ok {diag['code']} "):
                raise ValueError(f"{path} + {fixture.name}: {verdict}")
            rows.append(
                dict(
                    source=lex.file_identity(source),
                    prefix=str(path),
                    code=actual["code"],
                    offset=actual["span"][0],
                )
            )
    if not rows:
        raise ValueError("no generated diagnostic cases")
    return rows


def session(
    binary, identity, paths, schemas, directory, *, streams=None, tokens_only=False
):
    source, output = directory / "source", directory / "output"
    if lex.file_identity(binary) != identity:
        raise ValueError("worker binary changed since build")
    rows = []
    with worker([binary, source, output], " ".join(schemas)) as client:
        for path in paths:
            if Path(path).stat().st_size > MAX_INPUT:
                raise ValueError(f"oversize source {path}")
            expected = dump(TOKEN_PHASE, path)
            doc = json.loads(expected)
            if doc["source"]["text"].encode() != Path(path).read_bytes():
                raise ValueError(f"source changed for {path}")
            doc.update(raw=[], parse=[], trivia=[])
            request = json.dumps(doc, ensure_ascii=False).encode()
            if len(request) > MAX_INPUT:
                raise ValueError(f"oversize syntax frame for {path}")
            if not rows:
                client.metrics["rejected_frames"] = check_invalid_frames(
                    client, source, output, schemas, doc
                )
                client.metrics["lex_errors"] = check_lex_errors(
                    client, source, output, schemas, doc
                )
            for phase, schema in zip(PHASES, schemas):
                if phase == SURFACE_PHASE:
                    if tokens_only:
                        continue
                    expected = dump(phase, path)
                output.unlink(missing_ok=True)
                start = time.perf_counter()
                source.write_bytes(request)
                response = client.send(schema)
                if response != "ok":
                    raise ValueError(f"{path} {phase}: {response}")
                if output.stat().st_size > MAX_OUTPUT:
                    raise ValueError("oversize response")
                actual = output.read_bytes()
                elapsed = time.perf_counter() - start
                if actual != expected:
                    raise ValueError(f"{path} {phase} differs from Rust")
                if streams and phase == TOKEN_PHASE and path != SOURCE:
                    module = ".".join(
                        Path(path).relative_to("lib/std").with_suffix("").parts
                    )
                    (streams / f"{module}.json").write_bytes(actual)
                rows.append(
                    dict(
                        source=lex.file_identity(path),
                        phase=phase,
                        input_bytes=len(request),
                        seconds=elapsed,
                        artifact=lex.bytes_identity(actual, phase),
                    )
                )
    return dict(rows=rows, **client.metrics)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="store_true")
    parser.add_argument(
        "--output", type=Path, default=Path("target/bootstrap-shadow.json")
    )
    args = parser.parse_args()
    os.chdir(lex.ROOT)
    os.environ["PRISM_COMPILER_CACHE"] = "0"
    paths = list(SELF)
    if args.corpus:
        paths.extend(name for name, _ in lex.committed_corpus() if name not in SELF)
    schemas = [json.loads(dump(phase, SELF[0]))["schema"] for phase in PHASES]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        binary = root / "worker"
        subprocess.run([CLI, SOURCE, "-o", binary], check=True)
        identity = lex.file_identity(binary)
        receipt = dict(
            compiler=lex.file_identity(CLI),
            worker=identity,
            schemas=schemas,
            stdlib=lex.bytes_identity(dump("stdlib-hash", SELF[0]), "stdlib"),
            sessions=[],
        )
        stress = stress_inputs(root)
        receipt["diagnostics"] = diagnostics(root, stress)
        receipt["tokens"] = session(
            binary, identity, stress, schemas, root, tokens_only=True
        )
        print(
            f"{len(stress)} token streams matched, {len(receipt['diagnostics'])} generated diagnostics matched"
        )
        for label, order in (("forward", paths), ("reverse", reversed(paths))):
            directory = root / label
            directory.mkdir()
            receipt["sessions"].append(
                session(binary, identity, order, schemas, directory)
            )
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        f"{len(paths)} files matched Rust tokens, trivia, layout and AST in both orders"
    )


if __name__ == "__main__":
    main()
