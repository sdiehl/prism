"""Matched native timing plus uniform, validated Core seeks. Run from compiler/."""
import hashlib
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def command(*args, **kwargs):
    return subprocess.check_output(args, timeout=180, **kwargs)


def timed(*args):
    start = time.perf_counter_ns()
    output = command(*args)
    return output, time.perf_counter_ns() - start


def guest(n, io):
    action = "println(i)" if io else "()"
    return f"""fn walk(i : Int) : Unit ! {{IO}} =
  if i == 0 then println("done") else
    {action}
    walk(i - 1)

fn main() = walk({n})
"""


def measure(image, worker, root, name, source):
    file = root / f"{name}.pr"
    file.write_text(source)
    plain, recorder = root / "plain", root / "recorder"
    build = image / "bin/prism", "build", file, "-o"
    command(*build, plain)
    command(*build, recorder, env=dict(os.environ, PRISM_RUNTIME=str(image / "runtime/replay")))
    pin = hashlib.sha256(file.read_bytes()).hexdigest()
    samples = []
    for i in range(12):
        trace = root / f"{name}-{i}"
        record = recorder, "record", trace, pin
        if i % 2:
            (a, t), (b, u) = timed(plain), timed(*record)
        else:
            (b, u), (a, t) = timed(*record), timed(plain)
        if a != b or not trace.exists():
            raise ValueError("recording did not reproduce stdout")
        if i >= 2:
            samples.append((t, u))
    t, u = [statistics.median(column) for column in zip(*samples)]
    print(name, f"plain {t/1e6:.3f}ms recorded {u/1e6:.3f}ms {trace.stat().st_size} bytes")
    runs = {}
    for _ in range(3):
        for line in command(worker, file, image / "lib").splitlines():
            stride, saved, stops, index, seek = map(int, line.split())
            runs.setdefault((stride, saved, stops), []).append((index, seek / stops))
    for (stride, saved, stops), values in runs.items():
        index, seek = [statistics.median(column) for column in zip(*values)]
        print(f"stride {stride} saved {saved}/{stops} index {index/1e6:.2f}ms seek {seek/1e3:.1f}us")


if __name__ == "__main__":
    image = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if len(sys.argv) > 2:
            worker = Path(sys.argv[2]).resolve()
        else:
            worker = root / "checkpoints"
            command(image / "bin/prism", "build", "benches/Checkpoints.pr", "-o", worker)
        for name, n, io in [("Short", 5, False), ("Long", 500, False), ("Output", 200, True)]:
            measure(image, worker, root, name, guest(n, io))
