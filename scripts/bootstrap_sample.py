"""Optional Darwin sampling for bootstrap-perf. Never time a sampled process."""

from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import bootstrap_loops as loops
import lexperf as lex

# The launcher waits in pthread_join. Count each worker sample once by
# subtracting immediate child totals in sample's unthresholded call graph.
FRAME = re.compile(r"^(\D*?)(\d+) (\S+)\s+\(in ")
DURATION = 2


def leaves(report):
    graph = report.split("Call graph:", 1)[1].split("Total number in stack", 1)[0]
    counts = Counter()
    stack = []
    for line in graph.splitlines():
        if "Thread_" in line:
            stack.clear()
        match = FRAME.match(line)
        if not match:
            continue
        indent, n, name = match.groups()
        depth = len(indent)
        while stack and stack[-1][0] >= depth:
            stack.pop()
        if not stack and name != "thread_start":
            continue
        if stack:
            counts[stack[-1][1]] -= int(n)
        counts[name] += int(n)
        stack.append((depth, name))
    if not counts.total() or min(counts.values()) < 0:
        raise ValueError("missing or inconsistent sample call graph")
    return +counts


def profile(cmd, directory):
    report = directory / "sample.txt"
    report.unlink(missing_ok=True)
    with subprocess.Popen(cmd, stdout=subprocess.DEVNULL) as proc:
        try:
            subprocess.run(
                ["sample", str(proc.pid), str(DURATION), "1", "-file", report],
                check=True,
                timeout=60,
                capture_output=True,
            )
        finally:
            if proc.poll() is None:
                proc.terminate()
            elif proc.returncode:
                raise ValueError(f"profile worker failed: {cmd}")
    samples = leaves(report.read_text())
    return dict(
        worker=lex.file_identity(cmd[0]),
        samples=samples.total(),
        leaves=dict(samples.most_common()),
    )


def collect(cli, frame, packet, source):
    if not shutil.which("sample"):
        raise RuntimeError("--sample requires macOS sample")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        shutil.copy("packages/tc/src/Tc.pr", directory)

        def repeated(name, source, flags=()):
            body = loops.replace(source, "fn main() =", "fn bench_once() =")
            path = directory / f"{name}.pr"
            path.write_text(body + """
fn bench_repeat(n : Int) =
  if n > 0 then
    bench_once()
    bench_repeat(n - 1)
  else
    ()

fn main() = bench_repeat(1000)
""")
            binary = directory / name
            subprocess.run(
                [cli, *flags, path, "-o", binary],
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                timeout=600,
            )
            return binary

        lexer = repeated("lexbench", Path("benches/lexbench.pr").read_text())
        rows = {
            layer: profile([lexer, source, layer], directory) for layer in lex.LAYERS
        }
        checker = repeated("checker", Path("packages/tc/src/Bootstrap.pr").read_text())
        rows["checker"] = profile([checker, "--artifact-files", *packet], directory)
        rows["core"] = profile(
            [frame.parent / "coreprobe", frame, "rewrite", "100000"], directory
        )
        for name, text, _ in [*loops.lu(), *loops.buffers()]:
            exe = repeated(name, text, ["-O2"])
            rows[name] = profile([exe], directory)
        name, text = next(loops.kernels())
        rows[name] = profile([repeated(name, text, ["-O2"])], directory)
        return rows
