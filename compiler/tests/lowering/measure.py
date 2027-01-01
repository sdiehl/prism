"""Profile a lowered frontend in a private build without changing the runtime."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from build import RUST
from runtime import CC, RUNTIME

# Sample helper boundaries before ownership consumes the packet. Both use
# the same step ABI; completed steps carry the tagged boolean true.
COUNTERS = r"""
static unsigned long peak_cells, closure_fields;
static unsigned long sequence[2], cleanup[2];
void lower_sample(long packet, long kind) {
    long *p = (long *)packet;
    unsigned long *samples = kind ? cleanup : sequence;
    samples[p[PRISM_HDR_WORDS] == 3]++;
}
static void lower_report(void) {
    fprintf(stderr, "lower: peak_cells=%lu closure_fields=%lu "
            "sequence_pending=%lu sequence_done=%lu cleanup_pending=%lu cleanup_done=%lu\n",
            peak_cells, closure_fields, sequence[0], sequence[1], cleanup[0], cleanup[1]);
}
"""


def replace_once(body, old, new):
    if body.count(old) != 1:
        raise ValueError(f"unexpected runtime at {old}")
    return body.replace(old, new)


def instrument(src, work, limit):
    rt = RUST / "runtime"
    mem = (rt / "prism_mem.c").read_text()
    mem = replace_once(mem, "long prism_live_cells = 0;",
                       "long prism_live_cells = 0;\n" + COUNTERS)
    mem = replace_once(mem, "prism_live_cells++;", f"""
    prism_live_cells++;
    if ((unsigned long)prism_live_cells > peak_cells) peak_cells = prism_live_cells;
    if (peak_cells > {limit}UL) {{
        fprintf(stderr, "lower: live cell limit exceeded\\n");
        exit(2);
    }}""")
    mem = replace_once(mem, "prism_closures++;", "prism_closures++; closure_fields += n_words;")
    mem = replace_once(mem, "static void prism_alloc_report(void) {",
                       "static void prism_alloc_report(void) {\n    lower_report();")
    (work / "mem.c").write_text(mem)
    ir = src.read_text()
    for kind, name in enumerate(("sequence", "ensure")):
        key = f"define i64 @prismfn_ZslowerZd{name}(i64 %arg0, i64 %arg1) nounwind {{\nentry:"
        ir = replace_once(ir, key, key + f"\n  call void @lower_sample(i64 %arg0, i64 {kind})")
    (work / "probe.ll").write_text(ir + "\ndeclare void @lower_sample(i64, i64)\n")
    exe = work / "probe"
    subprocess.run([CC, "-O0", "-Wno-override-module", "-ffp-contract=off", "-I", rt,
                    work / "probe.ll", work / "mem.c", RUNTIME / "libprism_rt.a",
                    RUNTIME / "libprism_libm.a", "-lm", "-pthread", "-o", exe], check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path, help="stage2/frontend.ll")
    parser.add_argument("sources", nargs="*", type=Path)
    parser.add_argument("--max-cells", type=int, default=40_000_000)
    args = parser.parse_args()
    if args.max_cells <= 0:
        parser.error("positive live cell limit required")
    with TemporaryDirectory() as tmp:
        worker = instrument(args.ir, Path(tmp), args.max_cells)
        env = {**os.environ, **{f"PRISM_{k}": "1" for k in
               ("CHECK_LEAKS", "ALLOC_STATS", "EFFOP_STATS", "RC_STATS")}}
        for path in args.sources or [HERE / "cases/BoxedChoice.pr"]:
            start = monotonic()
            with subprocess.Popen([worker, "native", "--lib", RUST / "lib", path],
                                  env=env, stdout=subprocess.DEVNULL) as p:
                _, status, stats = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
            peak = stats.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
            print(f"{path} {monotonic()-start:.2f}s peak RSS {peak / 2**20:.1f} MiB", flush=True)
            if p.returncode:
                raise SystemExit(p.returncode)


if __name__ == "__main__":
    main()
