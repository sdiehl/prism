"""Check dynamic engagement against a guarded control and a stored callback."""
import argparse
import json
from pathlib import Path

from continuation_profile import profile, HERE
from aliases import Case
from resume_matrix import Program, Interrupt, generate, minimize, render
from frame_cost import workloads


def check_reducer():
    # The failure needs two definitions. A different symptom on a smaller
    # input must not replace the original failure.
    def symptom(xs):
        if any(isinstance(x, Interrupt) for x in xs):
            if any(isinstance(x, Program) and x.mask for x in xs):
                return "mask"
            return "other"
        return None
    small = minimize(list(generate(38, 2)), "mask", symptom, 80)
    if len(small) != 2 or symptom(small) != "mask":
        raise ValueError(small)


def depth_sweep(front, image, depths, routes=(False, True)):
    """Isolate non-tail recursion with one addition after every return."""
    law = Case((1,), mutable=False, shadow=False)
    for depth in depths:
        if depth < 0:
            raise ValueError("negative recursion depth")
        source, trace = render([Program(law, mask=0, depth=depth, forward=False)])
        for general in routes:
            row = profile(front, image, source.encode(), trace, 2, general)
            yield dict(depth=depth, **row)


def exercise(front, image):
    check_reducer()
    # Compare two depths rather than freezing incidental runtime overhead.
    shallow, deep = depth_sweep(front, image, (1, 10000), routes=(False,))
    for group, key in (("samples", "driver_steps"), ("samples", "peak"),
                       ("counters", "cells allocated")):
        if deep[group][key] > shallow[group][key]:
            raise ValueError(f"{key} grew with the number of additive frames")
    programs = {name: (source.encode(), trace) for name, source, trace in workloads()
                if name in ("ResumeBranches", "Bare", "NestedDiscard", "ThreadReader", "ThreadState")}
    programs["PrefixAbort"] = ((HERE / "cases/PrefixAbort.pr").read_bytes(), b"abandon\ncleanup\n1\n")
    records = {}
    for name, (source, trace) in programs.items():
        for general in (False, True):
            r = profile(front, image, source, trace, 2, general)
            records[name, general] = r["samples"]
            print(json.dumps(dict(case=name, **r)), flush=True)
    for name in ("ThreadReader", "ThreadState"):
        if records[name, False]["driver_steps"] or not records[name, True]["driver_steps"]:
            raise ValueError(f"{name}: expected only the general route to enter the driver")
    direct = records["ResumeBranches", False]
    control = records["ResumeBranches", True]
    if direct["armed"] or not control["armed"] or control["armed"] != control["discharged"]:
        raise ValueError("cleanup guard control did not engage")
    for general in (False, True):
        abort = records["PrefixAbort", general]
        if not abort["abandoned"] or not abort["delivered_later"]:
            raise ValueError("pending abandonment not observed")
        if not records["Bare", general]["uncons"]:
            raise ValueError("stored resumption did not replay its queue")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("front", type=Path)
    parser.add_argument("image", type=Path)
    parser.add_argument("--depths", nargs="+", type=int,
                        help="instead profile non-tail recursion, e.g. --depths 1 100 1000 10000")
    args = parser.parse_args()
    if args.depths:
        for result in depth_sweep(args.front.resolve(), args.image.resolve(), args.depths):
            print(json.dumps(result), flush=True)
    else:
        exercise(args.front.resolve(), args.image.resolve())
