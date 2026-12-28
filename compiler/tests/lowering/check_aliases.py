"""Run closed alias laws and reduce a failing route while preserving its verdict."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from aliases import Case, batch, cases, shrink
from frame_cost import sample, TraceMismatch, FrontendRefusal
from native_matrix import trial


def classify(args, source, expected, level, route):
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        path = cwd / "Input.pr"
        path.write_text(source)
        if route in ("interp", "rust", "cells"):
            result = trial(args, path, level, route)
            if result.get("kind"):
                raise ValueError(result)
            if result["status"] or result["stderr"] or result["files"]:
                raise ValueError(result)
            return None if result["stdout"] == expected.hex() else "trace"
        try:
            sample(args.frontend, args.image, cwd, level, route == "general", expected)
        except TraceMismatch:
            return "trace"
        except FrontendRefusal as exc:
            return str(exc)
    return None


def check(args, suite, level, route):
    def judge(samples):
        return classify(args, *batch(samples), level, route)

    reason = judge(suite)
    if reason is None:
        print(level, route, len(suite), "passed", flush=True)
        return
    # Preserve interactions that require more than one definition.
    sample_case = next((c for c in suite if judge([c]) == reason), None)
    reduced = suite
    if sample_case is not None:
        reduced = [shrink(sample_case, reason, lambda c: judge([c]))]
    source, expected = batch(reduced)
    args.output.mkdir(parents=True, exist_ok=True)
    for label, pair in (("original", batch(suite)), ("reduced", (source, expected))):
        stem = args.output / f"{route}-O{level}-{label}"
        stem.with_suffix(".pr").write_text(pair[0])
        stem.with_suffix(".stdout").write_bytes(pair[1])
    raise SystemExit(f"{route} O{level}: {reason}. Witness in {args.output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("reference", "observer", "frontend", "image", "output"):
        parser.add_argument(arg, type=lambda p: Path(p).resolve())
    parser.add_argument("--probe", choices=["closure", "storage"])
    parser.add_argument("--levels", default="0,1,2")
    parser.add_argument("--routes", default="interp,rust,cells,fast,general")
    args = parser.parse_args()
    args.ir_levels = ()
    suite = list(cases())
    if args.probe:
        suite = [Case((2, 3), shared=args.probe == "closure", stored=args.probe == "storage",
                      direct_alias=True)]
    for level in map(int, args.levels.split(",")):
        for route in args.routes.split(","):
            if route not in ("interp", "rust", "cells", "fast", "general"):
                parser.error("unknown route")
            check(args, suite, level, route)
