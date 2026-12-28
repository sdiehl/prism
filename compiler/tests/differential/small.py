"""Cross callback shape with lexical scope and ambient effects, one file per case."""
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from faults import CASES, check_answer


def programs():
    yield "Original", (CASES / "LocalCallback.pr").read_text(), b"6\n"
    for context, form, capture in product(("pure", "print"), ("literal", "named"), ("closed", "captured")):
        body = ["let apply = \\(f, x) -> f(x)"]
        if capture == "captured":
            body.append("let delta = 1")
        offset = "delta" if capture == "captured" else "1"
        callback = f"\\(a) -> a + {offset}"
        if form == "named":
            body.append(f"let inc = {callback}")
            callback = "inc"
        answer = f"apply({callback}, 5)"
        if context == "pure":
            source = "fn answer() =\n  " + "\n  ".join(body + [answer]) + "\nfn main() = println(answer())\n"
        else:
            if form == "literal" and capture == "closed":
                continue  # Original above.
            source = "fn main() =\n  " + "\n  ".join(body + [f"println({answer})"]) + "\n"
        yield context.title() + form.title() + capture.title(), source, b"6\n"
    shadow = (CASES / "ShadowOperation.pr").read_text()
    for local in ("ask", "reply"):
        yield "Operation" + local.title(), shadow.replace("let ask =", f"let {local} =").replace("k(ask)", f"k({local})"), b"45\n"


def main(reference, image):
    driver = image.resolve() / "bin/prism"
    reference = reference.resolve(strict=True)
    with TemporaryDirectory() as tmp:
        env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
        env.update(HOME=tmp, TMPDIR=tmp)

        def run(*cmd):
            return subprocess.run(cmd, capture_output=True, cwd=tmp, env=env, timeout=90)

        for count, (name, source, expected) in enumerate(programs(), 1):
            file = Path(tmp) / (name + ".pr")
            file.write_text(source)
            try:
                result = run(reference, "run", "--no-warn-shadowing", file)
                if result.returncode or result.stdout != expected + b"=> ()\n" or result.stderr:
                    raise RuntimeError(("reference", result))
                check_answer(run, driver, file, expected, True)
            except Exception:
                print(f"{name}:\n{source}", file=sys.stderr)
                raise
        print(f"{count} small programs agreed across reference, evaluator and compiled routes")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
