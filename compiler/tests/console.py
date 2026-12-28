"""Exercise the installed Core console without a C compiler."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise(image, work):
    env = dict(os.environ, HOME=str(work), PRISM_HOME=str(image), PRISM_CC="/usr/bin/false")
    for key in ("PRISM_FRONTEND", "PRISM_LIB"):
        env.pop(key, None)

    def run(*args, stdin=""):
        return subprocess.run([image / "bin/prism", "exec", *args, "Main.pr"], cwd=work,
                              env=env, input=stdin, text=True, capture_output=True, timeout=30)

    source = work / "Main.pr"
    source.write_text('fn main() =\n  println(42)\n  eprint("diagnostic")\n  println("漢")\n')
    result = run("interpret")
    assert (result.returncode, result.stdout, result.stderr) == (0, "42\n漢\n", "diagnostic"), result
    result = run("steps", "--json")
    assert result.returncode == 0 and not result.stderr, result
    doc = json.loads(result.stdout)
    assert doc["format"] == "prism-step-ruler-v1"
    rows = doc["rows"]
    assert [r["preview"] for r in rows] == ["42", "\n", "diagnostic", "漢", "\n"], rows
    positions = [r["step"] for r in rows]
    assert positions == sorted(set(positions)) and positions[-1] <= doc["total_steps"]
    source.write_text('import Path (..)\nfn main() = println(path_str(root() </> relative(["usr"]) </> relative(["bin"])))\n')
    result = run("interpret")
    assert (result.returncode, result.stdout, result.stderr) == (0, "/usr/bin\n", ""), result
    # A state handler returns a transformer before it resumes. Cleanup
    # must still see the enclosing handler and run exactly once.
    source.write_text("""fn main() =
  var n := 0
  let value =
    handle (n := 1) with
      return _ => n
      finally => n := n + 1
  println((value, n))
""")
    result = run("interpret")
    assert (result.returncode, result.stdout, result.stderr) == (0, "(1, 2)\n", ""), result
    (work / "input.txt").write_text("live")
    source.write_text('fn main() = println(read_file("input.txt"))\n')
    result = run("interpret")
    assert result.returncode != 0 and not result.stdout, result
    result = run("interpret", "--live")
    assert (result.returncode, result.stdout, result.stderr) == (0, "live\n", ""), result
    source.write_text('fn main() =\n  println(read_line())\n  eprint(show(read_int()))\n  exit(7)\n')
    result = run("interpret", "--live", stdin="hello\n42\n")
    assert (result.returncode, result.stdout, result.stderr) == (7, "hello\n", "42"), result
    # Reject invalid tensor views before crossing into the runtime.
    source.write_text("fn main() =\n  let a = tbuf_new(1, 0.0)\n"
                      "  println(tbuf_sum_mul_add(a, a, a, 0, 0, 1))\n")
    result = run("interpret", "--live")
    assert result.returncode == 1 and "invalid tensor slice" in result.stderr, result
    source.write_text('fn main() = println(read_file("does-not-exist"))\n')
    result = run("interpret")
    assert result.returncode != 0 and not result.stdout, result


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
    print("console checks passed")
