"""Check the native object boundary against fresh split and whole links."""
import os
from pathlib import Path
import subprocess
import sys
from textwrap import indent
from tempfile import TemporaryDirectory


def exercise(prism, root):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PRISM_")}
    env["HOME"] = str(root)
    cache = root / "native objects"
    leaf = root / "Leaf.pr"
    main = root / "Main.pr"
    provider = "pub fn choose(b : Bool) : Int = if b then 41 else 7\n"
    caller = "import Leaf (choose)\nfn main() = println(choose(true) + 1)\n"
    leaf.write_text(provider)
    main.write_text(caller)

    def build(answer, decision, *flags, backend="native", directory=cache, split=False):
        out = root / "app"
        out.unlink(missing_ok=True)
        cmd = [prism, "build", "--backend", backend, "-O0", "Main.pr", "-o", out,
               "--reuse-objects", directory, *flags]
        result = subprocess.run(cmd, cwd=root, env=env, capture_output=True, timeout=120)
        assert result.returncode == 0, result
        if split:
            assert b"native fragments" in result.stderr, result.stderr
        elif decision:
            assert f"native object {decision}".encode() in result.stderr, result.stderr
        else:
            assert b"native object" not in result.stderr, result.stderr
        actual = subprocess.check_output([out], cwd=root, env=env, timeout=10)
        assert actual == f"{answer}\n".encode(), actual
        return out.read_bytes()

    rejected = subprocess.run([prism, "build", "--backend", "llvm", "Main.pr",
                               "--reuse-objects", cache, "-o", root / "app"],
                              cwd=root, env=env, capture_output=True, timeout=120)
    assert rejected.returncode and b"requires a native backend" in rejected.stderr
    assert not cache.exists()
    cold = build(42, "miss")
    obj, = cache.glob("*.o")
    good = obj.read_bytes()
    assert b"prismfn_LeafZdchoose" in good and b"prismfn_main" not in good
    stamp = obj.stat().st_mtime_ns
    assert build(42, "hit", backend="native-scan") == cold

    # Change callers and closure tags without changing the closed leaf.
    main.write_text(caller.replace("+ 1", "+ 2"))
    edited = build(43, "hit", "--reuse-core", root / "checked")
    assert build(43, "miss", directory=root / "fresh") == edited
    build(43, None, "--no-compiler-cache")
    main.write_text("import Leaf (choose)\nfn use_it(f) = f(true)\n"
                    "fn main() = println(use_it(\\(b) -> choose(b) + 4))\n")
    build(45, "hit")
    build(45, None, "--no-compiler-cache")
    assert obj.stat().st_mtime_ns == stamp

    main.write_text(caller)
    leaf.write_text(provider.replace("41", "51"))
    build(52, "miss")
    other, = set(cache.glob("*.o")) - {obj}
    leaf.write_text(provider)
    for damaged in (good[:12], other.read_bytes()):
        obj.write_bytes(damaged)
        assert build(42, "miss") == cold
        assert obj.read_bytes() == good
    obj.with_suffix(".o.seal").unlink()
    assert build(42, "miss") == cold
    build(42, "miss", backend="native-stack")
    build(42, "hit", backend="native-stack")
    assert build(42, "hit") == cold

    # Relocatable fragments may contain calls, jumps and data references.
    # Make an early function grow, moving every later symbol and unwind row.
    chain = "".join(f"fn f{i}(x : Int) = f{i - 1}(x) + 1\n" for i in range(1, 129))
    chain += "fn main() = println(f128(choose(true)))\n"
    prefix = "import Leaf (choose)\nfn f0(x : Int) = "
    parts = root / "parts"
    flags = ("--reuse-groups", root / "groups", "--compiler-stats")
    main.write_text(prefix + "x\n" + chain)
    seed = build(169, "miss", *flags, directory=parts)
    assert build(169, "miss", directory=root / "cold") == seed
    chunks = sorted(parts.glob("*.part"))
    assert len(chunks) > 1
    good_part = chunks[0].read_bytes()
    chunks[0].write_bytes(good_part[:9])
    assert build(169, "hit", *flags, directory=parts) == seed
    assert chunks[0].read_bytes() == good_part
    main.write_text(prefix + "if x > 0 then x + 1 else x - 1\n" + chain)
    # Changing the set of closed leaves may also invalidate the leaf object.
    rebuilt = build(170, None, *flags, directory=parts, split=True)
    assert build(170, "miss", directory=root / "edited") == rebuilt
    main.write_text(caller)

    # A cache path that cannot be created must not prevent a valid link.
    assert build(42, "unavailable", directory=leaf) == cold
    assert leaf.read_text() == provider

    # A retained object must still be self-contained.
    build(42, "bypass", "--save-temps")
    saved = (root / "app.o").read_bytes()
    assert b"prismfn_LeafZdchoose" in saved and b"prismfn_main" in saved
    main.write_text("fn main() = println(7)\n")
    build(7, "bypass")

    # Forced-general lowering expands each handler into dozens of JSON
    # containers. The native worker must accept its own lowered packet.
    body = "println(1)"
    for i in range(12):
        body = (f"handle ask() with\n  ask() resume k{i} =>\n    let x{i} =\n"
                + indent(body, "      ") + f"\n    k{i}(x{i})\n  return r => r")
    main.write_text("effect Ask\n  ask() : Unit\nfn main() =\n" + indent(body, "  ") + "\n")
    build(1, "bypass", "--general")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(sys.argv[1]).resolve() / "bin/prism", Path(tmp))
    print("Native object reuse agrees with fresh links")
