"""Compare the installed explanation catalog and single-file formatting against Rust."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from retirement import run


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("installed", type=Path)
    parser.add_argument("reference_root", type=Path)
    args = parser.parse_args()
    tools = [p.resolve(strict=True) for p in (args.reference, args.installed)]
    bands = args.reference_root / "crates/prism-cli/src/cli/explain"
    codes = sorted(c for f in bands.glob("band*.rs")
                   for c in re.findall(r'code: "(E[0-9]+)"', f.read_text()))
    check(codes and len(set(codes)) == len(codes), "empty or duplicate catalog")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for code in [*codes, codes[0].lower(), codes[0][1:], "bogus", "E0000"]:
            a, b = [run([tool, "explain", code], root) for tool in tools]
            expected = a.stdout
            if code == "E6052":
                # The reference predates checking @local. Pin both additions.
                expected = expected.replace(
                    b"rather than ignored.\n",
                    b"rather than ignored. `local` is checked on a parameter or the value of a "
                    b"`let`, and is rejected anywhere else for the same reason.\n",
                ).replace(b"or `noescape`.", b"`noescape`, or `local`.")
            elif code == "E6061":
                expected = expected.replace(
                    b"scoped callback can lose its token\n\n",
                    b"scoped value can outlive its scope\n\n"
                    b"A value is scoped when a callback receives it at an `@ noescape` domain, "
                    b"or when a parameter or `let` binds it at `@ noescape` or `@ local`. ",
                )
            check((a.returncode, expected, a.stderr) == (b.returncode, b.stdout, b.stderr), code)
            if code in codes:
                check(a.returncode == 0 and a.stdout.startswith((code + ": ").encode()), code)
        print(f"{len(codes)} pages checked including @local, aliases and unknown codes")
        source = root / "Main.pr"
        raw = b"fn main()=println(42)\n"
        canon = b"fn main() = println(42)\n"
        bad = b"fn main( =\n"
        for data, flags, success in [(raw, ["--stdout"], True), (raw, ["--check"], False),
                                     (raw, [], True), (canon, ["--check"], True),
                                     (canon, [], True), (bad, [], False)]:
            results = []
            for tool in tools:
                source.write_bytes(data)
                p = run([tool, "fmt", "Main.pr", *flags], root)
                check(p.returncode == 0 if success else 0 < p.returncode < 128 and p.stderr, flags)
                check(source.read_bytes() == (canon if success and not flags else data), flags)
                results.append((p.returncode, p.stdout, p.stderr if data != bad else None))
            check(results[0] == results[1], results)
        print("single-file format, check, stdout, idempotence and malformed input passed")


if __name__ == "__main__":
    main()
