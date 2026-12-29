"""Seed a real affected failure and a missed failure in a complete tiny suite."""
from contextlib import chdir
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from shadow_tests import run


def exercise(driver):
    with TemporaryDirectory() as tmp, chdir(tmp):
        Path("src").mkdir()
        leaf = Path("src/Leaf.pr")
        leaf.write_text("pub fn answer() = 42\n")
        Path("src/Middle.pr").write_text("import Leaf (answer)\npub fn value() = answer()\n")
        Path("src/Uses.pr").write_text("""import Middle (value)
test fn transitively() = if value() == 42 then () else exit(1)
""")
        other = Path("src/Other.pr")
        other.write_text("test fn independent() = ()\n")
        clean = run(driver, {leaf}, 4)
        assert not clean["failures"] and len(clean["cases"]) == 2
        leaf.write_text("pub fn answer() = 43\n")
        other.write_text("test fn independent() = exit(1)\n")
        # Deliberately withhold one changed file. Both tests must still run.
        result = run(driver, {leaf}, 4)
        assert sorted(result["failures"]) == ["Other::independent", "Uses::transitively"], result
        assert result["missed"] == ["Other::independent"], result
        assert result["avoidable_execution_seconds"] > 0 and result["compilation_savings"] is None
        print("Shadow selection detected the withheld failure")


if __name__ == "__main__":
    exercise(Path(sys.argv[1]).resolve(strict=True))
