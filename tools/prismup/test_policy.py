"""Offline release policy tests. Run after cargo build in this directory."""
import hashlib
import os
import tarfile
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
MANAGER = Path(os.getenv("PRISMUP_BIN", ROOT / "tools/prismup/target/debug/prismup")).resolve()
INSTALLER = ROOT / "scripts/install.sh"


class Policy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.manifest = self.home / ".cache/prismup/versions.txt"
        self.manifest.parent.mkdir(parents=True)
        self.manifest.write_text("0.9.0\n0.10.0 self-hosted\n0.11.0\n")
        self.current = self.home / ".prismup/bin/prism"
        for version in ("0.9.0", "0.10.0", "0.11.0"):
            tool = self.home / ".prismup/prism" / version / "prism"
            tool.parent.mkdir(parents=True)
            tool.write_text(f"#!/bin/sh\necho prism {version}\n")
            tool.chmod(0o755)
        self.env = dict(HOME=str(self.home), PATH=f"{self.home}:/bin:/usr/bin")

    def command(self, *args, ok=True):
        result = subprocess.run(args, env=self.env, text=True, capture_output=True, timeout=10)
        self.assertEqual(result.returncode == 0, ok, result)
        return result

    def test_mixed(self):
        listing = self.command(MANAGER, "-l").stdout
        self.assertIn("0.9.0 [legacy Rust]", listing)
        self.assertIn("0.10.0 [self-hosted]", listing)
        self.command(MANAGER, "-u")
        self.assertEqual(self.current.resolve().parent.name, "0.10.0")
        for flag in ("-i", "-s"):
            refused = self.command(MANAGER, flag, "0.9.0", ok=False)
            self.assertIn("--allow-legacy", refused.stderr)
            self.assertEqual(self.current.resolve().parent.name, "0.10.0")
            result = self.command(MANAGER, flag, "v0.9.0", "--allow-legacy")
            self.assertIn("warning:", result.stderr)
        self.assertEqual(self.current.resolve().parent.name, "0.9.0")
        self.command(MANAGER, "-r", "0.11.0")
        self.command(MANAGER, "-u", "--allow-legacy", ok=False)
        self.command(MANAGER, "-s", "0.10.0oops", ok=False)

    def test_legacy(self):
        self.manifest.write_text("0.9.0\n")
        self.assertIn("no self-hosted", self.command(MANAGER, "-u", ok=False).stderr)
        self.assertFalse(self.current.is_symlink())
        self.manifest.write_text("0.9.0 self-hosted\n0.9.0\n")
        self.command(MANAGER, "-u", ok=False)
        self.manifest.write_text("0.9.0 other\n")
        self.command(MANAGER, "-u", ok=False)

    def test_fresh_legacy_only(self):
        self.manifest.write_text("0.9.0\n")
        (self.home / ".prismup").rename(self.home / "saved")
        self.assertIn("--allow-legacy", self.command(MANAGER, ok=False).stderr)
        self.assertFalse(self.current.is_symlink())
        self.assertIn("legacy Rust", self.command(MANAGER, "--versions-list").stdout)

    def test_upgrade(self):
        self.command(MANAGER, "-s", "0.9.0", "--allow-legacy")
        self.manifest.write_text("0.9.0\n0.11.0\n")
        self.command(MANAGER, "--upgrade", ok=False)
        self.assertEqual(self.current.resolve().parent.name, "0.9.0")
        self.manifest.write_text("0.10.0 self-hosted\n0.11.0\n0.9.0 self-hosted\n")
        self.command(MANAGER, "--upgrade")
        self.assertEqual(self.current.resolve().parent.name, "0.10.0")
        self.command(MANAGER, "--set-version", "0.11.0", ok=False)
        self.assertEqual(self.current.resolve().parent.name, "0.10.0")

    def shell_tools(self):
        (self.home / "published").symlink_to(self.manifest)
        for cmd, body in {
            "curl": """while [ "$1" != -o ]; do shift; done
if [ "$2" = /dev/null ]; then test -f "$HOME/${3##*/}"; exit; fi
case "$3" in
  */versions.txt) cp "$HOME/published" "$2" ;;
  *) cp "$HOME/${3##*/}" "$2" ;;
esac""",
            "uname": 'case "$1" in -s) echo Darwin ;; -m) echo arm64 ;; esac',
            "nix": 'echo "$@" > "$HOME/selected"',
            "prism": 'echo "prism test"',
        }.items():
            path = self.home / cmd
            path.write_text("#!/bin/sh\nset -eu\n" + body + "\n")
            path.chmod(0o755)

    def test_manager_copy_failure(self):
        self.shell_tools()
        self.env["PRISM_NO_NIX"] = "1"
        self.package("prismup", "0.10.0", MANAGER)
        installed = self.current.with_name("prismup")
        installed.parent.mkdir(parents=True, exist_ok=True)
        installed.write_text("previous")
        copy = self.home / "cp"
        copy.write_text("""#!/bin/sh
case "$1" in
  */prismup) echo partial > "$2"; exit 1 ;;
  *) exec /bin/cp "$@" ;;
esac
""")
        copy.chmod(0o755)
        failure = self.command("sh", INSTALLER, ok=False)
        self.assertIn("cannot install prismup", failure.stderr)
        self.assertEqual(installed.read_text(), "previous")
        self.assertEqual(list(installed.parent.glob(".prismup.*")), [])

    def test_manager_bootstrap(self):
        self.shell_tools()
        self.env["PRISM_NO_NIX"] = "1"
        published = self.home / "published"
        published.unlink()
        published.write_text(self.manifest.read_text())
        self.manifest.write_text("0.9.0\n")
        self.package("prismup", "0.10.0", MANAGER)
        self.command("sh", INSTALLER)
        self.assertIn("0.10.0", self.command(self.current).stdout)
        self.assertEqual(published.read_text(), self.manifest.read_text())
        self.assertIn("legacy Rust", self.command(self.current.with_name("prismup"), "-l").stdout)

    def package(self, name, version, tool):
        pkg = f"{name}-{version}-aarch64-apple-darwin"
        archive = self.home / f"{pkg}.tar.gz"
        with tarfile.open(archive, "w:gz") as tar:
            tar.add(tool, arcname=f"{pkg}/{name}")
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        (self.home / "SHA256SUMS").write_text(f"{digest}  {archive.name}\n")

    def test_direct(self):
        self.shell_tools()
        dest = self.home / "bin"
        self.env["PRISM_INSTALL_DIR"] = str(dest)
        target = dest / "prism"
        for version in ("0.10.0", "0.9.0"):
            tool = self.home / ".prismup/prism" / version / "prism"
            self.package("prism", version, tool)
            if version == "0.10.0":
                self.command("sh", INSTALLER)
            else:
                self.command("sh", INSTALLER, version, ok=False)
                self.assertIn("0.10.0", self.command(target).stdout)
                result = self.command("sh", INSTALLER, version, "--allow-legacy")
                self.assertIn("warning:", result.stderr)
            self.assertIn(version, self.command(target).stdout)

    def test_installer(self):
        self.shell_tools()
        self.manifest.write_text("0.10.0 self-hosted\n0.8.0 self-hosted\n0.9.0\n")
        self.command("sh", INSTALLER, "--allow-legacy", ok=False)
        selected = self.home / "selected"
        self.command("sh", INSTALLER, "v", ok=False)
        self.command("sh", INSTALLER, "0.9.0", ok=False)
        self.assertFalse(selected.exists())
        self.command("sh", INSTALLER)
        self.assertIn("/v0.10.0", selected.read_text())
        self.manifest.write_text("0.9.0\n")
        self.command("sh", INSTALLER, ok=False)
        result = self.command("sh", INSTALLER, "--allow-legacy", "0.9.0")
        self.assertIn("warning:", result.stderr)
        self.assertIn("/v0.9.0", selected.read_text())


if __name__ == "__main__":
    unittest.main()
