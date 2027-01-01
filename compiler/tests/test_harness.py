"""Test the host boundary independently of either compiler."""
from contextlib import redirect_stdout
import io
import os
import subprocess
import unittest
from unittest.mock import patch

from harness import clean_env, replace_once, run, scenarios


class Harness(unittest.TestCase):
    def test_environment(self):
        with patch.dict(os.environ, {"PRISM_HOME": "stale", "PATH": "/bin"}, clear=True):
            self.assertEqual(clean_env(PRISM_TEST="1"), {"PATH": "/bin", "PRISM_TEST": "1"})

    def test_status(self):
        def shell(script, **options):
            return run(["/bin/sh", "-c", script], cwd=".", env=clean_env(), **options)

        self.assertEqual(shell("cat; exit 2", input="hi", text=True, expect=(1, 2)).stdout, "hi")
        with self.assertRaisesRegex(AssertionError, "diagnostic"):
            shell("echo diagnostic >&2; exit 1")
        with self.assertRaisesRegex(AssertionError, "exited -"):
            shell("kill -TERM $$", expect=range(1, 256))
        with self.assertRaises(subprocess.TimeoutExpired):
            shell("sleep 20 & wait", timeout=0.2)

    def test_isolation_after_failure(self):
        def first(root):
            (root / "state").touch()
            raise AssertionError("bad edit")

        def second(root):
            self.assertFalse((root / "state").exists())
            ran.append(root)

        ran = []
        cases = {"first": first, "second": second}
        with self.assertRaises(ValueError):
            scenarios(cases, ["absent"])
        with redirect_stdout(io.StringIO()), self.assertRaisesRegex(AssertionError, "1 failures, 0 errors"):
            scenarios(cases)
        self.assertEqual(len(ran), 1)
        self.assertFalse(ran[0].exists())

    def test_edits(self):
        self.assertEqual(replace_once("ab", "b", "c"), "ac")
        for old, new in [("b", "c"), ("a", "c"), ("aa", "aa")]:
            with self.assertRaises(AssertionError):
                replace_once("aa", old, new)
