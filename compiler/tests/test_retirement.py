from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent / "differential"))
import retirement as cli


class Comparison(unittest.TestCase):
    def test_command_groups(self):
        self.assertEqual(cli.plan("patch apply")[0], "semantic graph")
        self.assertEqual(cli.plan("pkg check-world")[0], "packages")
        self.assertEqual(cli.plan("")[0], "unclassified")
        self.assertEqual(cli.plan("unseen")[0], "unclassified")

    def test_require_output(self):
        record = dict(command=cli.observation(subprocess.CompletedProcess([], 0, b"", b""),
                                              Path("/tmp/sample")), artifact=False)
        for label in ("known-code", "formatted"):
            self.assertFalse(cli.meaningful(label, record))

    def test_core_observation_checks_dataflow(self):
        raw = b"fn main() = return 42 to t@1 print t@1 to t@2 print_nl"
        self.assertEqual(cli.core_observation(raw), 42)
        self.assertIsNone(cli.core_observation(raw.replace(b"print t@1", b"print t@9")))
        self.assertIsNone(cli.core_observation(raw + b" print_nl"))
        self.assertIsNone(cli.core_observation(b'{"schema":"prism.typed-core/1","functions":[]}'))

    def test_missing_sidecar_or_changed_input(self):
        ok = cli.observation(subprocess.CompletedProcess([], 0, b"", b""), Path("/tmp"))
        run = cli.observation(subprocess.CompletedProcess([], 0, b"42\n", b""), Path("/tmp"))
        witness = dict(command=ok, artifact=True, run=run, sidecar=True,
                       verified=True, detects_change=True, inputs_intact=True, build_output="out")
        self.assertEqual(cli.behavioral_verdict("executable", witness, witness), "passed")
        for key in ("verified", "sidecar", "detects_change", "inputs_intact"):
            other = {**witness, key: False}
            self.assertEqual(cli.behavioral_verdict("executable", witness, other), "failed")

    def test_wrong_refusal(self):
        def error(code):
            p = subprocess.CompletedProcess([], 1, b"", f"error[{code}]".encode())
            return dict(command=cli.observation(p, Path("/tmp")), artifact=False)
        self.assertEqual(cli.behavioral_verdict("invalid", error("E1022"), error("E9996")), "different")

    def test_config_error_must_describe_the_user_entry(self):
        p = subprocess.CompletedProcess([], 1, b"", b"invalid configuration")
        status = dict(code="ConfigProfileError", message="invalid return type")
        record = dict(command=cli.observation(p, Path("/tmp")), artifact=False, config=status)
        leaked = dict(record, config=dict(status, message="/tmp/cache/lib/std/Wire.pr:894"))
        self.assertEqual(cli.behavioral_verdict("invalid", record, leaked), "different")

    def test_option_contract(self):
        self.assertEqual(cli.options("  -o, --out <FILE>  Set output\n"),
                         {"--out": "-o, --out <FILE>  Set output"})

    def test_reject_crash_or_stale_output(self):
        record = dict(command=dict(status=-11, stderr="signal"), artifact=False)
        self.assertFalse(cli.meaningful("invalid", record))
        record["command"]["status"] = 1
        self.assertTrue(cli.meaningful("invalid", record))
        record["artifact"] = True
        self.assertFalse(cli.meaningful("invalid", record))

    def test_require_execution(self):
        record = dict(command=dict(status=0), artifact=True)
        self.assertFalse(cli.meaningful("executable", record))
        record["run"] = cli.observation(subprocess.CompletedProcess([], 0, b"42\n", b""),
                                        Path("/tmp/sample"))
        self.assertTrue(cli.meaningful("executable", record))
        record["run"]["status"] = 1
        self.assertFalse(cli.meaningful("executable", record))


if __name__ == "__main__":
    unittest.main()
