"""Check profile accounting on synthetic runtime logs."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from tempfile import TemporaryDirectory
import unittest

from native_profile import PHASES, parse, replay


class AttributionTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.log = Path(tmp.name) / 'log'
        self.lines = [f'phase {i} 123 45 0 0 0 0 1' for i in range(len(PHASES))]
        self.lines[1] = 'phase 1 123 45 72 1 3 2 1'
        self.lines += ['site 1 1020 1 32 32', 'site 1 1030 1 40 40 1040 1050',
                       'prism: 1 cells allocated', 'prism: 72 cell bytes allocated',
                       'prism: 3 rc increments', 'prism: 2 rc decrements', 'prism: 0 cells leaked']

    def read(self):
        self.log.write_text('\n'.join(self.lines) + '\n')
        return parse(self.log, lambda pc: 'sym+' + pc)

    def test_raw_and_managed_requests(self):
        phases, sites = self.read()
        self.assertEqual(sum(s['requests'] for s in sites), 2)
        self.assertEqual(phases[PHASES[1]]['cells'], 1)
        self.assertEqual(sites[-1]['example'], ['sym+1040', 'sym+1050'])

    def test_wrong_phase(self):
        self.lines[len(PHASES)] = 'site 0 1020 1 32 32'
        with self.assertRaisesRegex(ValueError, 'unaccounted allocations'):
            self.read()

    def test_missing_marker(self):
        del self.lines[2]
        with self.assertRaisesRegex(ValueError, 'missing markers'):
            self.read()

    def test_rc_total(self):
        self.lines[-2] = 'prism: 3 rc decrements'
        with self.assertRaisesRegex(ValueError, 'inconsistent rc_dec'):
            self.read()

    def test_replays_use_identical_paths_and_keep_separate_logs(self):
        root = self.log.parent
        tree = root / 'tree'
        for folder in ('src', 'vendor'):
            (tree / folder).mkdir(parents=True)
        for name in ('prism.pr', 'prism.lock'):
            (tree / name).touch()
        for name in ('timing', 'allocations'):
            tool = root / name
            tool.write_text('#!/bin/sh\necho "$PWD $PRISM_FRONTEND" >compiler\necho "$0" >&2\n')
            tool.chmod(0o755)
        with redirect_stdout(StringIO()):
            clean = replay(root, tree, root, 'cc', 'clean1')
            sites = replay(root, tree, root, 'cc', 'sites')
        self.assertEqual(clean, sites)
        self.assertIn('timing', (root / 'clean1/log').read_text())
        self.assertIn('allocations', (root / 'sites/log').read_text())


if __name__ == '__main__':
    unittest.main()
