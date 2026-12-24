"""Exercise independent processes against disposable workshop boards."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import board_cluster
else:
    import board_cluster


class ClusterTest(unittest.TestCase):
    def test_file_presence_and_fresh_session_are_separate(self):
        s = dict(checked_unix_s=100, ready=False, gguf_sha256='present', phase='unavailable')
        with patch.object(board_cluster.time, 'time', return_value=101):
            self.assertIn('public session unavailable', board_cluster.describe('model', s))
            s['phase'] = 'ready'
            self.assertIn('inconsistent', board_cluster.describe('model', s))
            s['ready'] = True
            self.assertIn('public session ready', board_cluster.describe('model', s))
        with patch.object(board_cluster.time, 'time', return_value=180):
            self.assertIn('public session stale', board_cluster.describe('model', s))

    def test_partial_outage_keeps_other_rows(self):
        def sample(name):
            if name == 'pool':
                return dict(network='solana-devnet', min_security_tier='Everyday80', leaf_count=10,
                            spine_tip_height=2, dark_cow_resting_orders=0)
            raise subprocess.TimeoutExpired('probe', 1)

        with patch.object(board_cluster, 'sample', side_effect=sample):
            report = board_cluster.report()
        self.assertIn('Everyday80', report)
        self.assertIn('persvati   unknown', report)
        self.assertNotIn('0.00', report)


class BoardTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.env = dict(os.environ, DWW_BOARD_DIR=folder.name)

    def call(self, *args):
        return subprocess.run([Path(__file__).with_name("board"), *args], env=self.env,
                              text=True, capture_output=True, timeout=15)

    def ok(self, *args):
        p = self.call(*args)
        self.assertEqual(p.returncode, 0, p.stderr)
        return p.stdout.strip()

    def test_four_windows(self):
        lanes = ['proof', 'host', 'market', 'service']
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(lambda x: self.ok('start', x, 'goal', 'next'), lanes))
            ids = list(pool.map(lambda x: self.ok('post', x, 'all', 'news'), lanes))
        self.assertEqual(len(set(ids)), 4)
        self.assertEqual(self.ok('inbox', 'host').count('news'), 3)
        self.ok('ack', 'host', ids[0])
        self.assertEqual(self.ok('inbox', 'host').count('news'), 2)
        self.assertEqual(self.ok('inbox', 'market').count('news'), 3)
        q = self.ok('ask', 'proof', 'host', 'which weights?')
        self.assertIn('which weights?', self.ok('inbox', 'host'))
        self.assertIn('which weights?', self.ok())
        self.assertNotEqual(self.call('ack', 'host', q).returncode, 0)
        self.assertNotEqual(self.call('reply', 'service', q, 'no').returncode, 0)
        self.ok('reply', 'host', q, 'all 512')
        self.assertNotIn('which weights?', self.ok())
        self.assertIn('all 512', self.ok('inbox', 'proof'))
        self.assertNotEqual(self.call('reply', 'host', q, 'twice').returncode, 0)
        self.assertIn('which weights?', self.ok('history', 'proof'))

    def test_a_lane_silent_for_a_day_is_not_shown_as_working(self):
        self.ok('start', 'old', 'goal of old', 'next')
        self.ok('start', 'finished', 'goal of finished', 'next')
        self.ok('update', 'finished', '2', 'done', 'shipped')
        with sqlite3.connect(next(Path(self.env['DWW_BOARD_DIR']).glob('*.sqlite*'))) as db:
            db.execute('UPDATE event SET stamp=stamp-3*86400')
        self.ok('start', 'new', 'goal of new', 'next')
        show = self.ok('show')
        self.assertIn('new   WORKING', show)
        self.assertNotIn('old   WORKING', show)
        self.assertIn('old #1 (3d)', show.split('SILENT FOR A DAY')[1].split('DONE BEFORE')[0])
        self.assertIn('finished #3 (3d)', show.split('DONE BEFORE')[1])
        # It can still go on from its last revision.
        self.ok('update', 'old', '1', 'working', 'back')
        self.assertIn('old   WORKING', self.ok('show'))

    def test_stale_resume(self):
        self.ok('start', 'proof', 'first', 'measure')
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(lambda x: self.call('update', 'proof', '1', 'working', x),
                                    ['one', 'two']))
        self.assertEqual(sorted(p.returncode for p in results), [0, 1])
        self.assertNotEqual(self.call('start', 'proof', 'second', 'run').returncode, 0)
        self.ok('update', 'proof', '2', 'done', 'passed')
        self.ok('start', 'proof', 'second', 'new work')
        self.assertIn('first', self.ok('history', 'proof'))
        self.assertNotIn('first', self.ok())


if __name__ == '__main__':
    unittest.main()
