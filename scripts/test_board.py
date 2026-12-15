"""Exercise independent processes against disposable workshop boards."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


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
