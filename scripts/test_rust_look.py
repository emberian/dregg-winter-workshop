# SPDX-License-Identifier: AGPL-3.0-or-later
"""Exercise the LSP overlay protocol and the candidate stop condition without a build."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

import change
import rust_look as look
import rust_look_pool as pool


class Fake:
    def __init__(self, root):
        self.root, self.diagnostics, self.open = root, {}, {}
        self.deadline = time.monotonic() + 30
        self.cancel = False

    def notify(self, method, params):
        doc = params['textDocument']
        f = look.relative(doc['uri'])
        if method.endswith('didOpen'):
            assert f not in self.open
            self.open[f] = doc['text']
        elif method.endswith('didChange'):
            self.open[f] = params['contentChanges'][0]['text']
        elif method.endswith('didClose'):
            assert self.open.pop(f) == (self.root / f).read_text()
        else:
            raise AssertionError(method)

    def call(self, method, params):
        f = look.relative(params['textDocument']['uri'])
        pos = {'line': 0, 'character': 3}
        loc = {'start': pos, 'end': pos}
        if method.endswith('documentSymbol'):
            return [{'range': loc, 'selectionRange': loc, 'kind': 12}]
        if method.endswith('references'):
            assert self.open['lib.rs'] == 'fn a() {}'
            return [{'uri': look.uri('user.rs')}, {'uri': 'file:///outside.rs'}]
        if method.endswith('diagnostic'):
            assert f in self.open
            old = {'code': 'E0609', 'message': 'old', 'severity': 1, 'range': loc}
            items = [old]
            if self.open['lib.rs'].strip() == 'fn b() {}':
                if self.cancel:
                    raise TimeoutError()
                if f == 'user.rs':
                    items.append(dict(old, code='syntax-error', message='new'))
            return {'items': items}
        raise AssertionError(method)


class QuickLook(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=Path.cwd())
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'lib.rs').write_text('fn a() {}')
        (self.root / 'user.rs').write_text('a()')
        self.ra = Fake(self.root)

    def test_users_are_found_before_edit_and_only_new_errors_survive(self):
        result = look.query(self.ra, {'changes': {'lib.rs': 'fn b() {}'}})
        self.assertEqual(result['users'], ['user.rs'])
        self.assertEqual(result['errors'], [('user.rs', 'syntax-error', 'new', 1, 4)])
        self.assertEqual(self.ra.open, {})
        self.assertEqual((self.root / 'lib.rs').read_text(), 'fn a() {}')

    def test_parent_already_has_the_error_on_a_reformatted_line(self):
        req = {'changes': {'lib.rs': 'fn b() {}'}, 'parent': {'lib.rs': 'fn b() {} '}}
        self.assertEqual(look.query(self.ra, req)['errors'], [])
        self.assertEqual(self.ra.open, {})

    def test_restore_on_cancel_and_next_lane(self):
        self.ra.cancel = True
        with self.assertRaises(TimeoutError):
            look.query(self.ra, {'changes': {'lib.rs': 'fn b() {}'}})
        self.assertEqual(self.ra.open, {})
        result = look.query(self.ra, {'changes': {'lib.rs': 'fn c() {}'}})
        self.assertEqual(result['errors'], [])

    def test_unsupported_changes_refused_before_open(self):
        for name, text in [('absent.rs', ''), ('Cargo.toml', ''), ('lib.rs', None),
                           ('lib.rs', 'pub mod\n foo;'), ('../lib.rs', ''), ('build.rs', '')]:
            with self.assertRaisesRegex(ValueError, name):
                look.query(self.ra, {'changes': {name: text}})
            self.assertEqual(self.ra.open, {})

    def test_rename_uses_utf16_and_is_preview_only(self):
        src = '/*😀*/abc\n'
        edit = {'changes': {look.uri('lib.rs'): [{'range': {'start': {'line': 0, 'character': 6},
                'end': {'line': 0, 'character': 9}}, 'newText': 'other'}]}}
        result = look.preview(self.ra, {'lib.rs': src}, edit)
        self.assertIn('+/*😀*/other\n', result['patch'])
        self.assertEqual((self.root / 'lib.rs').read_text(), 'fn a() {}')

    def test_filter_and_offsets(self):
        known = ('syntax-error', 'old', 12, 1)
        bad = ('E0308', "expected u8, found &'static str", 3, 8)
        noise = [('E0004', 'missing match arm', 1, 2), ('E0599', 'no method', 1, 2), ('E0308', 'expected &Path, found Option<&Path>', 4, 4)]
        self.assertEqual(list(look.delta([known], [(*known[:2], 30, 1), bad, *noise])), [bad])

    def test_only_complete_red_blocks(self):
        for rc, stdout, stop in [(1, 'file.rs:1:2: syntax-error missing semicolon\nlook: this cannot compile\n', True),
                                 (1, 'interrupted', False), (0, 'nothing found', False), (2, 'skipped', False)]:
            with patch.object(change.subprocess, 'run', return_value=subprocess.CompletedProcess([], rc, stdout, '')) as run:
                self.assertEqual(change.quick_look('rev', {'lib.rs'}, self.root), stop)
                self.assertEqual(run.call_args.args[0], ['lb', 'look', '--candidate', 'rev'])
        with patch.object(change.subprocess, 'run', side_effect=FileNotFoundError):
            self.assertFalse(change.quick_look('rev', {'lib.rs'}, self.root))

    def test_stalled_shutdown_leaves_snapshot_for_service_restart(self):
        ra = pool.Analyzer(self.root)
        ra.process = Mock()
        ra.process.wait.side_effect = subprocess.TimeoutExpired('rust-analyzer', 5)
        with patch.object(ra, 'call'), patch.object(ra, 'notify'), patch.object(pool, 'remove') as remove:
            with self.assertRaises(subprocess.TimeoutExpired):
                ra.close()
            remove.assert_not_called()
            ra.process.terminate.assert_not_called()

    def test_candidate_does_not_read_working_copy(self):
        rev = '0' * 40
        args = argparse.Namespace(candidate=rev)
        with patch('change_plan.git', side_effect=[b'lib.rs\0README.md\0', b'', b'fn exact() {}', b'', b'fn parent() {}']):
            self.assertEqual(look.question(args, self.root),
                             {'changes': {'lib.rs': 'fn exact() {}'}, 'parent': {'lib.rs': 'fn parent() {}'}})
        with patch('change_plan.git', side_effect=[b'gone.rs\0new.rs\0', b'gone.rs\0', b'', b'new.rs\0']):
            with self.assertRaisesRegex(ValueError, 'new.rs: new file, gone.rs: deletion'):
                look.question(args, self.root)


if __name__ == '__main__':
    unittest.main()
