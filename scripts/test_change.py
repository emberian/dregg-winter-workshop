# SPDX-License-Identifier: AGPL-3.0-or-later
"""Focused regressions for check.py change. No network, compiler or shared index."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import change as c
from change_plan import GATES, ARTS, Job, Tree, check_lock_alone, git, plan, retry_jobs


class Verdict(unittest.TestCase):
    def test_truncated_or_infra_is_no_answer(self):
        for rc, text in [(0, 'test t ... ok'), (1, 'check: oom in 10 s\ncheck: END red exit 1'),
                         (1, 'no test ran: missing\ncheck: END red exit 1'),
                         (101, 'error: could not compile a\nsignal: 9, SIGKILL\ncheck: END red exit 101'),
                         (0, 'check: green in 1 s\ncheck: END green exit 0')]:
            self.assertEqual(c.result(rc, text, 'desk', ['m::works'])[0], 2)

    def test_generation_failure_is_no_answer_even_with_compiler_errors(self):
        log = 'error: Tool.lean:3:2: unknown constant\nemission unavailable: generation failed. Cargo did not run.'
        self.assertEqual(c.result(2, log + '\ncheck: END red exit 2', 'desk')[0], 2)
        self.assertEqual(c.result(2, 'change: candidate ready\n' + log + '\nlb: END 2', 'lb')[0], 2)

    def test_a_row_alone_may_test_what_main_has(self):
        log = 'check: NOTHING WAS COMPILED: none of your files\ntest m::a ... ok\ntest result: ok. 1 passed;\ncheck: END green exit 0'
        self.assertEqual(c.result(0, log, 'desk', ['m::a'], True)[0], 0)
        self.assertEqual(c.result(0, log, 'desk', ['m::b'], True)[0], 2)
        self.assertEqual(c.result(0, log, 'desk', ['m::a'])[0], 2)
        self.assertEqual(c.result(0, log, 'desk', (), True)[0], 2)

    def test_real_failure_has_location(self):
        log = 'warning: old\n  --> stale.rs:1:1\nerror[E0308]: mismatch\n --> src/lib.rs:17:9\ncheck: END red exit 101'
        rc, text = c.result(101, log, 'desk')
        self.assertEqual(rc, 1)
        self.assertIn('src/lib.rs:17', text)
        rc, text = c.result(1, 'change: candidate ready\nerror: Mod.lean:13:4: unknown name\nlb: END 1', 'lb')
        self.assertEqual(rc, 1)
        self.assertIn('Mod.lean:13', text)

    def test_each_test_has_to_pass(self):
        log = 'test m::a ... ok\ncheck: END green exit 0'
        self.assertEqual(c.result(0, log, 'desk', ['m::a'])[0], 0)
        self.assertEqual(c.result(0, log, 'desk', ['m::a', 'm::b'])[0], 2)

    def test_bare_names_and_env_gates(self):
        a = Job('lb', ('cargo', 'test', '--locked', '-p', 'pkg', '--lib', '--', 'top', 'm::two', '--exact'))
        log = 'change: candidate ready\nchange: run cargo test\ntest m::two ... ok\nlb: END 0'
        self.assertEqual(c.expected(a), ('top', 'm::two'))
        self.assertEqual(c.result(0, log, 'lb', c.expected(a)), (2, 'missing passing test top'))
        b = Job('desk', ('test', 'pkg', 'lib', 'top', '--', '--exact'))
        self.assertEqual(c.expected(b), ('top',))

    def test_shell_syntax_is_red(self):
        rc, text = c.result(1, 'change: candidate ready\nrun.sh: line 2: syntax error near unexpected token\nlb: END 1', 'lb')
        self.assertEqual(rc, 1)
        self.assertIn('run.sh:2', text)

    def test_registry_neighbors(self):
        rows = b'a\nb\nc\n'.splitlines(True)
        self.assertEqual(c.registry(GATES, rows, [*rows, b'x\n'], [*rows, b'y\n']), b'a\nb\nc\ny\nx\n')
        self.assertEqual(c.registry(GATES, rows, [b'x\n', *rows[1:]], [rows[0], b'y\n', rows[2]]), b'x\ny\nc\n')
        with self.assertRaises(ValueError):
            c.registry(GATES, rows, [b'x\n'], [b'y\n'])
        with self.assertRaises(ValueError):
            c.registry(ARTS, [], [b'x\tfirst\n'], [b'x\tsecond\n'])


class Candidate(unittest.TestCase):
    def setUp(self):
        root = Path.cwd()
        tmp = tempfile.TemporaryDirectory(dir=root)
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, root)
        os.chdir(tmp.name)
        env = patch.dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1')
        env.start()
        self.addCleanup(env.stop)
        for key in ('GIT_DIR', 'GIT_INDEX_FILE', 'GIT_WORK_TREE'):
            os.environ.pop(key, None)
        git('init', '-q', '-b', 'main')
        git('config', 'user.name', 'Local fixture')
        git('config', 'user.email', 'fixture@example.invalid')
        self.scratch = Path.cwd() / 'scratch'
        self.scratch.mkdir()
        self.message = self.scratch / 'message'
        self.message.write_text('example\n')
        self.write('README.md', 'base\n')
        self.write(GATES, '# unchanged\n')
        git('add', '--', 'README.md', GATES)
        git('commit', '-qm', 'base')
        self.base = git('rev-parse', 'HEAD').decode().strip()

    def write(self, path, s):
        f = Path(path)
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(s)
        return c.read(f)

    def make(self, files, parent=None):
        return c.candidate(self.scratch, parent or self.base, Tree(self.base),
                           {f: self.write(f, s) for f, s in files.items()}, self.message)

    def test_list_split_is_not_a_thousand_new_jobs(self):
        g = 'pay\tpkg\tlib\t-\tok\tlight\t-\t-\n'
        a = 'feed\tcmd\t.\twrite\t-\tgen.bin\t1\t-\n'
        old, _ = self.make({GATES: '# original\n' + g * 2, ARTS: a})
        files = {GATES: '# original\n', ARTS: '', 'scripts/gates.d/pay.tsv': g * 2,
                 'scripts/artifacts.d/feed.tsv': a}
        split = c.candidate(self.scratch, old.commit, old,
                            {f: self.write(f, s) for f, s in files.items()}, self.message)[0]
        jobs, _ = plan(split, old.commit, set(files))
        self.assertEqual(jobs, [Job('lb', ('scripts/check-artifacts', split.commit))])
        self.assertEqual(c.outputs(split.commit), {'gen.bin': 'feed'})

    def test_two_lanes_can_register_at_once(self):
        def rows(name):
            return {f'scripts/gates.d/{name}.tsv': f'{name}\tpkg\tlib\t-\t{name}\tlight\t-\t--exact\n',
                    f'scripts/artifacts.d/{name}.tsv': f'{name}\tcmd\t.\twrite\t-\t{name}.bin\t1\t-\n'}
        first, _ = self.make(rows('first'))
        second, changed = self.make(rows('second'), first.commit)
        self.assertEqual(changed, set(rows('second')))
        # Planning is about the candidate, even if an unrelated checkout disagrees.
        self.write('scripts/artifacts.d/second.tsv', 'broken\n')
        self.assertEqual(c.outputs(second.commit), {'first.bin': 'first', 'second.bin': 'second'})
        jobs, _ = plan(second, first.commit, changed)
        self.assertEqual(jobs[0].args, ('scripts/emit-all', 'second'))
        self.assertTrue(any('second' in j.args and '--exact' in j.args for j in jobs))
        self.assertFalse(any('first' in j.args for j in jobs))
        crate = [Job('lb', ('cargo', 'check', '--locked', '-p', 'pkg', '--lib'))]
        self.assertEqual(retry_jobs(crate, crate, first, second), crate)

    def test_fragments_extend_legacy_not_replace_it(self):
        import registries as r
        head = 'name\tkind\tdir\ttarget\targs\toutputs\tcap\tafter\n'
        a = 'a\tcmd\t.\twrite\t-\tgen/a\t1\t-\n'
        b = 'b\tcmd\t.\twrite\t-\tgen/b\t1\t-\n'
        c1 = 'c\tcmd\t.\twrite\t-\tgen/c/\t1\t-\n'
        old, _ = self.make({ARTS: head + c1, 'scripts/artifacts.d/z.tsv': b,
                            'scripts/artifacts.d/a.tsv': a.rstrip('\n')})
        self.assertEqual(r.at('.', old.commit, ARTS), head + a + b + c1)
        self.assertEqual(r.workspace('.', ARTS), head + a + b + c1)
        f = Path('.git/info/exclude')
        f.write_text('personal\n')
        r.sync_ignores('.', head + a + b + c1)
        self.assertEqual(git('check-ignore', 'gen/a', 'gen/b', 'gen/c/value', 'gen/source', 'personal'),
                         b'gen/a\ngen/b\ngen/c/value\npersonal\n')
        r.sync_ignores('.', head + a)
        self.assertEqual(git('check-ignore', 'gen/a', 'gen/b', 'gen/c/value', 'personal'), b'gen/a\npersonal\n')
        with self.assertRaises(ValueError):
            r.sync_ignores('.', a.replace('gen/a', 'gen/*'))

    def test_in_flight_insert_survives_the_split_and_expires_only_for_writers(self):
        import registries as r
        from split_registries import split
        first = 'one\tpkg\tlib\t-\tfirst\tlight\t-\t-\n'
        second = 'two\tpkg\tlib\t-\tsecond\tlight\t-\t-\n'
        mine = 'mine\tpkg\tlib\t-\tmiddle\tlight\t-\t-\n'
        original = '# about this list\n' + first + second + first
        old, _ = self.make({GATES: original})
        inserted = original.replace(second, mine + second)
        self.assertEqual(r.additions(original, inserted), mine)
        with self.assertRaisesRegex(ValueError, 'changed or disappeared'):
            r.additions(original, first)
        files = split(original, GATES, '2099-01-01T00:00:00+00:00')
        self.assertEqual(r.combine(files, GATES), original)
        migrated, _ = c.candidate(self.scratch, old.commit, old,
            {p: self.write(p, s) for p, s in files.items()}, self.message)
        landed, paths = c.candidate(self.scratch, migrated.commit, old, {GATES: self.write(GATES, inserted)}, self.message)
        self.assertEqual(paths, {GATES})
        self.assertEqual(r.at('.', landed.commit, GATES), original + mine)
        jobs, _ = plan(landed, migrated.commit, paths)
        self.assertTrue(any('middle' in j.args for j in jobs))
        self.assertFalse(any('first' in j.args for j in jobs))
        files[GATES] = files[GATES].replace('2099-', '2001-') + mine
        expired, _ = c.candidate(self.scratch, old.commit, old,
            {p: self.write(p, s) for p, s in files.items()}, self.message)
        with self.assertRaisesRegex(ValueError, 'split_registries'):
            c.candidate(self.scratch, expired.commit, old, {GATES: self.write(GATES, inserted)}, self.message)
        self.assertEqual(r.at('.', expired.commit, GATES), original + mine)

    def test_old_artifact_and_middle_ignore_insert_cross_the_same_cutover(self):
        import registries as r
        from split_registries import split
        def job(name):
            return f'{name}\tcmd\t.\twrite\t-\tapp/{name}\t1\t-\n'
        original = job('a') + job('b')
        before, _ = self.make({ARTS: original, '.gitignore': '/app/a\n/app/b\n'})
        moved = split(original, ARTS, '2099-01-01T00:00:00+00:00')
        moved.update({'.gitignore': '# other rules\n', 'app/.gitignore': '/a\n/b\n'})
        now, _ = c.candidate(self.scratch, before.commit, before,
            {p: self.write(p, s) for p, s in moved.items()}, self.message)
        edits = {ARTS: self.write(ARTS, job('a') + job('c') + job('b')),
                 '.gitignore': self.write('.gitignore', '/app/a\n/app/c\n/app/b\n')}
        tree, paths = c.candidate(self.scratch, now.commit, before, edits, self.message)
        self.assertEqual(paths, {ARTS})
        self.assertEqual(r.at('.', tree.commit, ARTS), original + job('c'))
        jobs, _ = plan(tree, now.commit, paths)
        self.assertIn(Job('lb', ('scripts/emit-all', 'c')), jobs)
        root_job = job('c').replace('app/c', 'dist.tar')
        edits[ARTS] = self.write(ARTS, original + root_job)
        edits['.gitignore'] = self.write('.gitignore', '/app/a\n/dist.tar\n/app/b\n')
        root, paths = c.candidate(self.scratch, now.commit, before, edits, self.message)
        self.assertEqual(paths, {ARTS})
        r.sync_ignores('.', r.at('.', root.commit, ARTS))
        self.assertEqual(git('check-ignore', '--no-index', 'dist.tar'), b'dist.tar\n')
        # A change outside these declarations keeps the ordinary merge rules.
        edits['.gitignore'] = self.write('.gitignore', '/app/a\n/app/source\n/app/b\n')
        with self.assertRaisesRegex(ValueError, 'both edits touch'):
            c.candidate(self.scratch, now.commit, before, edits, self.message)

    def test_cutover_keeps_root_products_and_moves_only_anchored_rules(self):
        from split_registries import cutover, split
        gate = 'one\tpkg\tlib\t-\tfirst\tlight\t-\t-\n'
        row = 'a\tcmd\t.\tmake\t-\tapp/value target/blob root.txt\t1\t-\n'
        review = '# reviewed-command\ta\t0123456789abcdef01234567\n'
        extra = 'b\tcmd\t.\tmake\t-\tapp/next\t1\t-\n'
        self.assertEqual(split(row + review + extra, ARTS),
            {'scripts/artifacts.d/a.tsv': row + review, 'scripts/artifacts.d/b.tsv': extra})
        tree, _ = self.make({GATES: gate, ARTS: row, 'Cargo.toml': '', 'app/lib.rs': '',
                             '.gitignore': '/app/value\n/target/blob\n/root.txt\n',
                             'app/.gitignore': 'local\n'})
        overlay = cutover(tree.commit)
        self.assertEqual(overlay['.gitignore'], '/target/blob\n/root.txt\n')
        self.assertNotIn('target/.gitignore', overlay)
        self.assertNotIn('root.txt/.gitignore', overlay)
        self.assertTrue(overlay['app/.gitignore'].startswith('local\n'))
        self.assertTrue(overlay['app/.gitignore'].endswith('/value\n'))

    def test_large_blob_batch_reads_after_all_requests_are_ready(self):
        import registries as r
        # More input than a small pipe holds, with a large first reply.
        # Check the transport before spawning Git so a regression fails
        # immediately even on a system where the two writes would block.
        big = '# ' + 'x' * 131072 + '\n'
        self.write(GATES, big)
        part = 'scripts/gates.d/chunk.tsv'
        self.write(part, '# one\n')
        git('add', '--', GATES, part)
        tree = Tree(git('write-tree').decode().strip())
        files = {f'src/{i:04}.rs': tree.files[part] for i in range(1000)}
        files['src/0000.rs'] = tree.files[GATES]
        tree.files.update(files)
        run = subprocess.run
        sizes = []

        def checked(cmd, *args, **kwargs):
            if cmd[-2:] == ['cat-file', '--batch']:
                request = kwargs.get('stdin')
                self.assertIsNotNone(request)
                self.assertEqual(request.tell(), 0)
                sizes.append(len(request.readlines()))
                request.seek(0)
            return run(cmd, *args, **kwargs)

        with patch.object(subprocess, 'run', side_effect=checked):
            texts = tree.texts(reversed(files))
            self.assertEqual(r.at('.', tree.commit, GATES), big + '# one\n')
        self.assertEqual(sizes, [1000, 2])
        self.assertEqual(texts, {f: big if f == 'src/0000.rs' else '# one\n' for f in files})

    def test_truncated_registry_blob_stops_the_reader(self):
        import registries as r
        tree = b'100644 blob abc\tscripts/gates.d/test.tsv\0'
        for reply in (b'', b'abc missing\n', b'abc blob 12\npartial\n', b'abc blob 7\npartial'):
            with patch.object(r.subprocess, 'check_output', side_effect=[tree, reply]):
                with self.assertRaisesRegex(ValueError, 'registry blob'):
                    r.at('.', self.base, GATES)

    def test_workshop_registries_round_trip_exactly(self):
        import registries as r
        from split_registries import split
        root = Path(__file__).resolve().parent.parent
        for key in r.DIRECTORY:
            text = r.workspace(root, key)
            self.assertTrue(text.strip(), key)
            self.assertEqual(r.combine(split(text, key, '2099-01-01T00:00:00+00:00'), key), text)

    def test_private_index_and_conflict(self):
        self.write('neighbor', 'someone else')
        git('add', '--', 'neighbor')
        old = git('write-tree')
        main, _ = self.make({'other': 'keep', GATES: '# unchanged\n# other\n'})
        tree, changed = self.make({GATES: '# unchanged\n# mine\n'}, main.commit)
        self.assertEqual(changed, {GATES})
        self.assertEqual(tree.texts([GATES])[GATES], '# unchanged\n# other\n# mine\n')
        self.assertIn('other', tree.files)
        self.assertNotIn('neighbor', tree.files)
        self.assertEqual(old, git('write-tree'))
        with self.assertRaises(ValueError):
            self.make({'other': 'mine'}, main.commit)

    def test_a_copy_leaves_a_program_executable(self):
        remote = self.scratch / 'origin'
        git('init', '-q', '--bare', str(remote))
        git('remote', 'add', 'origin', str(remote))
        os.chmod('README.md', 0o755)
        git('commit', '-qam', 'a program')
        git('push', '-q', 'origin', 'HEAD:refs/heads/main')
        copy = self.scratch / 'copy'
        copy.write_text('new\n')
        copy.chmod(0o644)
        with patch.object(c, 'check', lambda *a: (0, '')), patch.object(Path, 'home', return_value=self.scratch):
            self.assertEqual(c.main(['land', '--lane', 'fixture', '--as', str(copy), 'README.md', '-m', 'edit']), 0)
        self.assertEqual(git('show', 'origin/main:README.md'), b'new\n')
        self.assertTrue(git('ls-tree', 'origin/main', 'README.md').startswith(b'100755'))

    def test_edits_of_one_file_merge_when_they_do_not_touch(self):
        text = ''.join(f'line {i}\n' for i in range(40))
        old, _ = self.make({'a.rs': text})
        mine, _ = self.make({'a.rs': text.replace('line 3\n', 'line 3\nmine\n')})
        main, _ = self.make({'a.rs': text.replace('line 30\n', 'main\n')})
        near, _ = self.make({'a.rs': text.replace('line 3\n', 'other\n')})
        got = c.merge('a.rs', *(x.files['a.rs'] for x in (old, mine, main)))
        self.assertEqual(git('cat-file', 'blob', got[1]).decode(), text.replace('line 3\n', 'line 3\nmine\n').replace('line 30\n', 'main\n'))
        with self.assertRaisesRegex(ValueError, 'same lines'):
            c.merge('a.rs', *(x.files['a.rs'] for x in (old, mine, near)))
        with self.assertRaisesRegex(ValueError, 'also changed on main'):
            c.merge('a.rs', old.files['a.rs'], None, main.files['a.rs'])

    def test_what_breaks_everybody_is_not_pushed(self):
        good, _ = self.make({'scripts/x.py': 'a = 1\n', 'b.rs': ''})
        bad, _ = self.make({'scripts/x.py': 'a = (\n'})
        answers = {good.commit: 0, bad.commit: 0}
        run = subprocess.run
        def fake(argv, **k):
            return subprocess.CompletedProcess(argv, answers[argv[1]], 'no job writes z', '') if argv[0] == 'scripts/check-artifacts' else run(argv, **k)
        with patch.object(c.subprocess, 'run', fake):
            self.assertIn('scripts/x.py:1', c.breaks_everybody(good.commit, bad, {'scripts/x.py'}))
            self.assertEqual(c.breaks_everybody(good.commit, good, {'scripts/x.py'}), '')
            answers[bad.commit] = 1
            self.assertIn('no job writes z', c.breaks_everybody(good.commit, bad, {'b.rs'}))
            answers[good.commit] = 1
            self.assertEqual(c.breaks_everybody(good.commit, bad, {'b.rs'}), '')

    def test_racing_push_merges_disjoint_rows(self):
        # A real local bare origin moves after the client has checked its candidate.
        remote = self.scratch / 'origin'
        git('init', '-q', '--bare', str(remote))
        git('remote', 'add', 'origin', str(remote))
        git('push', '-q', 'origin', 'main')
        other, _ = self.make({GATES: '# unchanged\n# theirs\n'})
        self.write(GATES, '# unchanged\n# mine\n')
        self.write('neighbor', 'unrelated')
        git('add', '--', 'neighbor')
        staged = git('write-tree')
        checked = []

        def builder(tmp, name, parent, tree, jobs, logs, verified):
            checked.append(tree.commit)
            self.assertIn(Job('lb', ('scripts/check-artifacts', tree.commit)), jobs)
            self.assertEqual(len(jobs), 1)
            if len(checked) == 1:
                git('push', '-q', 'origin', other.commit + ':refs/heads/main')
            return 0, ''

        with patch.object(c, 'check', builder), patch.object(Path, 'home', return_value=self.scratch), patch.dict(os.environ, CHANGE_TESTS='1'):
            self.assertEqual(c.main(['land', '--lane', 'fixture', GATES, '-m', 'register']), 0)
        self.assertEqual(len(checked), 2)
        self.assertEqual(git('rev-parse', 'origin/main').decode().strip(), checked[1])
        self.assertEqual(git('show', 'origin/main:' + GATES), b'# unchanged\n# theirs\n# mine\n')
        self.assertEqual(git('write-tree'), staged)
        self.assertEqual(git('rev-parse', 'HEAD').decode().strip(), self.base)

    def test_racing_importer_prevents_push(self):
        remote = self.scratch / 'origin'
        git('init', '-q', '--bare', str(remote))
        git('remote', 'add', 'origin', str(remote))
        self.write('p/lakefile.toml', 'name="p"')
        self.write('p/M.lean', 'def n := 1')
        self.write('p/Client.lean', 'import M\n#check n')
        git('add', '--', 'p/M.lean', 'p/lakefile.toml', 'p/Client.lean')
        git('commit', '-qm', 'modules')
        git('push', '-q', 'origin', 'main')
        self.base = git('rev-parse', 'HEAD').decode().strip()
        peer, _ = self.make({'p/Client.lean': 'import M\nexample : n = 1 := rfl'})
        self.write('p/M.lean', 'def n := 2')

        def builder(tmp, name, parent, tree, jobs, logs, verified):
            self.assertTrue(any('+Client' in j.args for j in jobs))
            if parent == self.base:
                git('push', '-q', 'origin', peer.commit + ':refs/heads/main')
                return 0, ''
            return 1, 'Client.lean:2 rfl failed'

        with patch.object(c, 'check', builder), patch.object(Path, 'home', return_value=self.scratch), patch.dict(os.environ, CHANGE_TESTS='1'):
            self.assertEqual(c.main(['land', '--lane', 'fixture', 'p/M.lean']), 1)
        self.assertEqual(git('rev-parse', 'origin/main').decode().strip(), peer.commit)

    def test_retry_ignores_unrelated_changes_but_tracks_dependencies(self):
        files = {'p/lakefile.toml': 'name="p"', 'p/D.lean': 'def x := 1',
                 'p/M.lean': 'import D\ndef n := x', 'p/Client.lean': 'import M'}
        old, _ = self.make(files)
        jobs, _ = plan(old, self.base, {'p/M.lean'})
        unrelated, _ = self.make(files | {'p/Sibling.lean': 'def k := 1'})
        self.assertEqual(c.retry_jobs(jobs, jobs, old, unrelated), [])
        peer, _ = self.make(files | {'p/D.lean': 'def x := 2'})
        self.assertEqual(c.retry_jobs(jobs, jobs, old, peer), jobs)

    def test_emission_retry_only_carries_identical_commands_after_green(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': '', GATES: '# gates\n'}
        first, _ = self.make(files)
        peer, _ = self.make(files | {'unrelated.rs': 'fn f() {}'})
        emit = Job('lb', ('scripts/emit-all', 'solift/escape-item'))
        cargo = Job('lb', ('cargo', 'test', '--locked', '-p', 'pkg', '--lib', '--', 't', '--exact'))
        jobs = [emit, cargo]
        key = 'd' * 64
        def retry(new, records, edited=()):
            return retry_jobs(jobs, jobs, first, new, edited, records)[1]

        # Unknown, changed source or a new sensitive gate must run unconditionally.
        self.assertFalse(retry(peer, {}).prior_inputs)
        code, _ = self.make(files | {'a/src/lib.rs': 'fn f() {}'})
        gate, _ = self.make(files | {GATES: '# gate moved\n'})
        self.assertFalse(retry(code, {cargo: key}).prior_inputs)
        scanner, _ = self.make(files | {'scripts/check-artifacts': '# changed'})
        self.assertFalse(retry(scanner, {cargo: key}).prior_inputs)
        self.assertFalse(retry(gate, {cargo: key}, {'solana-lift/lean/Shown.lean'}).prior_inputs)
        self.assertFalse(retry(peer, {Job('lb', cargo.args + ('--ignored',)): key}).prior_inputs)

        evidence = f'change: candidate ready\nchange: run {emit}\nok\nchange: run {cargo}\nchange: cargo inputs run {key}\n'
        evidence += 'test t ... ok\nlb: END 0\n'
        (self.scratch / 'lb.log').write_text(evidence)
        receipts = c.cargo_receipts(jobs, self.scratch)
        self.assertEqual(c.cargo_receipts([Job("lb", ("lake", "build", "X")), *jobs], self.scratch), receipts)
        (self.scratch / 'lb.log').write_text(evidence + "change: run extra\n")
        self.assertEqual(c.cargo_receipts(jobs, self.scratch), {})
        retained = retry(peer, receipts)
        self.assertEqual(retained.prior_inputs, key)
        section = f'{cargo}\nchange: cargo inputs reuse {key}\n'
        self.assertTrue(c.retained(retained, section))
        self.assertFalse(c.retained(cargo, section))
        self.assertFalse(c.retained(retained, section + "change: cargo inputs run -\n"))
        self.assertFalse(c.retained(retained, section.replace(key, '0' * 64)))

    def test_rust_retry_follows_workspace_path_dependencies(self):
        files = {'Cargo.toml': '[workspace.dependencies]\ndep={path="dep"}',
                 'a/Cargo.toml': '[package]\nname="pkg"\n[dependencies]\ndep.workspace=true',
                 'dep/Cargo.toml': '[package]\nname="dep"',
                 'dep/src/lib.rs': 'pub const N: u8 = 1;'}
        old, _ = self.make(files)
        jobs = [Job('desk', ('cargo', 'pkg', '--lib'))]
        other, _ = self.make(files | {'b/src/lib.rs': 'pub fn f() {}'})
        self.assertEqual(c.retry_jobs(jobs, jobs, old, other), [])
        peer, _ = self.make(files | {'dep/src/lib.rs': 'pub const N: u8 = 2;'})
        self.assertEqual(c.retry_jobs(jobs, jobs, old, peer), jobs)

    def test_a_new_gate_row_keeps_the_rust_answers(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': '', GATES: '# one\n'}
        old, _ = self.make(files)
        new, _ = self.make(files | {GATES: '# one\n# two\n'})
        job = [Job('lb', ('cargo', 'check', '--locked', '-p', 'pkg', '--lib'))]
        self.assertEqual(retry_jobs(job, job, old, new, {'a/src/lib.rs'}), [])
        for f in ('panzk/crates/solana-squared-runtime/src/core/sequencer.rs', 'panzk/crates/solana-squared-runtime/src/core.rs',
                  'dsig-v2/crates/solana-squared-sbf/src/program/bridge.rs', 'panzk/crates/panzk-ledger/src/solana_squared/step.rs'):
            self.assertEqual(retry_jobs(job, job, old, new, {f}), job, f)
        moved, _ = self.make(files | {'a/src/lib.rs': '// x'})
        self.assertEqual(retry_jobs(job, job, old, moved, {'b'}), job)

    def test_lane_defaults_exclude_neighbors(self):
        def lock(name, file):
            return dict(resource='file:mac:' + str(Path.cwd() / file), holder=dict(channel='dww', name=name))
        data = dict(leases=[lock('me', 'one'), lock('peer', 'other'), lock('me', '../elsewhere')])
        with patch.object(c.subprocess, 'check_output', return_value=c.json.dumps(data)):
            self.assertEqual(c.lane_files('me', Path.cwd()), ('me', [str(Path.cwd() / 'one')]))

    def test_lean_importer_and_emitter(self):
        files = {'p/lakefile.toml': 'name="p"\n[[lean_exe]]\nname="gen"\nroot="M"',
                 'p/M.lean': 'def n := 1', 'p/Client.lean': 'public import M\n', 'p/Other.lean': 'import Client',
                 'docs/lakefile.toml': 'name="docs"\n[[lean_lib]]\nname="Shared"\nsrcDir="../p"',
                 ARTS: 'out\tlean\tp\tgen\t-\tout.bin\t1\t-\n'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, self.base, {'p/M.lean'})
        self.assertEqual([job.args[3:] for job in jobs if job.args[0] == 'lake'], [('+M',), ('+Client',)])
        self.assertIn(Job('lb', ('scripts/emit-all', 'out')), jobs)

    def test_local_main_shadows_other_projects_emitter(self):
        files = {'p/lakefile.toml': 'name="p"\n[[lean_exe]]\nname="first"',
                 'q/lakefile.toml': 'name="q"\n[[lean_exe]]\nname="second"',
                 'p/Main.lean': 'def n := 1', 'q/Main.lean': 'def n := 2',
                 ARTS: 'one\tlean\tp\tfirst\t-\tone.bin\t1\t-\ntwo\tlean\tq\tsecond\t-\ttwo.bin\t1\t-\n'}
        tree, _ = self.make(files)
        for project, output in [('p', 'one'), ('q', 'two')]:
            jobs, _ = plan(tree, self.base, {project + '/Main.lean'})
            self.assertEqual([j.args for j in jobs if j.args[0] == 'scripts/emit-all'], [('scripts/emit-all', output)])

    def test_emitter_that_imports_the_edit(self):
        files = {'p/lakefile.toml': 'name="p"\n[[lean_exe]]\nname="near"\nroot="Near"\n[[lean_exe]]\nname="far"\nroot="Far"',
                 'p/M.lean': 'def n := 1', 'p/Near.lean': 'import M', 'p/Mid.lean': 'import M', 'p/Far.lean': 'import Mid',
                 ARTS: 'one\tlean\tp\tnear\t-\tone.bin\t1\t-\ntwo\tlean\tp\tfar\t-\ttwo.bin\t1\t-\n'}
        tree, _ = self.make(files)
        jobs, notes = plan(tree, self.base, {'p/M.lean'})
        self.assertEqual([j.args for j in jobs if j.args[0] == 'scripts/emit-all'], [('scripts/emit-all', 'one')])
        self.assertTrue(any('not written again' in n and n.endswith(' two') for n in notes), notes)

    def test_activity_rust_audit_outside_its_crate(self):
        path = 'activities/CheckRust.rs'
        tree, _ = self.make({path: '#[test]\nfn native_calls_match_lean() {}'})
        jobs, _ = plan(tree, self.base, {path})
        self.assertEqual(jobs, [Job('lb', ('activities/build.sh', '--check'))])

    def test_rust_exact_test_from_external_module(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"',
                 'a/src/lib.rs': '#[cfg(test)] mod tests;',
                 'a/src/tests.rs': '#[test]\nfn one() { assert_eq!(1,1); }\n#[test]\nfn two() {}',
                 GATES: 'demo\tpkg\tlib\tfancy\ttests::\tlight\t-\t-\n'}
        old, _ = self.make(files)
        files['a/src/tests.rs'] = files['a/src/tests.rs'].replace('1,1', '2,2')
        tree, _ = self.make(files)
        jobs, _ = plan(tree, old.commit, {'a/src/tests.rs'})
        self.assertEqual(jobs, [Job('desk', ('test', 'pkg', 'lib', '--features', 'fancy', 'tests::one', 'tests::two', '--', '--exact'))])

    def test_a_test_behind_a_feature_counts_where_the_feature_is_on(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': '#[cfg(test)] mod tests;',
                 'a/src/tests.rs': '#[test]\nfn one() {}\n#[cfg(feature = "last-proof")]\nmod by_proof {\n#[test]\nfn two() {}\n}\n'
                                   '#[cfg(all(test, feature = "default-one", feature = "last-proof"))]\n#[test]\nfn three() {}\n'
                                   '#[cfg(not(feature = "last-proof"))]\n#[test]\nfn four() {}',
                 GATES: 'plain\tpkg\tlib\t-\ttests::\tlight\t-\t-\nproof\tpkg\tlib\tlast-proof,x\ttests::\tlight\t-\t-\n'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, self.base, {'a/src/tests.rs'})
        by = {'--features' in j.args: c.expected(j) for j in jobs if j.args[0] == 'test' or 'test' in j.args}
        self.assertEqual(set(by[False]), {'tests::one', 'tests::four'})
        self.assertEqual(set(by[True]), {'tests::one', 'tests::by_proof::two', 'tests::three', 'tests::four'})

    def test_emit_all_runs_shell_and_emission_cache_checks(self):
        script = 'scripts/emit-all'
        tree, _ = self.make({script: '#!/bin/bash\n', 'scripts/test_emit_cache.test.mjs': '',
                             GATES: 'cache\ttree:scripts\tnode\t-\ttest_emit_cache.test.mjs\tlight\t-\t-\n'})
        self.assertEqual(set(plan(tree, self.base, {script})[0]), {
            Job('lb', ('bash', '-n', script)),
            Job('lb', ('node', '--test', 'test_emit_cache.test.mjs'), 'scripts'),
        })

    def test_root_lock_can_add_members_and_edges_to_them(self):
        base = {
            'Cargo.toml': '[workspace]\nmembers=["caller"]\n',
            'Cargo.lock': 'version = 4\n[[package]]\nname="caller"\nversion="1.0.0"\n',
            'caller/Cargo.toml': '[package]\nname="caller"\nversion="1.0.0"\n',
            'caller/src/lib.rs': '',
        }
        old, _ = self.make(base)
        change = {
            'Cargo.toml': '[workspace]\nmembers=["new-dir","caller"]\n',
            'Cargo.lock': base['Cargo.lock'] + 'dependencies=["fresh"]\n[[package]]\nname="fresh"\nversion="1.0.0"\n',
            'caller/Cargo.toml': base['caller/Cargo.toml'] + '[dev-dependencies]\nfresh={path="../new-dir"}\n',
            'new-dir/Cargo.toml': '[package]\nname="fresh"\nversion="1.0.0"\n',
            'new-dir/src/main.rs': 'fn main() {}',
            'new-dir/src/bin/second.rs': 'fn main() {}',
        }

        def planned(delta):
            tree, _ = self.make(base | delta)
            return tree, plan(tree, old.commit, set(delta))[0]

        tree, jobs = planned(change)
        self.assertEqual(set(jobs), {
            Job('lb', ('scripts/check-artifacts', tree.commit)),
            Job('lb', ('cargo', 'check', '--locked', '-p', 'caller', '--lib')),
            Job('lb', ('cargo', 'check', '--locked', '-p', 'fresh', '--bin', 'fresh', '--bin', 'second')),
        })
        for delta in (
            {'Cargo.lock': change['Cargo.lock']},
            change | {'Cargo.toml': change['Cargo.toml'] + 'resolver="3"\n'},
            change | {'Cargo.lock': change['Cargo.lock'].replace('1.0.0', '2.0.0', 1)},
            change | {'Cargo.lock': change['Cargo.lock'] + 'source="registry+unrelated"\n'},
            change | {'new-dir/Cargo.toml': '[workspace]\n'},
            change | {'new-dir/Cargo.toml': change['new-dir/Cargo.toml'] + '[dependencies]\nrand="0.8"\n'},
            change | {'new-dir/Cargo.toml': change['new-dir/Cargo.toml'] +
                      '[dependencies]\ncaller={path="../caller", features=["extra"]}\n'},
            change | {'new-dir/Cargo.toml': change['new-dir/Cargo.toml'] +
                      '[dependencies]\ncaller={path="../caller"}\n[features]\ndefault=["caller/extra"]\n'},
            {p: v for p, v in change.items() if p != 'caller/Cargo.toml'},
            {p: v for p, v in change.items() if p != 'new-dir/Cargo.toml'},
        ):
            with self.subTest(paths=delta), self.assertRaisesRegex(ValueError, 'workspace'):
                planned(delta)

    def test_a_workspace_of_its_own_is_named_by_its_path(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"\n[workspace]\n', 'a/src/lib.rs': '',
                 'b/Cargo.toml': '[package]\nname="other"\n', 'b/src/lib.rs': ''}
        tree, _ = self.make(files)
        self.assertEqual([j.args for j in plan(tree, self.base, {'a/src/lib.rs'})[0]], [('cargo', 'path:a', '--lib')])
        self.assertEqual([j.args for j in plan(tree, self.base, {'b/src/lib.rs'})[0]], [('cargo', 'other', '--lib')])
        tree, _ = self.make(files | {'a/Cargo.lock': 'version = 4\n'})
        self.assertEqual([j.args for j in plan(tree, self.base, {'a/Cargo.lock'})[0]], [('cargo', 'path:a', '--lib')])

    def test_ignored_tests_run_only_for_a_gate(self):
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': '#[cfg(test)] mod tests;',
                 'a/src/tests.rs': '#[test]\nfn one() {}\n#[test]\n#[ignore]\nfn survey() {}\n#[test]\n#[ignore]\nfn asked() {}',
                 GATES: 'demo\tpkg\tlib\t-\ttests::asked\tlight\t-\t--include-ignored\n'}
        tree, _ = self.make(files)
        jobs, notes = plan(tree, self.base, {'a/src/tests.rs'})
        run = [a for j in jobs for a in j.args]
        self.assertIn('tests::one', run)
        self.assertIn('tests::asked', run)
        self.assertNotIn('tests::survey', run)
        self.assertIn('omit tests::survey (ignored, and no gate asks for it)', notes)

    def test_solidity_reaches_only_importing_suites(self):
        d = 'dreggference/evm'
        files = {d + '/src/Orders.sol': 'contract Orders {}',
                 d + '/test/Helpers.sol': 'import {\n Orders\n} from "../src/Orders.sol";',
                 d + '/test/One.t.sol': 'import "./Helpers.sol";\ncontract FirstTest {}',
                 d + '/test/Two.t.sol': "import 'src/Orders.sol';\ncontract SecondTest {}",
                 d + '/test/Other.t.sol': 'contract Other {}',
                 d + '/src/Uncovered.sol': 'contract Uncovered {}'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, self.base, {d + '/src/Orders.sol', d + '/test/Two.t.sol'})
        self.assertEqual(jobs, [Job('lb', ('forge', 'test', '--match-contract', '^(FirstTest|SecondTest)$'), d)])
        jobs, _ = plan(tree, self.base, {d + '/test/Two.t.sol'})
        self.assertEqual(jobs[0].args[-1], '^(SecondTest)$')
        with self.assertRaisesRegex(ValueError, 'no importing Foundry suite'):
            plan(tree, self.base, {d + '/src/Uncovered.sol'})

    def test_lakefile_is_read_by_lake(self):
        for config, text in [('p/lakefile.toml', 'name="p"'), ('p/lakefile.lean', 'import Lake')]:
            tree, _ = self.make({config: text})
            self.assertEqual(plan(tree, self.base, {config})[0], [Job('lb', ('sh', '-c', 'lake env true'), 'p')])

    def test_lake_manifest_resolves_its_package_once(self):
        config, manifest = 'p/lakefile.toml', 'p/lake-manifest.json'
        tree, _ = self.make({config: 'name="p"', manifest: '{"packages":[]}'})
        for changed in [{manifest}, {manifest, config}]:
            self.assertEqual(plan(tree, self.base, changed)[0], [Job('lb', ('sh', '-c', 'lake env true'), 'p')])

    def test_paper_metadata_and_measurements(self):
        meta = 'docs/papers/article/hexagon_meta.json'
        data = 'docs/papers/article/benchmarks.tsv'
        tree, _ = self.make({meta: '{}', data: 'n\tbytes\n'})
        jobs, _ = plan(tree, self.base, {meta, data})
        self.assertIn(Job('lb', ('python3', '-m', 'json.tool', meta, '/dev/null')), jobs)
        self.assertIn(Job('lb', ('git', 'diff', '--check', self.base, tree.commit)), jobs)
        with self.assertRaisesRegex(ValueError, 'no narrow check'):
            plan(tree, self.base, {'runtime/config.json'})

    def test_rust_heavy_and_nested_module_after_move(self):
        files = {'fresh/Cargo.toml': '[package]\nname="solana-squared-node"\n[lib]\npath="src/entry.rs"',
                 'fresh/src/entry.rs': '#[path="moved.rs"] mod newname; mod outside;',
                 'fresh/src/moved.rs': 'mod sub { #[test] fn a() {} #[test] fn b() {} #[test] fn slow() {} }',
                 'fresh/src/outside.rs': '#[test] fn neighbor() {}',
                 GATES: 'narrow\tsolana-squared-node\tlib\t-\tnewname:: outside::\tlight\t-\t--nocapture\n'
                        'also\tsolana-squared-node\tlib\t-\tnewname::sub::b\tlight\t-\t--exact\n'
                        'big\tsolana-squared-node\tlib\t-\tnewname::sub::slow\theavy\t-\t--exact\n'}
        old, _ = self.make(files)
        files['fresh/src/moved.rs'] += '\n// no test edited\n'
        tree, _ = self.make(files)
        jobs, notes = plan(tree, old.commit, {'fresh/src/moved.rs'})
        self.assertEqual(len(jobs), 1)
        with patch.dict(os.environ, LB_STICKY='0'), patch.object(c, 'warm', return_value=False):
            self.assertEqual(c.route(jobs, 'cold')[0].engine, 'desk')
        with patch.object(c, 'warm', return_value=True):
            self.assertEqual(c.route(jobs, 'warm', jobs), jobs)
            jobs = c.route(jobs, 'warm')
        job = jobs[0]
        self.assertEqual(job.engine, 'lb')
        self.assertEqual(c.expected(job), ('newname::sub::a', 'newname::sub::b'))
        self.assertEqual(job.omitted, ('newname::sub::slow',))
        self.assertTrue(any('slow (heavy big)' in n for n in notes))
        log = 'test newname::sub::a ... ok\ntest newname::sub::b ... FAILED\n'
        self.assertEqual(c.test_count(jobs, [(job, log)]), '2/3 Rust module tests ran')
        self.assertEqual(c.test_count(jobs, []), '0/3 Rust module tests ran')

    def test_sticky_batch_includes_standalone_consumers(self):
        jobs = [Job('desk', ('cargo', 'path:apps/consumer', '--lib')),
                Job('desk', ('cargo', 'panzk-zkvm', '--lib')),
                Job('lb', ('scripts/check-artifacts', 'rev'))]
        with patch.dict(os.environ, LB_STICKY='1'):
            selected = c.route(jobs, 'lane')
        self.assertEqual([j.engine for j in selected], ['lb', 'lb', 'lb'])
        self.assertEqual(selected[0].args, ('cargo', 'check', '--locked', '--manifest-path',
                                            'apps/consumer/Cargo.toml', '--lib'))
        self.assertEqual(selected[2], jobs[2])

    def test_verified_backport_and_landing_gate(self):
        code = 'pkg/src/payment.rs'
        inputs = {'pkg/Cargo.toml': '[package]\nname="pkg"\n[package.metadata.artifacts]\nrun=["outside"]',
                  'pkg/src/lib.rs': 'mod payment;', code: '#[test] fn balance() {}\n',
                  ARTS: '# initial\n'}
        verified, _ = self.make(inputs)
        newer = inputs | {ARTS: 'outside\tlean\tlean\tgen\t-\tother/data.bin\t4\t-\n', 'other.rs': 'new'}
        parent, _ = self.make(newer)
        edited = newer | {code: inputs[code] + '// edit\n'}
        tree, _ = self.make(edited)
        jobs, _ = plan(tree, parent.commit, {code})
        gate = Job('lb', ('scripts/check-artifacts', tree.commit))
        history = []
        def run(tmp, lane, base, applied, selected, logs):
            history.append((base, applied, selected))
            return 0, '1/1 Rust module tests ran' if selected == jobs else ''
        with patch.object(c, 'published', return_value=verified.commit), patch.object(c, 'desk_errors', return_value=''), patch.object(c, 'run_jobs', run):
            rc, reason = c.check(self.scratch, 'name', parent.commit, tree, jobs + [gate], self.scratch)
        self.assertEqual(rc, 0)
        self.assertIn('1/1 Rust', reason)
        self.assertIn(verified.commit[:12], reason)
        self.assertIn('commits behind main', reason)
        self.assertEqual(history[0][0], verified.commit)
        self.assertNotIn('other.rs', history[0][1].files)
        self.assertEqual(history[0][1].texts([code])[code], edited[code])
        self.assertEqual(history[1], (parent.commit, tree, [gate]))

    def test_known_and_newly_discovered_obsolete_red(self):
        code = 'a/src/pay.rs'
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': 'mod pay; mod old;',
                 code: '#[test] fn pay() {}\n', 'a/src/old.rs': 'Old::parse();', ARTS: '# no jobs\n'}
        base, _ = self.make(files)
        files.update({'a/src/old.rs': 'Old::from_bytes();', ARTS: 'job\tlean\tp\tgen\t-\ta/a.bin\t4\t-\n'})
        parent, _ = self.make(files)
        tree, _ = self.make(files | {code: files[code] + '// edit\n'})
        jobs, _ = plan(tree, parent.commit, {code})
        error = 'a/src/old.rs:195:39 error[E0599]: parse'
        for known, expected in [(error, [parent.commit]), ('', [base.commit, parent.commit])]:
            asked = []
            def run(tmp, lane, rev, candidate, selected, logs):
                asked.append(rev)
                return (1, error) if rev == base.commit else (0, '1/1 Rust module tests ran')
            with patch.object(c, 'published', return_value=base.commit), patch.object(c, 'desk_errors', return_value=known), patch.object(c, 'run_jobs', run):
                status, reason = c.check(self.scratch, 'me', parent.commit, tree, jobs, self.scratch)
            self.assertEqual(asked, expected)
            self.assertEqual((status, reason), (0, '1/1 Rust module tests ran'))
        self.assertIsNone(c.obsolete(base.commit, parent.commit, 'a/src/pay.rs:1:2 error'))
        self.assertIsNone(c.obsolete(base.commit, parent.commit, error, ('other/',)))

    def test_newer_module_needs_emission(self):
        base, _ = self.make({ARTS: '# no jobs\n'})
        files = {'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': 'mod x;',
                 'a/src/x.rs': '#[test] fn a() {}\n', ARTS: 'job\tlean\tp\tgen\t-\ta/new.bin\t4\t-\n'}
        parent, _ = self.make(files)
        tree, _ = self.make(files | {'a/src/x.rs': files['a/src/x.rs'] + '// edit\n'})
        jobs, _ = plan(tree, parent.commit, {'a/src/x.rs'})
        with patch.object(c, 'published', return_value=base.commit), patch.object(c, 'desk_errors', return_value=''):
            self.assertEqual(c.rust_base(self.scratch, parent.commit, tree, jobs), (None, 'job'))

    def test_programs_of_a_gate_are_the_pools(self):
        at = '/home/ember/mdpool/dww-integ/sbf/current/'
        self.assertEqual(c.pool_env(()), '')
        self.assertEqual(c.pool_env((f'SOLANA_SQUARED_SBF_SO={at}solana_squared_sbf.so',)), '')
        self.assertEqual(c.pool_env(('A=b c', f'DSIG_SOLANA_SBF_SO={at}dsig_solana_sbf.so')), "env 'A=b c' ")
        self.assertEqual(c.pool_env((f'SOLANA_SQUARED_SBF_SO={at}solana_squared_sbf_last_proof.so',)),
                         'env SOLANA_SQUARED_SBF_SO="$SOLANA_SQUARED_SBF_LAST_PROOF_SO" ')
        with self.assertRaises(ValueError):
            c.pool_env((f'X={at}unknown.so',))

    def test_quick_limit_and_stable_workspace(self):
        self.assertTrue(c.quick_limit('lb: exit 124 in 180s\nlb: END 124\n'))
        self.assertFalse(c.quick_limit('lb: exit 124 in 180s\n'))
        self.assertFalse(c.quick_limit('error: M.lean:1:3: failed\nlb: END 1\n'))
        self.assertEqual(c.workspace('warm-lane'), 'warm-lane')
        self.assertLessEqual(len(c.workspace('long' * 26)), 80)

    def test_workspace_restores_modes_dirty_lock_and_untracked_inputs(self):
        path = 'a/run.rs'
        base, _ = self.make({'Cargo.lock': 'base\n', path: 'base\n'})
        new = self.write(path, 'new\n')
        tree, _ = c.candidate(self.scratch, base.commit, base, {path: ('100755', new[1])}, self.message)
        self.write('Cargo.lock', 'locally regenerated\n')
        self.write(path, 'pre-existing\n')
        self.write('other.rs', 'unrelated\n')
        directory = self.scratch / 'upload'
        script = directory / 'lay.py'
        self.write(script, c.LAY)
        def invoke(arg):
            c.subprocess.run([c.sys.executable, str(script), arg], check=True)
        os.utime(path, (1, 1))
        invoke(tree.commit)
        built = Path(path).stat().st_mtime
        self.assertTrue(os.access(path, os.X_OK))
        self.assertEqual(Path(path).read_text(), 'new\n')
        self.assertEqual(Path('Cargo.lock').read_text(), 'base\n')
        self.assertFalse(Path('other.rs').exists())
        invoke('restore')
        self.assertEqual(Path('Cargo.lock').read_text(), 'locally regenerated\n')
        self.assertEqual(Path('other.rs').read_text(), 'unrelated\n')
        self.assertEqual(Path(path).read_text(), 'pre-existing\n')
        self.assertGreaterEqual(Path(path).stat().st_mtime, built)
        self.assertFalse(os.access(path, os.X_OK))
        self.assertEqual(git('rev-parse', 'HEAD').decode().strip(), self.base)
        self.assertFalse(directory.exists())

    def test_the_group_workspace_keeps_the_times_of_what_stands(self):
        a, b, data, gone = 'a/lib.rs', 'b/lib.rs', 'a/data.bin', 'a/old.rs'
        first, _ = self.make({a: 'one\n', b: 'one\n', data: 'first\n', gone: 'base\n'})
        second, _ = self.make({a: 'one\n', b: 'two\n'})
        for f in (a, b, data, gone):
            Path(f).unlink()
        self.write('.lb/x', '')

        def invoke(rev, end=True):
            script = self.scratch / 'upload' / 'lay.py'
            self.write(script, c.LAY)
            c.subprocess.run([c.sys.executable, str(script), rev, 'stand'], check=True)
            if end:
                c.subprocess.run([c.sys.executable, str(script), 'restore'], check=True)
                self.assertFalse(script.parent.exists())
        invoke(first.commit)
        for f in (a, b, data, gone):
            os.utime(f, (1, 1))
        # A call that was stopped: no end, and a file half written.
        invoke(first.commit, end=False)
        self.assertEqual({Path(f).stat().st_mtime for f in (a, b, data, gone)}, {1})
        self.write(b, 'tw')
        os.utime(b, (1, 1))
        invoke(second.commit)
        self.assertEqual((Path(a).stat().st_mtime, Path(b).read_text()), (1, 'two\n'))
        self.assertGreater(Path(b).stat().st_mtime, 1)
        # Neither a removed source nor a file of the candidate before stays.
        self.assertEqual([Path(f).exists() for f in (data, gone)], [False, False])

    def test_published_only_complete_ancestors(self):
        old, _ = self.make({'old': 'ok'})
        tree, _ = self.make({'tip': 'hi'}, old.commit)
        records = [{'commit': self.base, 'verified': '1' * 64},
                   {'commit': tree.commit, 'deferred': ['job'], 'verified': '2' * 64},
                   {'commit': old.commit, 'verified': '3' * 64},
                   {'commit': tree.commit}]
        with patch.object(c.subprocess, 'check_output', return_value='\n'.join(map(c.json.dumps, records))):
            self.assertEqual(c.published(tree.commit), old.commit)

    def test_limit_after_real_lean_diagnostic(self):
        log = 'change: candidate ready\nerror: M.lean:2:1: type mismatch\nlb: END 124\n'
        self.assertFalse(c.quick_limit(log))
        self.assertEqual(c.result(124, log, 'lb')[0], 1)
        self.assertEqual(c.result(124, 'change: candidate ready\nlb: END 124\n', 'lb')[0], 2)

    def test_only_inline_tests_on_crate_root_edit(self):
        tree, _ = self.make({'x/Cargo.toml': '[package]\nname="pkg"',
                            'x/src/lib.rs': 'mod y; mod t { #[test] fn here() {} }',
                            'x/src/y.rs': '#[test] fn there() {}'})
        jobs, _ = plan(tree, self.base, {'x/src/lib.rs'})
        self.assertEqual([c.expected(j) for j in jobs], [('t::here',)])

    def test_coverage_joins_same_target_across_configurations(self):
        a = Job('desk', ('test', 'pkg', 'lib', 'm::a', '--', '--exact'), omitted=('m::slow',))
        b = Job('lb', ('cargo', 'test', '--locked', '-p', 'pkg', '--lib', '--features', 'extra',
                       '--', 'm::a', '--exact'), omitted=('m::slow',))
        reports = [(j, 'test m::a ... ok\n') for j in (a, b)]
        self.assertEqual(c.test_count([a, b], reports), '1/2 Rust module tests ran')
        only = Job('lb', ('cargo', 'check', '--locked', '-p', 'pkg', '--lib'), omitted=('m::slow',))
        self.assertEqual(c.test_count([only], []), '0/1 Rust module tests ran')

    def test_each_gate_filter_needs_evidence(self):
        for job in [Job('desk', ('test', 'pkg', 'lib', 'a::', 'b::', '--')),
                    Job('lb', ('cargo', 'test', '--locked', '-p', 'pkg', '--lib', '--', 'a::', 'b::'))]:
            report = 'test a::ok ... ok\ntest b::bad ... ignored\n'
            self.assertEqual(c.missing_filter(job, report), 'b::')
            self.assertIsNone(c.missing_filter(job, report + 'test b::good ... ok\n'))

    def test_mixed_registration_and_legacy_toolchain(self):
        files = {'p/Cargo.toml': '[package]\nname="pkg"', 'p/src/lib.rs': 'mod pay;',
                 'p/src/pay.rs': '#[test] fn works() {} #[test] fn heavy() {}',
                 GATES: 'a\tpath:p\tlib\t-\tpay::\tlight\t-\t-\n'
                        'b\tpkg\tlib\t-\tpay::heavy\theavy\t-\t--exact\n'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, self.base, {'p/src/pay.rs'})
        self.assertEqual([c.expected(j) for j in jobs], [('pay::works',)])
        self.assertEqual(jobs[0].omitted, ('pay::heavy',))
        for f in ('rust-toolchain', 'rust-toolchain.toml'):
            new, _ = self.make(files | {f: 'new'})
            self.assertEqual(c.retry_jobs(jobs, jobs, tree, new), jobs)
        impl, _ = self.make(files | {'scripts/integrator.py': 'new'})
        integration = [Job('lb', ('python3', '-B', 'scripts/test_integrator.py', '-v'))]
        self.assertEqual(c.retry_jobs(integration, integration, tree, impl), integration)

    def test_race_reuses_other_crate_coverage_and_refreshes_lag(self):
        a = Job('desk', ('test', 'a', 'lib', 'm::a', '--', '--exact'))
        b = Job('desk', ('test', 'b', 'lib', 'm::b', '--', '--exact'), omitted=('m::heavy',))
        old, _ = self.make({'p.md': 'one'})
        new, _ = self.make({'q.md': 'two'}, old.commit)
        note = c.land_evidence([a, b], {b: self.base}, new.commit)
        self.assertIn('2/3 Rust module tests ran', note)
        self.assertIn('2 commits behind main ' + new.commit[:12], note)
        self.assertNotIn(old.commit[:12], note)
        self.assertEqual(c.land_evidence([a, b], {}, new.commit), '2/3 Rust module tests ran')

    def test_lean_fails_before_mixed_build(self):
        lean = Job('lb', ('lake', '--log-level=error', 'build', '+M'), 'p')
        jobs = [lean, Job('lb', ('scripts/emit-all', 'new')), Job('lb', ('cargo', 'check', '-p', 'pkg'))]
        with patch.object(c, 'run_jobs', return_value=(1, 'M.lean:1')) as run:
            self.assertEqual(c.check(self.scratch, 'me', self.base, Tree(self.base), jobs, self.scratch)[0], 1)
            self.assertEqual([args.args[4] for args in run.call_args_list], [[lean]])

    def test_timeout_identifies_the_outstanding_emitter(self):
        tree, _ = self.make({ARTS: 'first\tlean\tp\tinitial\t-\ta.bin\t4\t-\n'
                                   'hit\tcmd\tq\tlake build -q gen\t-\tb.bin\t4\t-\n'
                                   'needed\tcmd\tq\tlake build -q gen\t-\tc.bin\t4\t-\n'})
        log = ('emit-all: lake build initial in p\nemit-all: hit   first (0.1 s)\n'
               'emit-all: hit   hit (0.1 s)\nemit-all: lake build gen in q\n'
               'emission unavailable: generation exceeded 900s. Cargo did not run.')
        self.assertEqual(c.emission_detail(tree, log), 'last emitter request needed')
        self.assertEqual(c.emission_detail(tree, 'emit-all: FAIL needed (error)'), 'failed job needed')

    def test_new_gate_runs_the_registered_filter(self):
        tree, _ = self.make({GATES: 'demo\tpkg\tlib\t-\tmy_test\tlight\t-\t--exact\n'})
        jobs, _ = plan(tree, self.base, {GATES})
        self.assertIn(Job('desk', ('test', 'pkg', 'lib', 'my_test', '--', '--exact')), jobs)

    def test_new_emitter_precedes_consumer(self):
        files = {ARTS: 'job\tcmd\t.\twrite\t-\tgen.bin\t1\t-\n',
                 'a/Cargo.toml': '[package]\nname="pkg"',
                 'a/src/lib.rs': 'pub fn answer() -> usize { 42 }'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, self.base, {ARTS, 'a/src/lib.rs'})
        self.assertEqual(jobs[0].args, ('scripts/emit-all', 'job'))
        self.assertIn(Job('lb', ('cargo', 'check', '--locked', '-p', 'pkg', '--lib')), jobs)

    def test_emission_reaches_what_is_made_from_it(self):
        files = {ARTS: 'shapes\tcmd\t.\tcargo run --example record\t-\ts.txt\t1\t-\n'
                       'book\tcmd\t.\twrite\t-\tb.bin\t1\tother,shapes\nkey\tcmd\t.\twrite\t-\tk.bin\t1\tbook\n'
                       'other\tcmd\t.\twrite\t-\to.bin\t1\t-\n',
                 'a/Cargo.toml': '[package]\nname="pkg"', 'a/src/lib.rs': '', 'a/examples/record.rs': 'fn main() {}'}
        tree, _ = self.make(files)
        jobs, _ = plan(tree, tree.commit, {'a/examples/record.rs'})
        self.assertEqual([j.args for j in jobs if j.args[0] == 'scripts/emit-all'],
                         [('scripts/emit-all', 'book', 'key', 'shapes')])

    def test_web_build_script(self):
        script = 'dreggference/web/wallet-ext/module.sh'
        tree, _ = self.make({script: '#!/usr/bin/env bash\n'})
        self.assertEqual(plan(tree, self.base, {script})[0], [Job('lb', ('bash', '-n', script))])

    def test_a_shader_is_checked_by_its_crate(self):
        shader = 'g/shaders/include/sum.glsl'
        tree, _ = self.make({'g/Cargo.toml': '[package]\nname = "gpu"\n', 'g/build.rs': 'fn main() {}', 'g/src/lib.rs': '',
                             shader: '#version 450\n', 'tools/sum.comp': '#version 450\n'})
        self.assertEqual(plan(tree, self.base, {shader})[0], [Job('desk', ('cargo', 'gpu', '--lib'))])
        with self.assertRaisesRegex(ValueError, 'no narrow check known for tools/sum.comp'):
            plan(tree, self.base, {'tools/sum.comp'})

    def test_a_gate_that_needs_a_gpu_is_only_compiled(self):
        gate = 'cards\tpkg\tlib\tvulkan\tpay::\tlight\tDSIG_VULKAN_REQUIRE_GPU=1\t-\nplain\tpkg\tlib\t-\tpay::cpu\tlight\t-\t-\n'
        files = {'p/Cargo.toml': '[package]\nname = "pkg"\n', 'p/src/lib.rs': 'mod pay;',
                 'p/src/pay.rs': '#[test] fn cpu() {} #[test] fn card() {}', GATES: '# gates\n' + gate}
        tree, _ = self.make(files)
        jobs, notes = plan(tree, tree.commit, {'p/src/pay.rs'})
        built = Job('lb', ('cargo', 'check', '--locked', '-p', 'pkg', '--lib', '--features', 'vulkan', '--profile', 'test'))
        self.assertIn(built, jobs)
        ran = [j for j in jobs if 'test' in j.args[:2]]
        self.assertEqual(len(ran), 1)
        self.assertNotIn('pay::card', ran[0].args)
        self.assertFalse(any('GPU' in e for j in jobs for e in j.env))
        self.assertIn('omit pay::card (needs a GPU, the integrator runs it)', notes)
        bare, _ = self.make(files | {GATES: '# gates\n'})
        self.assertIn(built, plan(tree, bare.commit, {GATES})[0])

    def test_release_node_script(self):
        script = 'scripts/release-node'
        tree, _ = self.make({script: '#!/usr/bin/env bash\n'})
        self.assertEqual(plan(tree, self.base, {script})[0], [Job('lb', ('bash', '-n', script))])

    def test_heavy_node_gate_is_the_integrators(self):
        gate = 'heavy-page\ttree:w\tnode\t-\tbuild.mjs\theavy\t-\t-\nlight-page\ttree:w\tnode\t-\tbuild.mjs\tlight\tSIZE=1\t-\n'
        tree, _ = self.make({'w/build.mjs': 'export {}', GATES: '# gates\n' + gate})
        jobs, notes = plan(tree, self.base, {'w/build.mjs'})
        self.assertEqual([j.env for j in jobs if j.args[0] == 'node'], [('SIZE=1',)])
        self.assertIn('omit build.mjs (heavy heavy-page, the integrator runs it)', notes)

    def test_lock_alone(self):
        def lock(a, b='1'):
            return f'[[package]]\nname = "a"\nversion = "0"\n{a}\n[[package]]\nname = "k"\nversion = "{b}"\nsource = "registry+x"\n'
        files = {'a/Cargo.toml': '[package]\nname = "a"\n', 'Cargo.lock': lock('')}
        old, _ = self.make(files)
        named = {'a/Cargo.toml': '[package]\nname = "a"\n[dependencies]\nk = "1"\n', 'Cargo.lock': lock('dependencies = ["k"]')}
        good, _ = self.make(files | named)
        self.assertIsNone(check_lock_alone(old, good, set(named)))
        with self.assertRaises(ValueError):
            check_lock_alone(old, good, {'Cargo.lock'})
        moved, _ = self.make(files | named | {'Cargo.lock': lock('dependencies = ["k"]', '2')})
        with self.assertRaises(ValueError):
            check_lock_alone(old, moved, set(named))

    def test_same_module_name_in_another_project(self):
        files = {f'{p}/{f}': s for p in 'pq' for f, s in
                 {'lakefile.toml': 'name = "x"', 'M.lean': 'def n := 1', 'Client.lean': 'import M'}.items()}
        tree, _ = self.make(files | {'r/lakefile.toml': 'name = "r"', 'r/Far.lean': 'import M'})
        jobs = plan(tree, self.base, {'p/M.lean'})[0]
        self.assertEqual({(j.cwd, j.args[-1]) for j in jobs}, {('p', '+M'), ('p', '+Client'), ('r', '+Far')})

    def test_paper_text_is_docs(self):
        files = {'docs/papers/p/main.tex': 'a\n', 'docs/papers/p/refs.bib': 'b\n'}
        tree, _ = self.make(files)
        self.assertEqual(set(plan(tree, self.base, set(files))[0]),
                         {Job('lb', ('git', 'diff', '--check', self.base, tree.commit))})

    def test_spec_locks_run_their_check(self):
        locks = 'scripts/lean_spec_locks.json'
        findings = 'scripts/lean_known_findings/solana-lift.tsv'
        tree, _ = self.make({locks: '{}', findings: 'example\n'})
        for paths in ({locks}, {findings}, {locks, findings}):
            with self.subTest(paths=paths):
                self.assertEqual(plan(tree, self.base, paths)[0],
                                 [Job('lb', ('python3', '-B', 'scripts/check_lean_spec_lock.py'))])

    def test_a_fixture_is_checked_by_the_rust_that_includes_it(self):
        fixture = 'dreggference/web/ext/fixtures/words.txt'
        files = {fixture: 'a\n', 'c/Cargo.toml': '[package]\nname = "c"\n', 'c/src/lib.rs': '',
                 'c/tests/reads.rs': 'const W: &str = include_str!("../../dreggference/web/ext/fixtures/words.txt");\n#[test]\nfn reads() {}\n',
                 'c/tests/other.rs': '// words.txt is of another test\n#[test]\nfn other() {}\n'}
        tree, _ = self.make(files)
        ran = [' '.join(j.args) for j in plan(tree, self.base, {fixture})[0]]
        self.assertTrue(any('reads' in a for a in ran), ran)
        self.assertFalse(any('other' in a for a in ran), ran)
        table = 'c/tests/sim/kept.tsv'
        tree, _ = self.make({table: 'a\tb\n', 'c/Cargo.toml': '[package]\nname = "c"\n', 'c/src/lib.rs': '',
                             'c/tests/sim.rs': 'const K: &str = include_str!("sim/kept.tsv");\n#[test]\nfn keeps() {}\n'})
        ran = [' '.join(j.args) for j in plan(tree, self.base, {table})[0]]
        self.assertTrue(any('sim' in a for a in ran), ran)
        with self.assertRaisesRegex(ValueError, 'no web gate'):
            tree, _ = self.make({fixture: 'a\n'})
            plan(tree, self.base, {fixture})

    def test_manual_typ_is_docs_and_checks_manual_sources(self):
        files = {'docs/manual/ch02.typ': 'a\n', 'docs/papers/p/draft.typ': 'b\n'}
        tree, _ = self.make(files)
        self.assertEqual(plan(tree, self.base, {'docs/papers/p/draft.typ'})[0],
                         [Job('lb', ('git', 'diff', '--check', self.base, tree.commit))])
        self.assertEqual(set(plan(tree, self.base, {'docs/manual/ch02.typ'})[0]),
                         {Job('lb', ('git', 'diff', '--check', self.base, tree.commit)),
                          Job('lb', ('python3', '-B', 'scripts/check_manual_sources.py', tree.commit))})

    def test_browser_gate_is_left_to_the_integrator(self):
        tree, _ = self.make({'web/a.ts': 'export {}', 'web/package.json': '{}', 'web/tsconfig.json': '{}',
                             'web/page.mjs': 'import "./a.ts"', GATES: 'web\ttree:web\tbrowser\t-\tpage.mjs\tlight\t-\t-\n'})
        jobs, notes = plan(tree, self.base, {'web/a.ts'})
        self.assertEqual([j.args[1] for j in jobs], ['node_modules/typescript/bin/tsc'])
        self.assertIn('omit page.mjs (browser, the integrator runs it)', notes)

    def test_a_browser_gate_that_is_a_test_is_only_parsed(self):
        # Run by itself it has no network and no Chromium, and is red whatever it says.
        tree, _ = self.make({'web/walk.test.mjs': '', 'web/unit.test.mjs': '', GATES: 'web\ttree:web\tbrowser\t-\twalk.test.mjs\tlight\t-\t-\n'})
        jobs, notes = plan(tree, self.base, {'web/walk.test.mjs', 'web/unit.test.mjs'})
        self.assertEqual([j.args for j in jobs], [('node', '--test', 'unit.test.mjs'), ('node', '--check', 'web/walk.test.mjs')])
        self.assertIn('omit walk.test.mjs (browser, the integrator runs it)', notes)

    def test_a_long_landing_travels_as_a_file(self):
        tree, _ = self.make({'a.py': ''})
        for f in ('delta', 'commit'):
            (self.scratch / f).write_text('')
        job, sent = Job('lb', ('cargo', 'test', '--', *(f'm::t{i}' for i in range(20000)), '--exact')), []

        def lb(argv, engine, log, tests=(), rows=False):
            payload = Path(argv[argv.index('--overlay') + 1])
            sent.append((argv, next(payload.rglob('run.sh')).read_text()))
            log.write_text('')
            return 2, 'seen'
        with patch.object(c, 'run', lb):
            c.pool(self.scratch, self.base, tree.commit, [job], 'lane', self.scratch / 'log')
        argv, script = sent[0]
        self.assertLess(max(map(len, argv)), 1000)
        self.assertGreater(len(script), 131072)
        self.assertIn('m::t19999', script)

    def test_types_of_a_project_below_its_package(self):
        files = {'web/package.json': '{}', 'web/tsconfig.json': '{}', 'web/ext/tsconfig.json': '{}',
                 'web/a.ts': 'export {}', 'web/ext/b.ts': 'export {}'}
        tree, _ = self.make(files)
        tsc = ('node', 'node_modules/typescript/bin/tsc', '--noEmit')
        self.assertEqual(plan(tree, self.base, {'web/ext/b.ts'})[0], [Job('lb', (*tsc, '-p', 'ext'), 'web', npm=True)])
        self.assertEqual(plan(tree, self.base, {'web/a.ts'})[0], [Job('lb', tsc, 'web', npm=True)])

    def test_web_import(self):
        tree, _ = self.make({'web/a.ts': 'export const x = 1',
                             'web/run.test.mjs': 'import {x} from "./a.ts"',
                             GATES: 'web\ttree:web\tnode\t-\trun.test.mjs\tlight\t-\t-\n'})
        self.assertEqual(plan(tree, self.base, {'web/a.ts'})[0],
                         [Job('lb', ('node', '--test', 'run.test.mjs'), 'web')])

    def test_web_stylesheet_is_left_to_the_build(self):
        tree, _ = self.make({'dreggference/web/tsconfig.json': '{}', 'dreggference/web/a.css': 'p { color: red }'})
        jobs, notes = plan(tree, self.base, {'dreggference/web/a.css'})[:2]
        self.assertEqual(jobs, [])
        self.assertTrue(any('dreggference/web/a.css' in n for n in notes), notes)


class CompileLook(unittest.TestCase):
    def ask(self, *replies, changed=('a.rs',), env=None):
        out = [subprocess.CompletedProcess([], 0, r.encode(), b'') for r in replies]
        with tempfile.TemporaryDirectory() as d, patch.object(c, 'git', return_value=b'diff'), patch.object(c, 'say'), \
                patch.object(c.Path, 'home', return_value=Path(d)), patch.dict(os.environ, env or {}), \
                patch.object(c.subprocess, 'run', side_effect=out) as run:
            (Path(d) / 'swarm').mkdir()
            (Path(d) / 'swarm/lb.json').write_text('{"boxes": ["a", "b", "shut"], "closed": ["shut"]}')
            return c.compile_look('rev', 'parent', changed, Path(d)), run.call_count

    def test_only_a_whole_red_stops_a_landing(self):
        error = 'NEW x/src/lib.rs:3:1: error[E0425]: cannot find type'
        self.assertEqual(self.ask(error + '\nEND red 20 s\n'), (error[4:], 1))
        self.assertEqual(self.ask('END green 20 s\n'), ('', 1))
        self.assertEqual(self.ask('END none busy\n', error + '\nEND red 20 s\n'), (error[4:], 2))
        self.assertEqual(self.ask('END none busy\n', error), ('', 2))

    def test_an_error_is_new_whatever_the_parent_has(self):
        text = Path(c.__file__).with_name('rust_compile_look.sh').read_text()
        told = 'end() { echo "END $*"; exit 0; }\n' + text[text.index('bare() {'):]
        x, y = 'a.rs:3:1: error: x\n', 'b.rs:9:4: error: y\n'
        for old, new, want in (('', x, 'NEW ' + x + 'END red\n'), (x, x.replace('3:1', '7:1') + y, 'NEW ' + y + 'END red\n'),
                               (x, x, 'END green but for what the parent has\n')):
            with tempfile.TemporaryDirectory() as d:
                (Path(d) / '.lb-look.old').write_text(old)
                (Path(d) / '.lb-look.new').write_text(new)
                self.assertEqual(subprocess.run(['bash', '-c', told], cwd=d, capture_output=True, text=True).stdout, want)

    def test_it_is_asked_of_rust_alone_and_can_be_left_out(self):
        self.assertEqual(self.ask(changed=('a.md', 'b.lean')), ('', 0))
        self.assertEqual(self.ask(env={'CHANGE_LOOK': '0'}), ('', 0))


if __name__ == '__main__':
    unittest.main()
