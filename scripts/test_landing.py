# SPDX-License-Identifier: AGPL-3.0-or-later
"""Several clients of check.py change land --together, as processes, on a real bare origin.

Only `lb` and `cv` are stand-ins. This lb reads the candidate it is sent out of Git and prints what a box prints.
"""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

import change as c
import landing

LB = r'''#!%s
import json, os, re, shlex, subprocess, sys, time
from pathlib import Path
at, argv = Path(os.environ['FIXTURE']), sys.argv[1:]
base = (at / 'base').read_text() if (at / 'base').exists() else 'none'
if argv[0] == 'sync':
    with (at / 'syncs').open('a') as out:
        out.write('x')
if argv[0] != 'run':
    print('lb: lane landing-together on box, base ' + base + ', 0 paths laid over main')
    sys.exit(0 if argv[0] == 'sync' else 2)
print('lb: lane landing-together on box, base ' + base + ', 0 paths laid over main')
lane = argv[argv.index('--lane') + 1]
script = next(Path(argv[argv.index('--overlay') + 1]).rglob('run.sh')).read_text()
rev = re.search(r'commit\)" = ([0-9a-f]{40})', script)[1]
jobs = [shlex.split(l)[-1] for l in script.splitlines() if l.startswith("echo 'change: run ")]
with (at / 'calls').open('a') as out:
    out.write(json.dumps([lane, rev, jobs]) + '\n')
until = time.time() + 60
while (at / 'full').exists() and time.time() < until:
    time.sleep(0.02)
print('change: preparing', flush=True)
while (at / 'hold').exists() and time.time() < until:
    time.sleep(0.02)
def end(rc):
    print('lb: END', rc)
    sys.exit(rc)
if (at / 'down').exists() and lane == 'landing-together':
    print('lb: could not reach the box')
    end(2)
def has(crate, word):
    return word in subprocess.run(['git', 'show', rev + ':' + crate + '/src/lib.rs'], capture_output=True, text=True).stdout
print('change: candidate ready')
for job in jobs:
    print(job)
    args = shlex.split(job.removeprefix('change: run '))[2:]
    if args[0] == 'cargo':
        crate = args[args.index('-p') + 1]
        # b calls what a has, so a change of both ends is needed.
        if has(crate, 'broken') or crate == 'b' and has('a', 'renamed') and has('b', 'old_name'):
            print('error[E0425]: cannot find function\n --> ' + crate + '/src/lib.rs:1:1')
            end(101)
        for name in args[args.index('--') + 1:] if '--' in args else ():
            if not name.startswith('-') and not has(crate, 'skipped'):
                print('test', name, '... ok')
    elif args[0] == 'scripts/check-artifacts':
        print('check-artifacts ' + rev[:7] + ': 0 jobs, 0 outputs, 0 to fix')
end(0)
''' % sys.executable
CV = '#!/bin/sh\n[ "$2" = overview ] && exec cat "$FIXTURE/bus"\necho "$*" >> "$FIXTURE/renewed"\n'
CLIENT = 'import sys, change; sys.exit(change.main(sys.argv[1:]))'


class Together(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(tmp.cleanup)
        self.at = Path(tmp.name).resolve()
        self.repo, self.origin = self.at / 'repo', self.at / 'origin'
        (self.at / 'bin').mkdir()
        for name, text in (('lb', LB), ('cv', CV)):
            (self.at / 'bin' / name).write_text(text)
            (self.at / 'bin' / name).chmod(0o755)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(('GIT_', 'LB_', 'SWARM_'))} | {
            'HOME': str(self.at), 'FIXTURE': str(self.at), 'PATH': f'{self.at / "bin"}:{os.environ["PATH"]}',
            'PYTHONPATH': str(Path(__file__).parent), 'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_NOSYSTEM': '1',
            'LB_STICKY': '1', 'CHANGE_TESTS': '1'}
        self.bus()
        self.repo.mkdir()
        self.git('init', '-q', '-b', 'main')
        self.git('config', 'user.name', 'Local fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        for crate in 'abde':
            self.write(crate + '/Cargo.toml', f'[package]\nname="{crate}"\n')
            self.write(crate + '/src/lib.rs', f'// {crate}\n#[cfg(test)]\nmod tests {{\n    #[test]\n    fn {crate}() {{}}\n}}\n')
        self.write('notes.md', 'notes\n')
        self.write('scripts/gates.tsv', '# rows\n')
        self.git('add', '.')
        self.git('commit', '-qm', 'base')
        self.base = self.git('rev-parse', 'HEAD')
        self.git('init', '-q', '--bare', str(self.origin))
        self.git('-C', str(self.origin), 'config', 'core.logAllRefUpdates', 'true')
        self.git('remote', 'add', 'origin', str(self.origin))
        self.git('push', '-q', 'origin', 'main')
        common = self.git('rev-parse', '--path-format=absolute', '--git-common-dir')
        self.landing = self.at / '.dww-xbus/landing' / landing.hashlib.sha256(common.encode()).hexdigest()[:12]
        self.landing.mkdir(parents=True)

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.repo, env=self.env, text=True).strip()

    def write(self, path, text):
        f = self.repo / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text)

    def bus(self, ends=3600, **locks):
        ends = datetime.fromtimestamp(time.time() + ends, timezone.utc).isoformat()
        text = json.dumps({'agents': [], 'leases': [
            {'resource': f'file:mac:{self.repo}/{f}', 'expires_at': ends, 'holder': {'name': who, 'channel': 'dww'}} for f, who in locks.items()]})
        (self.at / 'bus.new').write_text(text)
        (self.at / 'bus.new').replace(self.at / 'bus')

    def edit(self, crate, word):
        """An edited copy, as lanes of a shared checkout give it."""
        copy = self.at / f'{crate}-{word}'
        copy.write_text(f'// {word}\n' + self.git('show', f'{self.base}:{crate}/src/lib.rs') + '\n')
        return copy, crate + '/src/lib.rs'

    def client(self, lane, *edits, waits=True):
        """Start one, and return when its request is written."""
        argv = [x for copy, path in edits for x in ('--as', str(copy), path)]
        known = set(self.landing.glob('*.json'))
        with (self.at / (lane + '.out')).open('w') as out:
            p = subprocess.Popen([sys.executable, '-B', '-c', CLIENT, 'land', '--together', '--lane', lane, '--base', self.base,
                                  *argv, '-m', f'{lane} edits\n\nCo-Authored-By: {lane} <{lane}@example.invalid>'],
                                 cwd=self.repo, env=self.env, stdout=out, stderr=subprocess.STDOUT)
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)
        p.lane = lane
        if waits:
            self.until(lambda: set(self.landing.glob('*.json')) - known, p)
        return p

    def until(self, ready, *clients):
        end = time.time() + 30
        while not ready():
            if time.time() > end:
                self.fail('nothing happened\n' + '\n'.join(self.said(p) for p in clients))
            time.sleep(0.02)

    def said(self, p):
        return (self.at / (p.lane + '.out')).read_text()

    def ends(self, p, status):
        try:
            p.wait(60)
        except subprocess.TimeoutExpired:
            self.fail(self.said(p))
        self.assertEqual(p.returncode, status, self.said(p))
        return self.said(p)

    def grouped(self, *asked):
        """Clients that all wait before the first round begins."""
        lock = landing.locked(self.landing / 'leader')
        clients = [self.client(lane, *edits) for lane, *edits in asked]
        lock.close()
        return clients

    def calls(self):
        f = self.at / 'calls'
        return [json.loads(l) for l in f.read_text().splitlines()] if f.exists() else []

    def subjects(self):
        return self.git('-C', str(self.origin), 'log', '--reverse', '--format=%s', self.base + '..main').splitlines()

    def pushes(self):
        return len((self.origin / 'logs/refs/heads/main').read_text().splitlines()) - 1

    def leader(self, *clients):
        return next(p for p in clients if 'one check for' in self.said(p))

    def test_two_green_are_two_commits_of_one_push(self):
        self.git('config', 'user.name', 'First author')
        lock = landing.locked(self.landing / 'leader')
        a = self.client('one', self.edit('a', 'x'))
        self.git('config', 'user.name', 'Second author')
        b = self.client('two', self.edit('b', 'x'))
        lock.close()
        for p in (a, b):
            self.assertIn('one check for 2', self.ends(p, 0))
        self.assertEqual(self.subjects(), ['one edits', 'two edits'])
        self.assertEqual(self.pushes(), 1)
        tip = self.git('-C', str(self.origin), 'rev-parse', 'main')
        self.assertEqual([(lane, rev) for lane, rev, _ in self.calls()], [(landing.LANE, tip)])
        for want in ('-p a ', '-p b ', 'check-artifacts ' + tip):
            self.assertIn(want, ' '.join(self.calls()[0][2]))
        self.assertEqual(self.git('-C', str(self.origin), 'log', '--reverse', '--format=%an %(trailers:key=Co-Authored-By,valueonly,separator=%x2C)',
                                  self.base + '..main').splitlines(),
                         ['First author one <one@example.invalid>', 'Second author two <two@example.invalid>'])
        self.assertIn(self.git('-C', str(self.origin), 'rev-parse', 'main~1'), self.said(a))
        self.assertEqual({f.name for f in self.landing.iterdir()}, {'leader', 'rounds', 'rounds.tsv', 'answers.tsv', 'base'})

    def test_red_goes_to_the_one_that_is_red_alone(self):
        bad, good, more = self.grouped(('bad', self.edit('a', 'broken')), ('good', self.edit('b', 'x')), ('more', self.edit('d', 'x')))
        self.assertIn('a/src/lib.rs:1', self.ends(bad, 1))
        self.assertIn('checked alone over main', self.said(bad))
        for p in (good, more):
            self.assertIn('one check for 2', self.ends(p, 0))
        self.assertEqual(self.subjects(), ['good edits', 'more edits'])
        self.assertEqual(self.pushes(), 1)

    def test_a_test_that_did_not_run_is_no_green(self):
        bad, good = self.grouped(('bad', self.edit('a', 'skipped')), ('good', self.edit('b', 'x')))
        self.ends(good, 0)
        self.assertIn('missing passing test', self.ends(bad, 2))
        self.assertEqual(self.subjects(), ['good edits'])

    def test_red_beside_each_other_is_red_only_over_the_main_that_has_the_other(self):
        a, b = self.grouped(('renames', self.edit('a', 'renamed')), ('calls', self.edit('b', 'old_name')))
        self.ends(a, 0)
        said = self.ends(b, 1)
        self.assertEqual(self.subjects(), ['renames edits'])
        tip = self.git('-C', str(self.origin), 'rev-parse', 'main')
        self.assertIn('checked alone over main ' + tip[:12], said)
        self.assertEqual([len(jobs) for _, _, jobs in self.calls()], [3, 2, 2])

    def test_conflict_waits_a_round_and_rows_merge(self):
        rows = self.at / 'rows-1', self.at / 'rows-2'
        for f in rows:
            f.write_text(f'# rows\n# {f.name}\n')
        table = 'scripts/integrator-gates.tsv'
        self.write(table, '# rows\n')
        self.git('add', table)
        self.git('commit', '-qm', 'rows')
        self.git('push', '-q', 'origin', 'main')
        self.base = self.git('rev-parse', 'HEAD')
        a, clash, b = self.grouped(('one', self.edit('a', 'x'), (rows[0], table)), ('clash', self.edit('a', 'y')),
                                   ('two', self.edit('b', 'x'), (rows[1], table)))
        for p in (a, b):
            self.assertIn('one check for 2', self.ends(p, 0))
        self.assertIn('a/src/lib.rs also changed on main', self.ends(clash, 2))
        self.assertEqual(self.subjects(), ['one edits', 'two edits'])
        self.assertEqual(self.git('-C', str(self.origin), 'show', 'main:' + table), '# rows\n# rows-1\n# rows-2')

    def test_what_only_conflicts_with_a_red_request_lands(self):
        bad, good = self.grouped(('bad', self.edit('a', 'broken')), ('good', self.edit('a', 'y')))
        self.ends(bad, 1)
        self.ends(good, 0)
        self.assertEqual(self.subjects(), ['good edits'])

    def test_a_leader_that_dies_after_its_push_has_landed_all(self):
        hook = self.origin / 'hooks/post-receive'
        hook.write_text(f'#!/bin/sh\nkill -9 $(cat {self.at}/victim)\nrm {hook}\n')
        hook.chmod(0o755)
        (self.at / 'hold').touch()
        a, b = self.grouped(('one', self.edit('a', 'x')), ('two', self.edit('b', 'x')))
        self.until(self.calls, a, b)
        first = self.leader(a, b)
        (self.at / 'victim').write_text(str(first.pid))
        (self.at / 'hold').unlink()
        self.ends(first, -signal.SIGKILL)
        other = b if first is a else a
        rev = self.git('-C', str(self.origin), 'log', '--format=%H', '--grep', other.lane + ' edits', 'main')
        self.assertIn('landed ' + rev, self.ends(other, 0))
        self.assertEqual(self.subjects(), ['one edits', 'two edits'])
        self.assertEqual((self.pushes(), len(self.calls())), (1, 1))

    def test_a_leader_that_dies_in_the_check_takes_only_its_own_request(self):
        (self.at / 'hold').touch()
        a, b = self.grouped(('one', self.edit('a', 'x')), ('two', self.edit('b', 'x')))
        self.until(self.calls, a, b)
        first = self.leader(a, b)
        first.kill()
        (self.at / 'hold').unlink()
        self.ends(first, -signal.SIGKILL)
        other = b if first is a else a
        self.assertIn('one check for 1', self.ends(other, 0))
        self.assertEqual(self.subjects(), [other.lane + ' edits'])

    def test_main_moves_during_the_check(self):
        for path, reused in (('notes.md', True), ('b/src/more.rs', False)):
            with self.subTest(path):
                (self.at / 'hold').touch()
                before, tip = len(self.calls()), self.git('ls-remote', 'origin', 'refs/heads/main').split()[0]
                a, b = self.grouped(('one', self.edit('a', path[0])), ('two', self.edit('b', path[0])))
                self.until(lambda: len(self.calls()) > before, a, b)
                late = self.client('late', self.edit('d', path[0]))
                self.write(path, 'moved\n')
                self.git('add', path)
                self.git('commit', '-qm', 'neighbour')
                self.git('push', '-q', 'origin', 'HEAD:main')
                (self.at / 'hold').unlink()
                for p in (a, b):
                    self.assertIn('one check for 2', self.ends(p, 0))
                # Who came during the check is in no part of it that is reused.
                self.assertIn('one check for 1', self.ends(late, 0))
                self.assertEqual(self.git('-C', str(self.origin), 'log', '--reverse', '--format=%s', tip + '..main').splitlines(),
                                 ['neighbour', 'one edits', 'two edits', 'late edits'])
                again = ' '.join(self.calls()[-2][2])
                self.assertNotIn('-p a ', again)
                self.assertEqual('-p b ' in again, not reused)
                self.assertIn('check-artifacts ' + self.git('-C', str(self.origin), 'rev-parse', 'main~1'), again)
                self.git('fetch', '-q', 'origin')
                self.git('reset', '-q', '--hard', 'origin/main')
                self.base = self.git('rev-parse', 'HEAD')

    def test_who_comes_before_the_check_begins_is_taken_in(self):
        (self.at / 'full').touch()
        (self.at / 'hold').touch()
        a = self.client('one', self.edit('a', 'x'))
        self.until(self.calls, a)
        b = self.client('two', self.edit('b', 'x'))
        self.until(lambda: len(self.calls()) > 1, a, b)
        (self.at / 'full').unlink()
        # The box has begun with both: who comes now waits for the next round.
        time.sleep(1)
        late = self.client('late', self.edit('d', 'x'))
        time.sleep(1)
        self.assertEqual(len(self.calls()), 2)
        (self.at / 'hold').unlink()
        for p, n in ((a, 2), (b, 2), (late, 1)):
            self.assertIn(f'one check for {n}', self.ends(p, 0))
        self.assertEqual(self.pushes(), 2)

    def test_a_client_that_ends_takes_its_request_with_it(self):
        lock = landing.locked(self.landing / 'leader')
        gone, a, b = [self.client(lane, self.edit(crate, 'x')) for lane, crate in (('gone', 'd'), ('one', 'a'), ('two', 'b'))]
        gone.kill()
        gone.wait()
        lock.close()
        for p in (a, b):
            self.assertIn('one check for 2', self.ends(p, 0))
        self.assertEqual(self.subjects(), ['one edits', 'two edits'])

    def test_withdrawn_during_the_check(self):
        """By its end, by an edit of its input, and by a lock that another lane has now."""
        for how in ('killed', 'edited', 'locked'):
            with self.subTest(how):
                tip = self.git('ls-remote', 'origin', 'refs/heads/main').split()[0]
                before = len(self.calls())
                (self.at / 'hold').touch()
                a, b = self.grouped(('one', self.edit('a', how)), ('two', self.edit('b', how)))
                self.until(lambda: len(self.calls()) > before, a, b)
                stays = self.leader(a, b)
                leaves, crate = (b, 'b') if stays is a else (a, 'a')
                if how == 'killed':
                    leaves.kill()
                elif how == 'edited':
                    (self.at / f'{crate}-{how}').write_text('// other\n')
                else:
                    self.bus(**{f'{crate}/src/lib.rs': 'somebody'})
                (self.at / 'hold').unlink()
                self.ends(stays, 0)
                said = self.ends(leaves, -signal.SIGKILL if how == 'killed' else 2)
                if how != 'killed':
                    self.assertIn({'edited': 'an input changed', 'locked': 'locked by somebody'}[how], said)
                self.assertEqual(self.git('-C', str(self.origin), 'log', '--format=%s', tip + '..main').splitlines(), [stays.lane + ' edits'])
                # The check of both does not stand for one without the other.
                self.assertEqual(self.calls()[-1][1], self.git('-C', str(self.origin), 'rev-parse', 'main'))
                self.bus()
                self.git('fetch', '-q', 'origin')
                self.git('reset', '-q', '--hard', 'origin/main')
                self.base = self.git('rev-parse', 'HEAD')

    def test_after_two_groups_without_a_verdict_each_lands_alone(self):
        (self.at / 'down').touch()
        lanes = {'one': 'a', 'two': 'b', 'three': 'd', 'four': 'e'}
        for p in self.grouped(*((lane, self.edit(crate, 'x')) for lane, crate in lanes.items())):
            self.assertIn('the second group without a verdict', self.ends(p, 0))
        self.assertEqual(sorted(self.subjects()), sorted(lane + ' edits' for lane in lanes))
        asked = [lane for lane, _, _ in self.calls()]
        self.assertEqual(asked.count(landing.LANE), 3)
        self.assertLessEqual(lanes.keys(), set(asked))

    def test_an_old_workspace_is_made_anew_once(self):
        (self.at / 'base').write_text(self.base[:9])
        self.ends(self.client('one', self.edit('a', 'x')), 0)
        self.git('fetch', '-q', 'origin')
        self.git('reset', '-q', '--hard', 'origin/main')
        for i in range(landing.BEHIND + 1):
            self.git('commit', '-q', '--allow-empty', '-m', str(i))
        self.git('push', '-q', 'origin', 'main')
        # The built main has not moved: the second round must not ask for the same workspace again.
        for lane, crate in (('two', 'b'), ('three', 'd')):
            self.ends(self.client(lane, self.edit(crate, 'x')), 0)
        # The first round knew no base and asked too.
        self.assertEqual((self.at / 'syncs').read_text(), 'xx')

    def test_locks_last_as_long_as_the_request(self):
        self.bus(ends=60, **{'a/src/lib.rs': 'one', 'b/src/lib.rs': 'one', 'd/src/lib.rs': 'other'})
        self.ends(self.client('one', self.edit('a', 'x')), 0)
        self.assertEqual((self.at / 'renewed').read_text().splitlines(),
                         [f'bus renew --as one --channel dww --ttl 540s file:mac:{self.repo}/a/src/lib.rs'])
        # Another's lock is told at once, before any wait.
        lock = landing.locked(self.landing / 'leader')
        self.addCleanup(lock.close)
        self.assertIn('d/src/lib.rs is locked by other', self.ends(self.client('two', self.edit('d', 'x'), waits=False), 2))

    def test_documents_land_as_before(self):
        copy = self.at / 'notes'
        copy.write_text('more\n')
        p = self.client('docs', (copy, 'notes.md'), waits=False)
        self.assertNotIn('one check for', self.ends(p, 0))
        self.assertEqual([lane for lane, _, _ in self.calls()], ['docs'])


if __name__ == '__main__':
    unittest.main()
