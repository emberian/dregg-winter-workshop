# SPDX-License-Identifier: AGPL-3.0-or-later
"""Lanes that wait to land share one check and one push (check.py change land --together).

A request is a file that its client keeps locked for as long as it runs. The client that gets the lock `leader`
does one round for all: a chain with one commit for each request, one check of its tip, one push. All state is
in the files beside the requests and in origin/main, so when a leader ends, the next client to get the lock goes on.

A request is told red only by a check of its commit alone over main. When a group is red, those who may have
caused it are asked again in smaller groups, and the others go on without them.
"""
from datetime import datetime
import fcntl
import hashlib
import json
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile
import threading
import time

import change as c
from change_plan import Tree, cargo_package, git, plan

LANE = c.TOGETHER
MOST = 8
POLL = 0.3
BEHIND = 25  # commits
RENEW = 180  # seconds


def directory():
    # The candidates are objects of this repository, so only its own clients can share a round.
    common = git('rev-parse', '--path-format=absolute', '--git-common-dir').strip()
    d = Path.home() / '.dww-xbus' / 'landing' / hashlib.sha256(common).hexdigest()[:12]
    d.mkdir(parents=True, exist_ok=True)
    return d


def locked(path, mode='a+'):
    """The open file with its lock, or None while another has it. The system frees it when that process ends."""
    f = open(path, mode)
    try:
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return f
    except BlockingIOError:
        f.close()


def store(path, value):
    new = path.with_name(path.name + '.new')
    new.write_text(json.dumps(value))
    new.replace(path)


def forget(path):
    for suffix in ('.json', '.state', '.answer'):
        path.with_suffix(suffix).unlink(missing_ok=True)


class Request:
    def __init__(self, path):
        self.path, self.id = path, path.stem
        self.asked = json.loads(path.read_text())
        self.lane, self.files = self.asked['lane'], self.asked['files']
        # What the rounds before have left: its place in line, the largest group it may
        # join, how often no verdict came, and each commit a push was begun for.
        self.state = {'since': int(self.id.split('-')[0]), 'limit': MOST, 'misses': 0, 'pushes': []}
        if path.with_suffix('.state').exists():
            self.state = json.loads(path.with_suffix('.state').read_text())

    def alive(self):
        try:
            f = locked(self.path, 'r+')
        except FileNotFoundError:
            return False
        if f:
            f.close()
        return f is None

    def save(self):
        store(self.path.with_suffix('.state'), self.state)

    def answer(self, status, reason):
        c.say(f'  {self.lane}: {("green", "red", "no answer", "goes on alone")[3 if status is None else status]} {reason}')
        store(self.path.with_suffix('.answer'), [status, reason])
        with (self.path.parent / 'answers.tsv').open('a') as out:
            waited = time.time() - int(self.id.split('-')[0]) / 1e9
            print(time.strftime('%m-%d %H:%M:%S'), self.lane, status, f'{waited:.0f}', ' '.join(reason.split())[:300], sep='\t', file=out)

    def landed(self, tip):
        """A leader may have ended between its push and the answers. main says whether the push arrived."""
        for rev, text in self.state['pushes']:
            if not subprocess.run(['git', 'merge-base', '--is-ancestor', rev, tip], stderr=subprocess.DEVNULL).returncode:
                self.answer(0, text)
                return True
        return False

    def unfit(self, holders):
        for f in self.files:
            if holders.get(f, self.lane) != self.lane:
                return f'{f} is locked by {holders[f]} on the bus (you are {self.lane}). Nothing pushed'
        try:
            same = all(c.read(Path(disk)) == (value and tuple(value)) for disk, value in self.asked['inputs'].items())
        except (OSError, ValueError):
            same = False
        return None if same else 'an input changed during the check. Nothing pushed'

    def over(self, tmp, parent):
        """Its edits as a commit over this parent, merged as any landing over a moved main."""
        after, message = Tree(self.asked['commit']), tmp / 'message'
        message.write_text(self.asked['message'])
        return c.candidate(tmp, parent, Tree(self.asked['base']), {f: after.files.get(f) for f in self.files},
                           message, self.asked['author'])


def requests(d):
    """Those that wait, by their place in line. What a client that ended has left is removed."""
    for f in [*d.glob('*.state'), *d.glob('*.answer')]:
        if not f.with_suffix('.json').exists():
            forget(f)
    out = []
    for f in d.glob('*.json'):
        try:
            r = Request(f)
        except FileNotFoundError:
            continue
        if not r.alive():
            forget(f)
        elif not f.with_suffix('.answer').exists():
            out.append(r)
    return sorted(out, key=lambda r: (r.state['since'], r.id))


def leases():
    """The locks of the bus on files of this checkout."""
    root = git('rev-parse', '--show-toplevel').decode().strip() + '/'
    bus = json.loads(subprocess.check_output(['cv', 'bus', 'overview', '--channel', 'dww', '--json']))
    return {f.removeprefix(root): lock for lock in bus['leases'] if lock['resource'].startswith('file:')
            and (f := lock['resource'].split(':', 2)[-1]).startswith(root)}


def holders():
    return {f: lock['holder']['name'] for f, lock in leases().items()}


def renew_locks(lane, files):
    """What the lane has locked stays locked while its request waits. The leader sends back what another has locked since."""
    try:
        ending = [lock['resource'] for f, lock in leases().items() if f in files and lock['holder']['name'] == lane
                  and datetime.fromisoformat(lock['expires_at']).timestamp() < time.time() + 3 * RENEW]
        if ending:
            subprocess.run(['cv', 'bus', 'renew', '--as', lane, '--channel', 'dww', '--ttl', f'{3 * RENEW}s', *ending],
                           capture_output=True, timeout=30)
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        c.say(f'could not renew the locks: {e}')


def chain(tmp, tip, waiting):
    """The requests that go in one group, each with its commit over the one before."""
    links, parent, most, held = [], tip, MOST, holders()
    for r in waiting:
        if reason := r.unfit(held):
            r.answer(2, reason)
        elif len(links) < min(most, r.state['limit']):
            try:
                tree, paths = r.over(tmp, parent)
            except ValueError as e:
                try:
                    if parent != tip:
                        r.over(tmp, tip)
                        continue  # it fits over main, not beside these: the next round
                except ValueError as alone:
                    e = alone
                r.answer(2, str(e))
                continue
            links.append((r, tree, paths))
            parent, most = tree.commit, min(most, r.state['limit'])
    return links


def renew(d, tip):
    """A workspace whose base is far behind builds what a new one on the built main has. Not again until
    main has gone as far once more: the newest built main may be old itself."""
    base = 'a base that no round has noted'
    try:
        base, synced = json.loads((d / 'base').read_text())
        if min(int(git('rev-list', '--count', f'{rev}..{tip}')) for rev in (base, synced or base)) <= BEHIND:
            return
    except (OSError, ValueError):
        pass
    c.say(f'the workspace stands on {base}, making it anew')
    p = subprocess.run(['lb', 'sync', '--lane', LANE], capture_output=True, text=True)
    c.say((p.stdout + p.stderr).strip()[-300:])
    note_base(d, p.stdout, tip)


def note_base(d, said, synced=None):
    if found := re.findall(rf'^lb: lane {LANE} on .*?, base (\w+)', said, re.M):
        try:
            synced = synced or json.loads((d / 'base').read_text())[1]
        except (OSError, ValueError):
            pass
        store(d / 'base', [found[-1], synced])


def suspects(links, tip, jobs, logs):
    """Whose own plan has the job that failed. This says whom to ask again, it is no verdict."""
    def kind(job):
        rust = job.engine == 'desk' or job.args[0] == 'cargo'
        return ('cargo', cargo_package(job)) if rust else (job.args[0], job.cwd)

    log = max(logs.rglob('lb.log'), key=lambda f: f.stat().st_mtime, default=None)
    last = re.findall(r'^change: run (.*)$', log.read_text(), re.M)[-1:] if log else []
    failed = {kind(j) for j in jobs if [str(j)] == last}

    def planned(paths):
        try:
            return any(kind(j) in failed for j in plan(links[-1][1], tip, paths)[0])
        except ValueError:
            return True
    return [r for r, _, paths in links if planned(paths)] or [r for r, _, _ in links]


def put_back(links, status, reason, tip, jobs, logs):
    """Nothing was pushed. One request alone has its answer, a group is asked again in parts."""
    if len(links) == 1:
        r = links[0][0]
        if status == 2 and r.state['misses']:
            status = None  # the second time: its own workspace may answer where this one does not
        return r.answer(status, f'{reason} · checked alone over main {tip[:12]}, logs {logs}')
    again = suspects(links, tip, jobs, logs) if status == 1 else [r for r, _, _ in links]
    c.say(f'a group of {len(links)} got {("red", "no verdict")[status - 1]}: {reason}\n'
          f'asked again in smaller groups: {", ".join(r.lane for r in again)}')
    now = time.time_ns()
    for r in again:
        # Behind the rest of the group, before who comes later. The limit falls each time, so it ends alone.
        r.state.update(since=now, limit=max(1, len(again) // 2), misses=r.state['misses'] + (status == 2))
        r.save()
        if r.state['misses'] == 2:
            r.answer(None, f'{reason} · the second group without a verdict, logs {logs}')


def lead(d, lock):
    """One round, from the requests that wait to their answers. The caller has the leader lock."""
    began, rounds = time.time(), d / 'rounds'
    run = rounds / (time.strftime('%m%d-%H%M%S-') + secrets.token_hex(3))
    run.mkdir(parents=True)
    for old in rounds.iterdir():
        if began - old.stat().st_mtime > 7 * 86400:
            shutil.rmtree(old)
    lock.truncate(0)
    lock.write(str(run))
    lock.flush()
    checks, group, links = c.Round(LANE, pooled=True), None, []

    def record(what):
        with (d / 'rounds.tsv').open('a') as out:
            for r, tree, _ in links:
                waited = time.time() - int(r.id.split('-')[0]) / 1e9
                out.write(f'{run.name}\t{what}\t{len(links)}\t{time.time() - began:.0f}\t{waited:.0f}\t{r.lane}\t{tree.commit}\n')

    seen, begins, more = set(), threading.Event(), threading.Event()

    def on_call(p, begun):
        """While the first call still waits for a place, who comes now is taken in: the call is given up for a longer chain."""
        while not begins.is_set() and p.poll() is None:
            if begun.wait(POLL):
                begins.set()
            elif len(links) < min([MOST, *(r.state['limit'] for r, _, _ in links)]) and any(r.id not in seen for r in requests(d)):
                more.set()
                return p.terminate()

    with tempfile.TemporaryDirectory(dir=run) as scratch:
        tmp, attempt, c.on_call = Path(scratch), -1, on_call
        while (attempt := attempt + 1) < 12 + MOST:
            tip = c.main_tip()
            if more.is_set():
                c.say('requests came before the check began, taking them in')
                more.clear()
                checks, group = c.Round(LANE, pooled=True), None
            # After a green the group only shrinks: what is reused of the check covered these commits and no others.
            waiting = [r for r in requests(d) if not r.landed(tip) and (group is None or r.id in group)]
            seen = {r.id for r in waiting}
            links = chain(tmp, tip, waiting)
            if not links:
                return
            group = {r.id for r, _, _ in links}
            tree, changed = links[-1][1], set().union(*(paths for _, _, paths in links))
            c.say(f'main {tip[:12]}, one check for {len(links)}\n' +
                  '\n'.join(f'  {t.commit[:12]} {r.lane}: {" ".join(sorted(paths))}' for r, t, paths in links))
            logs, jobs = run / str(attempt), []
            logs.mkdir()
            if not attempt:
                renew(d, tip)
            try:
                jobs = checks.jobs(tree, tip, changed)
                status, reason = checks.check(tmp, tip, tree, jobs, logs)
                if more.is_set():
                    continue
                note_base(d, '\n'.join(f.read_text() for f in logs.rglob('lb.log')))
                if not status:
                    held = holders()
                    if any(not r.alive() or r.unfit(held) for r, _, _ in links):
                        c.say('a request was withdrawn during the check, going on without it')
                        continue
                    evidence = checks.evidence(tip)
                    texts = [f'landed {t.commit} on origin/main · one check for {len(links)}, logs {logs}' +
                             (' · ' + evidence if evidence else '') for _, t, _ in links]
                    for (r, t, _), text in zip(links, texts):
                        r.state['pushes'].append([t.commit, text])
                        r.save()
                    if c.push(tree.commit, tip, logs):
                        continue
                    for (r, _, _), text in zip(links, texts):
                        r.answer(0, text)
                    return record('landed')
            except (ValueError, OSError, subprocess.SubprocessError) as e:
                status, reason = 2, str(e) or type(e).__name__
            put_back(links, status, reason, tip, jobs, logs)
            return record(('red', 'no-verdict')[status - 1])
        put_back(links, 2, 'main advanced again and again', tip, [], run)
        record('no-verdict')


def join(lane, base, tree, files, message, inputs):
    """Wait for the answer to this candidate, leading rounds when nobody else does. None: land alone."""
    d = directory()
    path = d / f'{time.time_ns()}-{secrets.token_hex(3)}.json'
    name, mail = git('log', '-1', '--format=%an%n%ae', tree.commit).decode().splitlines()
    new, seen, done = path.with_suffix('.new'), None, threading.Event()

    def keep():
        while not done.is_set():
            renew_locks(lane, files)
            done.wait(RENEW)

    with locked(new) as mine:
        json.dump({'lane': lane, 'base': base, 'commit': tree.commit, 'files': sorted(files), 'message': message,
                   'inputs': inputs, 'author': {'GIT_AUTHOR_NAME': name, 'GIT_AUTHOR_EMAIL': mail}}, mine)
        mine.flush()
        new.rename(path)
        try:
            if reason := Request(path).unfit(holders()):
                return 2, reason
            threading.Thread(target=keep, daemon=True).start()
            while True:
                if path.with_suffix('.answer').exists():
                    status, reason = json.loads(path.with_suffix('.answer').read_text())
                    if status is None:
                        c.say(f'going on alone: {reason}')
                        return None
                    return status, reason
                if lock := locked(d / 'leader'):
                    with lock:
                        # The leader before may have answered between the two looks.
                        if not path.with_suffix('.answer').exists():
                            try:
                                lead(d, lock)
                            finally:
                                c.on_call = None
                    continue
                if (run := (d / 'leader').read_text()) != seen:
                    seen = run
                    c.say(f'waiting, {len(list(d.glob("*.json")))} requests here. A round of another lane runs, logs {run}')
                time.sleep(POLL)
        finally:
            done.set()
            forget(path)
