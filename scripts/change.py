# SPDX-License-Identifier: AGPL-3.0-or-later
"""Client of the check desk and lb. One immutable candidate, including for the push."""
import argparse
import concurrent.futures
import difflib
import json
import os
from pathlib import Path
import re
import secrets
import shlex
import subprocess
import sys
import tempfile
import time

from change_plan import ARTS, GATES, Job, Tree, git, plan, retry_jobs


def say(line):
    print(line, flush=True)


def main_tip():
    # Neither FETCH_HEAD nor the tracking ref belongs to this caller. A concurrent
    # fetch can even make Git fail while updating refs/remotes/origin/main.
    line = git('ls-remote', '--exit-code', 'origin', 'refs/heads/main')
    oid = line.decode().split()[0]
    if subprocess.run(['git', 'cat-file', '-e', oid + '^{commit}'], stderr=subprocess.DEVNULL).returncode:
        git('fetch', '--quiet', '--no-tags', '--no-write-fetch-head', '--refmap=', 'origin', 'main')
        git('cat-file', '-e', oid + '^{commit}')
    return oid


def lane_files(name, root):
    bus = json.loads(subprocess.check_output(['cv', 'bus', 'overview', '--channel', 'dww', '--json']))
    if not name:
        session = os.getenv('CODEX_THREAD_ID') or os.getenv('CLAUDE_SESSION_ID')
        names = [a['name'] for a in bus['agents'] if not a.get('ended_at') and session
                 and (a.get('session') or '').split(':')[-1] == session]
        if len(names) != 1:
            raise ValueError('cannot identify your lane. Give --lane NAME or name the files')
        name = names[0]
    paths = []
    for lock in bus['leases']:
        if lock['holder']['name'] == name and lock['holder']['channel'] == 'dww':
            kind, _, path = lock['resource'].split(':', 2) if lock['resource'].count(':') >= 2 else ('', '', '')
            if kind == 'file' and Path(path).resolve().is_relative_to(root):
                paths.append(path)
    if not paths:
        raise ValueError(f'{name} has no file locks here. Name the files')
    return name, paths


def read(disk):
    if disk.is_symlink():
        raise ValueError(f'name a regular file, not a symlink: {disk}')
    if not disk.exists():
        return None
    if not disk.is_file():
        raise ValueError(f'name files individually: {disk}')
    oid = git('hash-object', '-w', '--stdin', data=disk.read_bytes()).decode().strip()
    return '100755' if disk.stat().st_mode & 0o111 else '100644', oid


def registry(path, old, ours, theirs):
    """Merge independent ordered row edits. Overlapping replacements need a person."""
    def edits(lines):
        return [(a, b, lines[i:j]) for k, a, b, i, j in
                difflib.SequenceMatcher(None, old, lines, autojunk=False).get_opcodes() if k != 'equal']

    def key(line):
        if path == ARTS and not line.startswith(b'#'):
            return line.split(b'\t')[0]
        if path == GATES and not line.startswith(b'#'):
            a = line.split(b'\t')
            return tuple(a[:3] + a[4:5])
        return line.strip()

    changes = edits(theirs)
    added = {key(l): l for a, b, lines in changes for l in lines}
    for a, b, lines in edits(ours):
        if (a, b, lines) in changes:
            continue
        for i, j, _ in changes:
            if (a < j and i < b) or (a < i < b or i < a < j):
                raise ValueError(f'{path}:{a+1} both edits touch the same rows')
        for line in lines:
            if key(line) in added and added[key(line)] != line:
                raise ValueError(f'{path}:{a+1} different definitions of the same row')
        changes.append((a, b, [l for l in lines if l not in added.values()]))
    out, pos = [], 0
    for a, b, lines in sorted(changes, key=lambda x: x[:2]):
        out.extend(old[pos:a])
        out.extend(lines)
        pos = b
    out.extend(old[pos:])
    return b''.join(out)


def merge(path, old, ours, theirs):
    if old == theirs or ours == theirs:
        return ours
    if old == ours:
        return theirs
    if path not in (GATES, ARTS, '.gitignore') or not all((old, ours, theirs)) or len({old[0], ours[0], theirs[0]}) != 1:
        raise ValueError(f'{path} also changed on main. Prepare a clean copy from main and use --base REV --as COPY {path}')
    merged = registry(path, *(git('cat-file', 'blob', oid).splitlines(keepends=True)
                              for mode, oid in (old, ours, theirs)))
    return old[0], git('hash-object', '-w', '--stdin', data=merged).decode().strip()


def candidate(tmp, parent, before, edits, message):
    now = Tree(parent)
    entries = []
    for f, value in edits.items():
        new = merge(f, before.files.get(f), value, now.files.get(f))
        if new != now.files.get(f):
            mode, blob = new or ('0', '0' * 40)
            entries.append(f'{mode} {blob}\t{f}\0')
    if not entries:
        raise ValueError('no changes to these files against main')
    env = dict(os.environ, GIT_INDEX_FILE=str(tmp / 'index'))
    git('read-tree', parent, env=env)
    git('update-index', '-z', '--index-info', data=''.join(entries).encode(), env=env)
    tree = git('write-tree', env=env).decode().strip()
    rev = git('-c', 'commit.gpgsign=false', 'commit-tree', tree, '-p', parent,
              '-F', str(message), env=env).decode().strip()
    paths = set(git('diff', '--name-only', '--no-renames', '-z', parent, rev).decode().split('\0')) - {''}
    if not paths or not paths <= edits.keys():
        raise ValueError('candidate changed unexpected paths')
    return Tree(rev), paths


def patch(tmp, parent, rev):
    p = tmp / 'delta'
    p.write_bytes(git('diff', '--no-ext-diff', '--no-textconv', '--no-renames', '--full-index',
                      '--binary', parent, rev))
    (tmp / 'commit').write_bytes(git('cat-file', 'commit', rev))
    return p


INFRA = re.compile(r'out of memory|memory cap|no space left|not installed|not found in .*PATH|command not found|'
                   r'not a commit of origin/main|no test ran|no-test-matched|NOTHING WAS COMPILED|'
                   r'could not (?:resolve host|download|fetch)|failed to (?:download|get .* as a dependency)|'
                   r'cannot find module|ERR_MODULE_NOT_FOUND|connection (?:refused|timed out)|'
                   r'stopped by the machine|signal: 9|SIGKILL|lock file .*needs to be updated|'
                   r'couldn.t read .*?(?:artifacts/|No such file)|no such file or directory \(os error 2\)', re.I)
LOC = re.compile(r'([^\s(]+?\.(?:rs|lean|[cm]?js|tsx?|py|sh))[:(](\d+)(?:[:,]\d+)?')
ERR = re.compile(r'^(?:error(?:\[\w+\])?:|.*?:\d+(?::\d+)?: error|.*?\(\d+,\d+\): error|'
                 r'AssertionError|SyntaxError|TypeError|.*panicked at|.*: trailing whitespace|.*: new blank line)')


def result(rc, log, engine, tests=()):
    text = re.sub(r'\x1b\[[0-9;]*m', '', log)
    lines = text.strip().splitlines()
    end = lines[-1] if lines else ''
    desk = engine == 'desk'
    # Failed generation may include diagnostics from a dependency. The selected
    # Cargo check itself has not run and those diagnostics are not its verdict.
    if rc and (blocked := next((l for l in reversed(lines) if 'emission unavailable' in l.lower()), None)):
        return 2, blocked
    if (desk and end != f'check: END {"green" if rc == 0 else "red"} exit {rc}') or (
            not desk and end != f'lb: END {rc}') or rc < 0 or rc >= 124:
        cause = next((l for l in lines if l.startswith(('fatal:', 'error:', 'check: builder lacks', 'lb: could not'))), None)
        return 2, cause or next((l for l in reversed(lines[:-1]) if l.strip() and not l.startswith(('lb: exit', 'check: END'))), end or 'builder did not answer')
    if not desk and 'change: candidate ready' not in lines:
        return 2, next((l for l in reversed(lines) if not l.startswith('lb:')), 'candidate could not be prepared')
    if desk and 'artifacts main has not emitted yet are sent' in text:
        return 2, 'desk substituted local artifacts'
    if not rc:
        if not desk and 'change: run ' not in text:
            return 2, 'no selected check ran'
        if 'NOTHING WAS COMPILED' in text:
            return 2, 'the desk compiled none of the changed files'
        for name in tests:
            if not re.search(r'^test ' + re.escape(name) + r' \.\.\. ok\s*$', text, re.M):
                return 2, 'missing passing test ' + name
        if re.search(r'^(?:ℹ|#) (?:pass|tests) 0$|^Ran 0 tests?\b|^test result: ok\. 0 passed;', text, re.M):
            return 2, 'no test ran'
        return 0, ''
    if reason := next((l for l in lines if INFRA.search(l)), None):
        return 2, reason
    for i, line in enumerate(lines):
        if 'build failed' in line or 'could not compile' in line or line.startswith(('lb:', 'check:')):
            continue
        if m := re.match(r'^(.*?): line (\d+): (.*syntax error.*)', line):
            return 1, f'{m[1]}:{m[2]} {m[3]}'
        if ERR.search(line):
            excerpt = lines[max(0, i-2):i+10]
            loc = LOC.search('\n'.join(lines[i:i+10])) or LOC.search('\n'.join(excerpt))
            if loc:
                return 1, f'{loc[1]}:{loc[2]} {line.strip()} ' + ' '.join(lines[i+1:i+3]).strip()
            if m := re.match(r'^(.+?:\d+): (?:trailing whitespace|new blank line)', line):
                return 1, line
            if m := re.search(r'File "([^"]+)", line (\d+)', '\n'.join(reversed(lines[max(0, i-12):i]))):
                return 1, f'{m[1]}:{m[2]} {line}'
    if re.search(r'^check-artifacts .* [1-9]\d* to fix', text, re.M):
        return 1, next(l for l in lines[lines.index('change: candidate ready')+1:] if not l.startswith('change:'))
    return 2, ' | '.join(l for l in lines[-9:] if l.strip() and not l.startswith(('lb: END', 'check: END')))[:550]


def run(argv, engine, log, tests=()):
    lines, queued = [], False
    with log.open('w') as out, subprocess.Popen(argv, text=True, errors='replace', env=dict(os.environ, DWW_PINNED_CHANGE='1'),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        for line in p.stdout:
            out.write(line)
            out.flush()
            lines.append(line)
            if m := re.search(r'(\d+) calls ahead', line):
                ahead = int(m[1])
                width = re.search(r'runs (\d+) jobs', line)
                slots = int(width[1]) if width else 1
                # lb reports the line and its width, but no runtimes. A short
                # gate normally takes tens of seconds, not its three minute cap.
                seconds = 25 if '--quick' in argv else 600
                say(f'{engine}: {ahead} waiting ahead, about {(ahead // slots + 1) * seconds}s at {seconds}s/job, {slots} slots')
                queued = True
            elif m := re.search(r'number (\d+) of .*?; about (\d+) min', line):
                say(f'{engine}: {int(m[1])-1} waiting ahead, about {m[2]} min')
                queued = True
            elif not queued and line.startswith(('change: preparing', 'check: cargo ', 'check: ticket ', 'check: you asked exactly')):
                if not line.startswith('check: ticket ') or 'runs for both' in line:
                    say(f'{engine}: 0 waiting ahead, starting now' if 'runs for both' not in line else line.strip())
                    queued = True
            if line.startswith('lb: lane '):
                say(line.split(', base ')[0] + ' (preparing the candidate)')
            if line.startswith(('lb: every box', 'lb: exit ', 'check: ticket ', 'check: asked on ', 'change: run ',
                                'check-artifacts ', 'test result:')):
                say(line.rstrip()[:350])
    say(f'log {log}')
    return result(p.returncode, ''.join(lines), engine, tests)


def expected(job):
    """Exact names, including top-level tests and tests with an environment."""
    a = job.args
    if '--exact' not in a:
        return ()
    if a[0] == 'test':
        return a[5 if a[3:4] == ('--features',) else 3:a.index('--')]
    if a[:2] == ('cargo', 'test'):
        start = a.index('--') + 1
        return a[start:next(i for i in range(start, len(a)) if a[i].startswith('-'))]
    return ()


def pool(tmp, parent, rev, jobs, lane, log):
    # A unique name prevents a previous lb overlay (or a simultaneous call) leaking in.
    workspace = lane[:48] + '-change-' + secrets.token_hex(6)
    prefix = '.lb/' + workspace
    cmd = ['set -eo pipefail', 'echo change: preparing',
           'export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$PWD"',
           f'git cat-file -e {parent}^{{commit}} 2>/dev/null || git fetch -q --no-tags origin main',
           f'git read-tree {parent}',
           f'git apply --cached --whitespace=nowarn {prefix}/delta',
           f'test "$(git hash-object -w -t commit --stdin < {prefix}/commit)" = {rev}',
           f'test "$(git write-tree)" = "$(git rev-parse {rev}^{{tree}})"',
           ]
    gate_only = all(j.args[0] == 'scripts/check-artifacts' for j in jobs)
    if gate_only:
        # The gate reads its commit alone. Avoid rewriting the warm source tree
        # and checking every file a second time after a fast-forward race.
        cmd.append(f'git show {rev}:scripts/check-artifacts > {prefix}/checker')
    else:
        cmd += [f'git diff --binary --full-index --no-renames HEAD {rev} | git apply --allow-empty --whitespace=nowarn',
                f'git diff --exit-code --stat {rev} --',
                f'git update-ref --no-deref HEAD {rev}']
    cmd.append('echo change: candidate ready')
    quick, npm = True, set()
    for job in jobs:
        if job.args[0] in ('cargo', 'scripts/emit-all') or (job.args[0] == 'lake' and len(job.args) > 4):
            quick = False
        if job.npm:
            d = 'dreggference/web'
            if d not in npm:
                cmd.append(f'(cd {d} && if test -f package-lock.json; then npm ci --ignore-scripts --no-fund --no-audit; fi)')
                npm.add(d)
        command = shlex.join((('env', *job.env) if job.env else ()) + job.args)
        if job.args[0] == 'cargo':
            command = 'scripts/emit-all --guard -- ' + command
        if gate_only:
            command = f'python3 {prefix}/checker {rev}'
        cmd += ['echo ' + shlex.quote('change: run ' + str(job)), f'(cd {shlex.quote(job.cwd)} && {command})']
    overlay = tmp / 'overlay' / prefix
    overlay.mkdir(parents=True, exist_ok=True)
    for f in ('delta', 'commit'):
        (overlay / f).write_bytes((tmp / f).read_bytes())
    argv = ['lb', 'run', '--lane', workspace, '--overlay', str(tmp / 'overlay')]
    tests = [name for j in jobs for name in expected(j)]
    answer = run(argv + (['--quick'] if quick else []) + ['--', '\n'.join(cmd)], 'lb', log, tests)
    # Only release a completed call. A lost connection can still have a live waiter.
    transcript = log.read_text()
    if answer[0] == 0:
        if transcript.count('\nchange: run ') != len(jobs):
            answer = 2, 'incomplete pool output'
        if any(j.args[0] == 'scripts/check-artifacts' for j in jobs) and not re.search(
                r'^check-artifacts ' + rev[:7] + r'[a-f0-9]*: .* 0 to fix$', transcript, re.M):
            answer = 2, 'artifact verdict missing for ' + rev[:12]
        if any(j.args[:2] == ('node', '--test') for j in jobs) and not re.search(
                r'^(?:ℹ|#) pass [1-9]\d*$', transcript, re.M):
            answer = 2, 'missing Node test count'
    if re.search('^lb: exit ', transcript, re.M):
        # lb may have prepared a second private copy for a spill. Only drop
        # workspaces of this single, completed invocation.
        hosts = set(re.findall(r'^lb: (?:lane [^ ]+ on |exit \d+ in \d+s \(on )([\w.-]+)', transcript, re.M))
        if len(hosts) > 1:
            for host in hosts:
                subprocess.run(['lb', 'drop', '--lane', workspace, '--box', host], stdout=subprocess.DEVNULL)
        else:
            subprocess.run(['lb', 'drop', '--lane', workspace], stdout=subprocess.DEVNULL)
    return answer


def check(tmp, lane, parent, tree, jobs, logs):
    rev = tree.commit
    patch(tmp, parent, rev)
    pool_jobs = [j for j in jobs if j.engine == 'lb']
    desk_jobs = [j for j in jobs if j.engine == 'desk']

    def desk():
        for i, job in enumerate(desk_jobs):
            args = list(job.args)
            tests = expected(job)
            argv = [sys.executable, '-B', 'scripts/check.py', args[0], '--lane', lane, '--at', parent,
                    '--patch', str(tmp / 'delta'), *args[1:]]
            answer = run(argv, 'desk', logs / f'desk-{i}.log', tests)
            if answer[0]:
                return answer
        return 0, ''

    with concurrent.futures.ThreadPoolExecutor(2) as executor:
        running = [executor.submit(desk)] if desk_jobs else []
        if pool_jobs:
            running.append(executor.submit(pool, tmp, parent, rev, pool_jobs, lane, logs / 'lb.log'))
        if not running:
            raise ValueError('nothing selected')
        answers = [r.result() for r in running]
    return min(answers, key=lambda r: {1: 0, 2: 1, 0: 2}[r[0]])


def quick_look(rev, changed, logs):
    """Only a complete quick-look red can stop a build. The candidate lives in Git."""
    if not any(f.endswith('.rs') or Path(f).name in ('Cargo.toml', 'Cargo.lock') for f in changed):
        return False
    try:
        proc = subprocess.run(['lb', 'look', '--candidate', rev], capture_output=True, text=True, timeout=10)
    except (OSError, subprocess.TimeoutExpired) as e:
        say(f'look: unavailable ({e}), continuing checks')
        return False
    report = proc.stderr + proc.stdout
    (logs / 'look.log').write_text(report)
    say(report.strip())
    return proc.returncode == 1 and proc.stdout.rstrip().endswith('\nlook: this cannot compile')


def execute(args):
    root = Path(git('rev-parse', '--show-toplevel').decode().strip())
    name = args.lane or os.getenv('SWARM_LANE') or os.getenv('LB_LANE')
    paths = args.files
    if not paths and not args.copies:
        name, paths = lane_files(name, root)
    name = name or ('change-' + str(os.getpid()))
    if not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.-]{0,119}', name):
        raise ValueError('invalid lane name')
    sources = {}
    for disk, f in [(f, f) for f in paths] + args.copies:
        p = Path(os.path.abspath(f))
        if not p.parent.resolve().is_relative_to(root) or p.parent.resolve() != p.parent:
            raise ValueError('path outside checkout or through symlink: ' + f)
        rel = str(p.relative_to(root))
        if rel in sources or '.git' in p.parts or any(c in rel for c in '\n\r\t'):
            raise ValueError('invalid or repeated path ' + f)
        sources[rel] = Path(os.path.abspath(disk))
        if f != disk and not sources[rel].is_file():
            raise ValueError('missing copy ' + disk)
    os.chdir(root)
    start = git('rev-parse', '--verify', '--end-of-options', args.base + '^{commit}').decode().strip()
    before = Tree(start)
    edits = {}
    for f, disk in sources.items():
        if f not in before.files and subprocess.run(['git', 'check-ignore', '-q', '--', f]).returncode == 0:
            raise ValueError(f'{f} is ignored. Name the emitter instead')
        value = read(disk)
        if not value and f not in before.files:
            raise ValueError('no such file ' + f)
        if value != before.files.get(f):
            edits[f] = value
    if not edits:
        raise ValueError('no edits relative to ' + args.base)
    home = Path.home() / 'claude-tmp' / name
    home.mkdir(parents=True, exist_ok=True)
    inputs = {f: edits.get(f, before.files.get(f)) for f in sources}
    parent = main_tip()
    with tempfile.TemporaryDirectory(dir=home, prefix='change-') as scratch:
        tmp = Path(scratch)
        msg = tmp / 'message'
        msg.write_text((args.message or 'Update ' + ', '.join(sorted(edits))[:120]) + '\n')
        for attempt in range(12):
            tree, changed = candidate(tmp, parent, before, edits, msg)
            rev = tree.commit
            say(f'main {parent[:12]}, candidate {rev[:12]}\n' + '\n'.join('  ' + f for f in sorted(changed)))
            selected, notes = plan(tree, parent, changed)
            if attempt:
                jobs = retry_jobs(previous, selected, old_tree, tree)
                say(f'main advanced, reusing {len(selected) - len(jobs)} unchanged checks')
            else:
                jobs = selected.copy()
                for note in notes:
                    say('  ' + note)
            previous, old_tree = selected, tree
            gate = Job('lb', ('scripts/check-artifacts', rev))
            if args.land and gate not in jobs:
                jobs.append(gate)
            for job in jobs:
                say('  ' + str(job))
            if args.plan:
                return 2, 'plan only, no checks requested'
            logs = home / ('change-log-' + rev[:12] + '-' + secrets.token_hex(3))
            logs.mkdir()
            if quick_look(rev, changed, logs):
                return 1, f'quick Rust diagnostic, see {logs / "look.log"}'
            status, reason = check(tmp, name, parent, tree, jobs, logs)
            if status or not args.land:
                return status, reason or f'checked {rev[:12]} on {parent[:12]}'
            if any(read(sources[f]) != value for f, value in inputs.items()):
                raise ValueError('an input changed during the check. Nothing pushed')
            say(f'pushing {rev[:12]} to origin/main')
            push = subprocess.run(['git', 'push', '--porcelain', 'origin', rev + ':refs/heads/main'],
                                  capture_output=True, text=True)
            (logs / 'push.log').write_text(push.stdout + push.stderr)
            if push.returncode == 0:
                return 0, 'landed ' + rev + ' on origin/main'
            say(f'push log {logs / "push.log"}')
            tip = main_tip()
            if subprocess.run(['git', 'merge-base', '--is-ancestor', rev, tip]).returncode == 0:
                return 0, 'landed ' + rev + ' on origin/main'
            if tip == parent or not re.search('rejected|non-fast-forward|fetch first|cannot lock ref', push.stdout + push.stderr):
                raise ValueError('push failed: ' + (push.stderr or push.stdout)[-450:])
            before, parent = Tree(parent), tip
            # Reapply only the checked delta to the new parent, never read the shared index.
            edits = {f: tree.files.get(f) for f in changed}
        raise ValueError('main advanced on twelve pushes. Last candidate ' + rev)


def main(argv):
    p = argparse.ArgumentParser(prog='scripts/check.py change', description=__doc__,
            usage='%(prog)s [land] [FILE...] [--plan] [--lane NAME] [--base REV] [--as COPY PATH] [-m MESSAGE]',
            epilog='land checks and pushes named files on origin/main using a private index.')
    p.add_argument('--plan', action='store_true', help='list checks without running or pushing')
    p.add_argument('--lane', help='bus name, defaults to the current lane')
    p.add_argument('--base', default='HEAD', help='revision the files were edited from')
    p.add_argument('--as', dest='copies', default=[], nargs=2, action='append', metavar=('COPY', 'PATH'))
    p.add_argument('-m', '--message', help='commit subject')
    p.add_argument('files', metavar='FILE', nargs='*', help='files to check, defaults to your locked edits')
    land = argv[:1] == ['land']
    args = p.parse_intermixed_args(argv[1:] if land else argv)
    args.land = land
    start = time.monotonic()
    try:
        status, reason = execute(args)
    except (ValueError, OSError, subprocess.SubprocessError, KeyError, StopIteration, KeyboardInterrupt) as e:
        status, reason = 2, str(e) or type(e).__name__
    if args.plan and reason.startswith('plan only'):
        return 0
    say(f'{("green", "red", "no answer")[status]} ({time.monotonic()-start:.1f}s) {reason}')
    say(f'check: END {("green", "red", "no-verdict")[status]} exit {status}')
    return status
