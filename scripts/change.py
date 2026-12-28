# SPDX-License-Identifier: AGPL-3.0-or-later
"""Client of the check desk and lb. One immutable candidate, including for the push."""
import argparse
import concurrent.futures
import difflib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import random
import re
import registries
import secrets
import shlex
import subprocess
import sys
import tempfile
import threading
import time
import tomllib

from change_plan import ARTS, GATES, Job, Tree, git, plan, table, retry_jobs, cargo_package, cargo_roots, pool_cargo, INCREMENTAL, target_args


def pool_env(env):
    """A gate row's variables, as shell text for a pool box.

    Rows name Solana programs at the integrator's path. On the pool lbd has
    already set the variable of each, or left it unset where the lane changed
    that program: a path written here would hide that.
    """
    import integrator
    owner = {file or built: var for var, _, built, file, _ in integrator.SBF_IMAGES}
    out = []
    for item in env:
        var, _, value = item.partition('=')
        at = re.fullmatch(r'/\S+/dww-integ/sbf/current/([\w.-]+)', value)
        if not at:
            out.append(shlex.quote(item))
        elif at[1] not in owner:
            raise ValueError(f'{var} names {at[1]}, which the pool does not have')
        elif owner[at[1]] != var:
            out.append(f'{var}="${owner[at[1]]}"')
    return ' '.join(['env', *out, '']) if out else ''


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


def session_lane(bus):
    session = os.getenv('CODEX_THREAD_ID') or os.getenv('CLAUDE_SESSION_ID')
    names = [a['name'] for a in bus['agents'] if not a.get('ended_at') and session
             and (a.get('session') or '').split(':')[-1] == session]
    return names[0] if len(names) == 1 else None


def lane_files(name, root):
    bus = json.loads(subprocess.check_output(['cv', 'bus', 'overview', '--channel', 'dww', '--json']))
    if not name:
        name = session_lane(bus)
        if not name:
            raise ValueError('cannot identify your lane. Give --lane NAME or name the files')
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
        if registries.matches(path, ARTS) and not line.startswith(b'#'):
            return line.split(b'\t')[0]
        if registries.matches(path, GATES) and not line.startswith(b'#'):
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
                raise ValueError(f'{path}:{a+1} both edits touch the same rows. Reapply your edits over main with --base and --as')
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


def row_file(path):
    return Path(path).name == '.gitignore' or any(registries.matches(path, key) for key in (GATES, ARTS))


def three_way(path, old, ours, theirs):
    """Git's own merge of one file. Edits that touch or overlap need a person."""
    scratch = Path.home() / 'claude-tmp'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as d:
        names = []
        for name, value in (('ours', ours), ('old', old), ('main', theirs)):
            (Path(d) / name).write_bytes(git('cat-file', 'blob', value[1]))
            names.append(str(Path(d) / name))
        p = subprocess.run(['git', 'merge-file', '-p', *names], capture_output=True)
    if p.returncode:
        raise ValueError(f'{path} also changed on main, at the same lines. Prepare a clean copy from main and use --base REV --as COPY {path}')
    say(f'{path} also changed on main, elsewhere in the file: merged')
    return p.stdout


def merge(path, old, ours, theirs):
    if old == theirs or ours == theirs:
        return ours
    if old == ours:
        return theirs
    if not all((old, ours, theirs)) or len({old[0], ours[0], theirs[0]}) != 1:
        raise ValueError(f'{path} also changed on main. Prepare a clean copy from main and use --base REV --as COPY {path}')
    if not row_file(path):
        return old[0], git('hash-object', '-w', '--stdin', data=three_way(path, old, ours, theirs)).decode().strip()
    merged = registry(path, *(git('cat-file', 'blob', oid).splitlines(keepends=True)
                              for mode, oid in (old, ours, theirs)))
    return old[0], git('hash-object', '-w', '--stdin', data=merged).decode().strip()


def legacy_edit(path, before, value, current):
    """An in-flight copy can insert anywhere in a table that has since moved.
    Readers stay timeless. Only new edits expire, never rows already landed."""
    if not current or not value or not before:
        raise ValueError(f'{path}: keep the registration header')
    existing = git('cat-file', 'blob', current[1]).decode()
    if not existing.startswith(registries.MARKER):
        return merge(path, before, value, current)
    until = datetime.fromisoformat(existing.splitlines()[0].split()[-1])
    if datetime.now(timezone.utc) >= until:
        raise ValueError(f'{path}: add a file under {registries.DIRECTORY[path]} (scripts/split_registries.py --added)')
    old, new = (git('cat-file', 'blob', oid).decode() for _, oid in (before, value))
    added = registries.additions(old, new)
    merged = registry(path, [], added.encode().splitlines(True), existing.encode().splitlines(True))
    return current[0], git('hash-object', '-w', '--stdin', data=merged).decode().strip()


def redundant_excludes(before, now, edits):
    """An old --as copy may insert /output inside a block that moved to
    another directory. Only drop additions supplied by this very job edit."""
    ignore = '.gitignore'
    if not all(edits.get(f) and before.files.get(f) for f in (ARTS, ignore)):
        return False
    if before.files[ignore] == now.files.get(ignore) or edits[ignore][0] != before.files[ignore][0]:
        return False
    if not now.texts([ARTS]).get(ARTS, '').startswith(registries.MARKER):
        return False
    original = before.texts([ARTS, ignore])
    def more(path):
        return registries.additions(original[path], git('cat-file', 'blob', edits[path][1]).decode())
    try:
        added = set(more(ignore).splitlines())
        # emit-all supplies these in Git's info/exclude, including root products.
        generated = {'/' + output for output in registries.outputs(more(ARTS))}
        return bool(added) and added <= generated
    except ValueError:
        return False  # a deletion or replacement needs the usual three-way merge


def candidate(tmp, parent, before, edits, message, author=()):
    now = Tree(parent)
    entries = []
    for f, value in edits.items():
        if f == '.gitignore' and redundant_excludes(before, now, edits):
            say('  .gitignore additions supplied by the new job outputs')
            continue
        # The migration itself uses the ordinary merge. Later appends can
        # come from a pre-migration --base even on the last push retry.
        fn = legacy_edit if f in (GATES, ARTS) and any(
            path != f and registries.matches(path, f) for path in now.files) else merge
        new = fn(f, before.files.get(f), value, now.files.get(f))
        if new != now.files.get(f):
            mode, blob = new or ('0', '0' * 40)
            entries.append(f'{mode} {blob}\t{f}\0')
    if not entries:
        raise ValueError('no changes to these files against main')
    env = dict(os.environ, GIT_INDEX_FILE=str(tmp / 'index'), **dict(author))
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


def result(rc, log, engine, tests=(), rows=False):
    text = re.sub(r'\x1b\[[0-9;]*m', '', log)
    lines = text.strip().splitlines()
    end = lines[-1] if lines else ''
    desk = engine == 'desk'
    # Failed generation may include diagnostics from a dependency. The selected
    # Cargo check itself has not run and those diagnostics are not its verdict.
    if rc and (blocked := next((l for l in reversed(lines) if 'emission unavailable' in l.lower()), None)):
        return 2, blocked
    # A completed Lean diagnostic remains actionable when the quick limit
    # expired later, during a sibling build.
    if not desk and rc in (124, 137) and end == f'lb: END {rc}' and 'change: candidate ready' in lines:
        for line in lines:
            if re.match(r'^error: .*\.lean:\d+:\d+:', line) and not INFRA.search(line):
                return 1, line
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
        # A row for a test that main has asks about main, so nothing of the change is in the build.
        if 'NOTHING WAS COMPILED' in text and not (rows and tests):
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


# Set by landing.py: told of each call of lb, with the event that its box has begun it.
on_call = None


def run(argv, engine, log, tests=(), rows=False):
    lines, queued = [], False
    say(f'log {log}')
    with log.open('w') as out, subprocess.Popen(argv, text=True, errors='replace', env=dict(os.environ, DWW_PINNED_CHANGE='1'),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        begun = threading.Event()
        if engine == 'lb' and on_call:
            threading.Thread(target=on_call, args=(p, begun), daemon=True).start()
        for line in p.stdout:
            if line.startswith('change: preparing'):
                begun.set()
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
            if line.startswith(('lb: every box', 'lb: another call', 'lb: exit ', 'check: ticket ', 'check: asked on ', 'change: run ',
                                'check-artifacts ', 'test result:')):
                say(line.rstrip()[:350])
    return result(p.returncode, ''.join(lines), engine, tests, rows)


def expected(job):
    return filters(job) if '--exact' in job.args else ()


def filters(job):
    """Cargo filters, including top-level tests and tests with an environment."""
    a = job.args
    if a[0] == 'test':
        return a[5 if a[3:4] == ('--features',) else 3:a.index('--')]
    if a[:2] == ('cargo', 'test'):
        start = a.index('--') + 1
        return a[start:next((i for i in range(start, len(a)) if a[i].startswith('-')), len(a))]
    return ()


def quick_limit(log):
    # A disconnect, a compiler diagnostic or an incomplete ticket is never retried.
    if re.search(r'^error: .*\.lean:\d+:\d+:', log, re.M):
        return False
    return bool(re.search(r'^lb: END (124|137)\s*\Z', log, re.M) or
                (re.search(r'^error: lb: .*memory cap', log, re.M) and
                 re.search(r'^lb: END [1-9]\d*\s*\Z', log, re.M)))


TOGETHER = 'landing-together'  # the lane of --together (landing.py): one workspace of the pool for all its rounds


def workspace(lane):
    # lb accepts 2..80 characters. Keep existing lane assignments whenever possible.
    if 2 <= len(lane) <= 80:
        return lane
    return lane[:64] + '-' + hashlib.sha256(lane.encode()).hexdigest()[:12]


# Executed inside the lane workspace by lb. Keep generated outputs and compiler
# caches in place. Save source files by rename, preserving modes. What is put back
# gets the present time: with its old one Cargo would take the build of the candidate
# for a build of this file, and answer the next call with it.
#
# With `stand`, for the workspace of --together alone, the candidate stays when the
# call ends: a file that the next one has too keeps its time, and Cargo what it built
# of it. Nothing is trusted of what stands there, each call compares it with its own tree.
LAY = r"""
from pathlib import Path
import os, subprocess, sys, tarfile, shutil
here, rev = Path(__file__).parent, sys.argv[1]
old, log = here / 'old', here / 'changed'
stand, stood = sys.argv[2:] == ['stand'], Path('.lb/stood')
if rev == 'restore':
    for name in reversed(log.read_bytes().decode().split('\0')[:-1] if log.exists() else []):
        f, saved = Path(name), old / name
        if saved.exists():
            saved.replace(f)
            os.utime(f)
        else:
            f.unlink(missing_ok=True)
    # Only this call's random upload directory, after all originals are back.
    if any(f.is_file() for f in old.rglob('*')):
        sys.exit('unrestored files in ' + str(old))
    shutil.rmtree(here)
    sys.exit()

def paths(*args):
    return set(subprocess.check_output(['git', *args, '-z']).decode().split('\0')) - {''}

if rev != 'lean':
    # Include edits left in the lane and any previously named new sources.
    os.environ.pop('GIT_INDEX_FILE', None)
    changed = paths('diff', '--name-only', '--no-renames', rev)
    changed.update(f for f in paths('ls-files', '--others', '--exclude-standard')
                   if not f.startswith('.lb/') and (f.endswith(('.rs', '.lean', '/Cargo.toml'))
                   or (f.startswith(('scripts/artifacts.d/', 'scripts/gates.d/')) and f.endswith('.tsv'))))
    tracked = paths('ls-tree', '-r', '--name-only', rev)
    if stand and stood.exists():
        changed.update(f for f in stood.read_text().split('\0')[:-1] if f not in tracked and Path(f).exists())
    # git diff sees files absent from the index as deleted, even if an
    # untracked file of the same name already exists in the workspace.
    keep = sorted(changed & tracked)
    if keep:
        subprocess.run(['git', '--literal-pathspecs', 'archive', '--format=tar', '-o', here / 'src',
                        rev, '--', *keep], check=True)
else:
    changed = set((here / 'paths').read_text().splitlines())
    keep = sorted(changed - set((here / 'gone').read_text().splitlines()))

def lay(name, data=None, mode=0):
    f = Path(name)
    if f.is_symlink() or f.resolve() != Path.cwd() / f or f.is_absolute() or '..' in f.parts:
        sys.exit('unsafe overlay path ' + name)
    if f.exists():
        if data is not None and f.read_bytes() == data and (f.stat().st_mode & 0o111) == (mode & 0o111):
            return
        if stand and data is None:
            return f.unlink()
        if not stand:
            saved = old / f
            saved.parent.mkdir(exist_ok=True, parents=True)
            f.replace(saved)
    with (stood if stand else log).open('ab') as out:
        out.write(name.encode() + b'\0')
    if data is not None:
        f.parent.mkdir(exist_ok=True, parents=True)
        new = here / 'new'
        new.write_bytes(data)
        new.chmod(0o755 if mode & 0o111 else 0o644)
        new.replace(f)

for name in changed - set(keep):
    lay(name)
if keep:
    with tarfile.open(here / 'src') as archive:
        seen = set()
        for member in archive:
            if member.isfile() and member.name in changed:
                lay(member.name, archive.extractfile(member).read(), member.mode)
                seen.add(member.name)
        if seen != set(keep):
            sys.exit('incomplete source archive')
"""


def lean_overlay(overlay, parent, rev, jobs):
    # No fetch or whole-repository diff on a quick worker. Send exact candidate
    # sources of the chosen modules and their imports, plus Lake configuration.
    tree = Tree(rev)
    paths = set().union(*(j.sources for j in jobs))
    paths.update(f for f in tree.files if Path(f).name in
                 ('lakefile.toml', 'lakefile.lean', 'lean-toolchain', 'lake-manifest.json'))
    paths.update(f for f in git('diff', '--name-only', '--no-renames', '-z', parent, rev).decode().split('\0')
                 if f.endswith('.lean'))
    (overlay / 'paths').write_text('\n'.join(sorted(paths)))
    (overlay / 'gone').write_text('\n'.join(sorted(paths - tree.files.keys())))
    git('--literal-pathspecs', 'archive', '--format=tar.gz', '-o', str(overlay / 'src'), rev, '--',
        *sorted(paths & tree.files.keys()))


def cargo_input(job, section):
    """Reject missing, ambiguous and mismatched evidence. An extra control
    line in the output of the generator or test must never grant reuse."""
    if job.args[0] != 'cargo' or job.env or not section.startswith(str(job) + '\n'):
        return None
    lines = re.findall(r'^change: cargo inputs (.*)$', section, re.M)
    if len(lines) != 1 or not (m := re.fullmatch(r'(run|reuse) ([a-f0-9]{64})', lines[0])):
        return None
    return m.groups()


def cargo_receipts(jobs, logs):
    """Only called after the preceding plan passed, within one land."""
    log = logs / 'lb.log'
    if not log.is_file() or not any(j.args[0] == 'scripts/emit-all' for j in jobs):
        return {}
    # check() sends Lean jobs to logs/lean in mixed plans.
    pool_jobs = [j for j in jobs if j.engine == 'lb' and j.args[0] != 'lake']
    sections = log.read_text().split('\nchange: run ')[1:]
    if len(sections) != len(pool_jobs):
        return {}
    return {j: evidence[1] for j, part in zip(pool_jobs, sections)
            if (evidence := cargo_input(j, part))}


def retained(job, section):
    """A receipt is no substitute for the first round's passing test lines."""
    return bool(job.prior_inputs and cargo_input(job, section) == ('reuse', job.prior_inputs))


def pool(tmp, parent, rev, jobs, lane, log):
    # Only the upload is ephemeral. lb keeps the lane's compiler state and box.
    prefix = '.lb/change-' + secrets.token_hex(8)
    payload = tmp / prefix
    overlay = payload / prefix
    overlay.mkdir(parents=True, exist_ok=True)
    cmd = ['set -eo pipefail', 'echo change: preparing',
           'export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$PWD"']
    lean_only = all(j.args[0] == 'lake' for j in jobs)
    gate_only = all(j.args[0] == 'scripts/check-artifacts' for j in jobs)
    if lean_only:
        lean_overlay(overlay, parent, rev, jobs)
    else:
        cmd += [f'export GIT_INDEX_FILE="$PWD/{prefix}/index"',
                f'git cat-file -e {parent}^{{commit}} 2>/dev/null || git fetch -q --no-tags origin main',
                f'git read-tree {parent}',
                f'git apply --cached --whitespace=nowarn {prefix}/delta',
                f'test "$(git hash-object -w -t commit --stdin < {prefix}/commit)" = {rev}',
                f'test "$(git write-tree)" = "$(git rev-parse {rev}^{{tree}})"']
    if gate_only:
        cmd += [f"trap 'rm -f {prefix}/{{checker,delta,commit,index,run.sh}}; rmdir {prefix}' EXIT",
                f'git show {rev}:scripts/check-artifacts > {prefix}/checker']
    else:
        (overlay / 'lay.py').write_text(LAY)
        cmd += ['exec 9>.lb/change.lock', 'flock 9',
                f"trap 'python3 {prefix}/lay.py restore || exit 2' EXIT",
                f'python3 {prefix}/lay.py ' + ('lean' if lean_only else rev) + (' stand' if lane == TOGETHER else '')]
    cmd.append('echo change: candidate ready')
    quick, npm = True, set()
    emitting = any(j.args[0] == 'scripts/emit-all' for j in jobs)
    for job in jobs:
        if job.args[0] in ('cargo', 'scripts/emit-all') or 'WEB_BUILD_TOOLS=1' in job.env:      # that gate builds the wallet
            quick = False
        if job.npm:
            d = 'dreggference/web'
            if d not in npm:
                cmd.append(f'(cd {d} && if test -f package-lock.json; then npm ci --ignore-scripts --no-fund --no-audit; fi)')
                npm.add(d)
        command = pool_env(job.env) + shlex.join(job.args)
        if job.args[0] == 'cargo':
            if emitting and not job.env:
                command = shlex.join(('scripts/emit-all', '--change-cargo', job.prior_inputs or '-', *job.args[1:]))
            else:
                command = 'scripts/emit-all --guard -- ' + command
        if job.args[0] == 'lake':                             # Lake's Git works in the packages, which are not of the candidate's index
            command = 'env -u GIT_INDEX_FILE ' + command
        if gate_only:
            command = f'python3 {prefix}/checker {rev}'
        cmd += ['echo ' + shlex.quote('change: run ' + str(job)), f'(cd {shlex.quote(job.cwd)} && {command})']
    for f in ('delta', 'commit'):
        (overlay / f).write_bytes((tmp / f).read_bytes())
    # A landing with hundreds of tests is longer than one argument may be (128 KB).
    (overlay / 'run.sh').write_text('\n'.join(cmd) + '\n')
    script = f'bash {prefix}/run.sh'
    argv = ['lb', 'run', '--lane', workspace(lane), '--overlay', str(payload)]
    # Conditional commands are checked in their own section below: either
    # the guard confirmed equality or every expected test must pass again.
    tests = [name for j in jobs if not j.prior_inputs for name in expected(j)]
    answer = run(argv + (['--quick'] if quick else []) + ['--', script], 'lb', log, tests)
    transcript = log.read_text()
    if quick and any(j.args[0] == 'lake' for j in jobs) and quick_limit(transcript):
        say('lb: Lean exceeded the quick limit, continuing in the ordinary queue')
        log.rename(log.with_suffix('.quick.log'))
        say(f'quick log {log.with_suffix(".quick.log")}')
        answer = run(argv + ['--', script], 'lb', log, tests)
        transcript = log.read_text()
    if answer[0] == 0:
        sections = transcript.split('\nchange: run ')[1:]
        for job, section in zip(jobs, sections):
            if retained(job, section):
                say(f'reusing verified Cargo results for {cargo_package(job)}')
                continue
            for name in expected(job):
                if not re.search(r'^test ' + re.escape(name) + r' \.\.\. ok\s*$', section, re.M):
                    return 2, 'missing passing test ' + name
        if len(sections) != len(jobs):
            answer = 2, 'incomplete pool output'
        if any(j.args[0] == 'scripts/check-artifacts' for j in jobs) and not re.search(
                r'^check-artifacts ' + rev[:7] + r'[a-f0-9]*: .* 0 to fix$', transcript, re.M):
            answer = 2, 'artifact verdict missing for ' + rev[:12]
        if any(j.args[:2] == ('node', '--test') for j in jobs) and not re.search(
                r'^(?:ℹ|#) pass [1-9]\d*$', transcript, re.M):
            answer = 2, 'missing Node test count'
    return answer


def published(parent):
    """Newest complete producer or desk generation on this main. The worker
    still has to verify/install the *candidate's* files before invoking Cargo."""
    from check import SSH, I, BASE
    try:
        records = subprocess.check_output([*SSH, f'for f in {I.ROOTS["hbox"]}/loop/emitted.json '
            f'{BASE}/gens/rust-*/emitted.json; do if test -s "$f"; then cat "$f"; echo; fi; done'],
            text=True, timeout=12, stderr=subprocess.DEVNULL)
    except (OSError, subprocess.SubprocessError):
        return None
    stamps = []
    for line in records.splitlines():
        try:
            record = json.loads(line)
        except ValueError:
            continue
        if (isinstance(record, dict) and re.fullmatch('[0-9a-f]{40}', str(record.get('commit'))) and
                re.fullmatch('[0-9a-f]{64}', str(record.get('verified'))) and
                not record.get('deferred')):
            stamps.append(record['commit'])
    valid = []
    for oid in set(stamps):
        if not subprocess.run(['git', 'merge-base', '--is-ancestor', oid, parent],
                              stderr=subprocess.DEVNULL).returncode:
            valid.append((int(git('rev-list', '--count', oid + '..' + parent)), oid))
    return min(valid)[1] if valid else None


def outputs(rev):
    return {path: row[0] for line in registries.at('.', rev, ARTS).splitlines()
            if line and not line.startswith(('#', 'name\t')) and len(row := line.split('\t')) == 8
            for path in row[5].split()}


def warm(lane):
    """Read lb's own incrementality marker. No slot or new workspace for a probe."""
    try:
        lane = workspace(lane)
        where = subprocess.check_output(['lb', 'where', '--path', '--lane', lane],
                                        timeout=5, text=True, stderr=subprocess.DEVNULL).strip()
        host, _, root = where.partition(':')
        if not re.fullmatch(r'[a-zA-Z0-9][a-zA-Z0-9.-]*', host) or root != '/srv/ws/dww/lanes/' + lane:
            return False
        return not subprocess.run(['ssh', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=4', host,
                                   'test -d ' + shlex.quote(root + '/target/lb-incremental')],
                                  timeout=6, capture_output=True).returncode
    except (OSError, subprocess.SubprocessError):
        return False


def route(jobs, lane, before=()):
    """What the desk has answered in the round before stays with the desk: that round may itself have made the lane's workspace warm,
    and the same question sent to the pool would count as a new one."""
    sticky = os.getenv('LB_STICKY') == '1'
    candidates = {j for j in jobs if j.engine == 'desk' and (sticky or j.args[1] in INCREMENTAL) and j not in before}
    if not candidates:
        return jobs
    if sticky:
        say('Rust: LB_STICKY requested the lane workspace')
    elif not warm(lane):
        say('Rust: no warm incremental workspace found, using the desk')
        return jobs
    else:
        say('Rust: using the incremental workspace of ' + workspace(lane))
    return [pool_cargo(j) if j in candidates else j for j in jobs]


def desk_errors(base):
    """Read compiler diagnostics from desk generations pinned to this emission."""
    from check import BASE, HOSTS, THERE, ours
    query = """import json, pathlib, sys
for path in sorted(pathlib.Path(sys.argv[1]).glob('rust-*-' + sys.argv[2][:9] + '.json'), reverse=True):
    try:
        d = json.loads(path.read_bytes())
    except (OSError, ValueError):
        continue
    if d.get('commit') == sys.argv[2] and d.get('matched'):
        if d.get('red'):
            print(str(d.get('errors', ''))[:8192])
        break"""

    def read(host):
        root = BASE if host == 'hbox' else Path(THERE[host]['at'])
        command = shlex.join(['python3', '-c', query, str(root / 'gens'), base])
        try:
            return subprocess.check_output([*HOSTS[host][:-1], command], text=True,
                                           timeout=5, stderr=subprocess.DEVNULL)
        except (OSError, subprocess.SubprocessError):
            return ''

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        return '\n'.join(pool.map(read, [h for h in HOSTS if h == 'hbox' or ours(h)]))


def obsolete(base, parent, diagnostic, roots=('',)):
    """A red in a source superseded on main needs the current candidate."""
    if not diagnostic:
        return None
    changed = set(git('diff', '--no-renames', '--name-only', '-z', base, parent).decode().split('\0'))
    for path, line in LOC.findall(diagnostic):
        path = path.removeprefix('/w/dww/').removeprefix('./')
        if path in changed and path.startswith(roots):
            return f'{path}:{line}'
    return None


def rust_base(tmp, parent, tree, jobs):
    """Backport the exact delta, never the main-based file contents. Only a
    check can use this commit. The registry gate and push keep their own tree."""
    if not jobs or not registries.paths(tree.files, ARTS):
        return None, ''
    base = published(parent)
    if not base or base == parent:
        return None, ''
    wanted = outputs(tree.commit)
    missing = wanted.keys() - outputs(base).keys()
    if not missing:
        return None, ''
    roots = tuple(root for crate in {cargo_package(j) for j in jobs} for root in cargo_roots(tree, crate))
    # Runtime artifacts can live outside the dependency crate (e.g. SBF).
    declared = set()
    for text in tree.texts(root + 'Cargo.toml' for root in roots).values():
        metadata = tomllib.loads(text).get('package', {}).get('metadata', {}).get('artifacts', {})
        declared.update(metadata.get('run', []))
    needed = {wanted[f] for f in missing if f.startswith(roots) or wanted[f] in declared}
    if not needed:
        return None, ''
    pending = ', '.join(sorted(needed))
    if location := obsolete(base, parent, desk_errors(base), roots):
        say(f'Rust: verified {base[:12]} failed at {location}, changed since. '
            f'Checking main with keyed emission for {pending}')
        return None, pending
    delta = patch(tmp, parent, tree.commit)
    files = set(git('diff', '--no-renames', '--name-only', '-z', parent, tree.commit).decode().split('\0')) - {''}
    env = dict(os.environ, GIT_INDEX_FILE=str(tmp / 'verified-index'))
    try:
        additions = b'\n'.join(line for line in delta.read_bytes().splitlines()
                               if line.startswith(b'+') and not line.startswith(b'+++ '))
        if any(Path(f).name.encode() in additions for f in missing if wanted[f] in needed):
            raise ValueError('the edit names an unpublished file')
        git('read-tree', base, env=env)
        git('apply', '--cached', '--whitespace=nowarn', str(delta), env=env)
        oid = git('write-tree', env=env).decode().strip()
        rev = git('-c', 'commit.gpgsign=false', 'commit-tree', oid, '-p', base, '-m', 'Check on emitted base',
                  env=env).decode().strip()
        applied = Tree(rev)
        checks, _ = plan(applied, base, files)
        available = set(checks) | {pool_cargo(j) for j in checks if j.engine == 'desk'}
        if any(job not in available for job in jobs):
            raise ValueError('test targets changed')
    except ValueError as exc:
        say(f'Rust needs newer sources ({str(exc)[:160]}), requesting keyed emission for {pending}')
        return None, pending
    note = base_note(base, parent)
    say(note + f' (awaiting {pending})')
    return (base, applied, note), pending


def base_note(base, parent):
    behind = git('rev-list', '--count', base + '..' + parent).decode().strip()
    return f'Rust over verified {base[:12]}, {behind} commits behind main {parent[:12]}, newer main files not covered'


def rust_jobs(jobs):
    # When this change itself affects an emitter, consumers must run with
    # the new bytes in the very same workspace.
    if any(j.args[0] == 'scripts/emit-all' for j in jobs):
        return []
    return [j for j in jobs if j.engine == 'desk' or j.args[0] == 'cargo']


def check(tmp, lane, parent, tree, jobs, logs, verified=None):
    # Give Lean a quick slot even in mixed changes. Never spend an ordinary
    # build on the remaining checks after a real Lean error.
    leans = [j for j in jobs if j.args[0] == 'lake']
    if leans and len(leans) < len(jobs):
        lean_dir = logs / 'lean'
        lean_dir.mkdir()
        status, reason = run_jobs(tmp, lane, parent, tree, leans, lean_dir)
        if status:
            return status, reason
        jobs = [j for j in jobs if j not in leans]
    builds = rust_jobs(jobs)
    fallback, pending = rust_base(tmp, parent, tree, builds)
    if fallback:
        base, applied, note = fallback
        status, reason = run_jobs(tmp, lane, base, applied, builds, logs)
        # A follower may not have checked the crate yet, or only its library.
        # Revisit a finished red only when the diagnostic points at stale code.
        if status == 1 and (location := obsolete(base, parent, reason)):
            say(f'Rust: {location} changed since {base[:12]}. Checking main with keyed emission for {pending}')
            main_dir = logs / 'current'
            main_dir.mkdir()
            return current(tmp, lane, parent, tree, jobs, main_dir, pending)
        if not status and verified is not None:
            verified.update((j, base) for j in builds)
        rest = [j for j in jobs if j not in builds]
        if not status and rest:
            main_dir = logs / 'main'
            main_dir.mkdir()
            status, main_reason = run_jobs(tmp, lane, parent, tree, rest, main_dir)
            if status:
                reason = main_reason
        return status, ' · '.join(x for x in (reason, note) if x)
    return current(tmp, lane, parent, tree, jobs, logs, pending)


def current(tmp, lane, parent, tree, jobs, logs, pending):
    status, reason = run_jobs(tmp, lane, parent, tree, jobs, logs)
    if status == 2 and pending and ('generated' in reason or "couldn't read" in reason):
        reason += ' (requested ' + pending + ')'
    elif status == 2 and pending and 'emission unavailable' in reason and not any(
            detail in reason for detail in ('last emitter request ', 'failed job ')):
        reason += ' (requested ' + pending + ')'
    return status, reason


def emission_detail(tree, report):
    """Use the last actual request, not the output gap before the guard ran."""
    if failure := re.search(r'^emit-all: FAIL (\S+)', report, re.M):
        return 'failed job ' + failure[1]
    builds = re.findall(r'^emit-all: lake build (.+) in (\S+)$', report, re.M)
    if not builds:
        return ''
    targets, directory = builds[-1]
    finished = set(re.findall(r'^emit-all: (?:hit|ok|kept)\s+(\S+)', report, re.M))
    names = []
    for line in table(tree, ARTS).splitlines():
        fields = line.split('\t')
        if len(fields) != 8 or fields[0] in finished or fields[2] != directory:
            continue
        if set(targets.split()).intersection(re.findall(r'[\w-]+', fields[3])):
            names.append(fields[0])
    detail = ', '.join(names[:5]) if names else targets[:180] + ' in ' + directory
    return 'last emitter request ' + detail


def test_keys(job, names):
    if not names:
        return set()
    a = job.args
    if job.engine == 'desk':
        target = target_args(a[2]) if a[0] == 'test' else a[2:]
    else:
        target = a[5:6] if a[5] == '--lib' else a[5:7]
    return {(cargo_package(job), target, n) for n in names}


def missing_filter(job, report):
    if '--exact' in job.args or not filters(job):
        return None
    passed = re.findall(r'^test (\S+) \.\.\. ok\s*$', report, re.M)
    return next((f for f in filters(job) if not any(f in n for n in passed)), None)


def test_count(jobs, reports=None):
    """After a green, each exact name has passed. For failures use observations only."""
    total, ran = set(), set()
    for job in jobs:
        total.update(test_keys(job, expected(job) + job.omitted))
        if reports is None:
            ran.update(test_keys(job, expected(job)))
    for job, report in reports or ():
        seen = re.findall(r'^test (\S+) \.\.\. (?:ok|FAILED)\s*$', report, re.M)
        ran.update(test_keys(job, set(seen).intersection(expected(job))))
    return f'{len(ran)}/{len(total)} Rust module tests ran' if total else ''


def land_evidence(selected, verified, parent):
    # A retry may recheck only one crate. Count the whole successful plan
    # and report the lag of any reused backport against this push's parent.
    notes = [test_count(selected)]
    notes.extend(base_note(base, parent) for base in sorted(set(verified.values())))
    return ' · '.join(filter(None, notes))


def run_jobs(tmp, lane, parent, tree, jobs, logs):
    rev = tree.commit
    patch(tmp, parent, rev)
    pool_jobs = [j for j in jobs if j.engine == 'lb']
    desk_jobs = [j for j in jobs if j.engine == 'desk']
    rows = all(map(row_file, git('diff', '--no-renames', '--name-only', parent, rev).decode().splitlines()))

    def desk():
        for i, job in enumerate(desk_jobs):
            args = list(job.args)
            tests = expected(job)
            # Generating files that main has not emitted yet counts against the desk's
            # ten minutes, and alone may take fifteen.
            argv = [sys.executable, '-B', 'scripts/check.py', args[0], '--lane', lane, '--at', parent,
                    '--limit', '30', '--patch', str(tmp / 'delta'), *args[1:]]
            answer = run(argv, 'desk', logs / f'desk-{i}.log', tests, rows)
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
    status, reason = min(answers, key=lambda r: {1: 0, 2: 1, 0: 2}[r[0]])
    reports = [(j, f.read_text()) for i, j in enumerate(desk_jobs) if (f := logs / f'desk-{i}.log').exists()]
    if pool_jobs:
        parts = (logs / 'lb.log').read_text().split('\nchange: run ')[1:]
        reports.extend(zip(pool_jobs, parts))
    if not status:
        for job, report in reports:
            if retained(job, report):
                continue
            if unmatched := missing_filter(job, report):
                return 2, 'no passing test for gate filter ' + unmatched
    if status == 2 and 'emission unavailable' in reason:
        for _, report in reports:
            if 'emission unavailable' in report and (detail := emission_detail(tree, report)):
                reason += ' · ' + detail
                break
    coverage = test_count(jobs, reports)
    return status, ' · '.join(x for x in (reason, coverage) if x)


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


def compile_look(rev, parent, changed, logs):
    """Errors of cargo check over the workspace that the candidate has and its parent has not, from a built tree of main on a pool box; '' when there
    are none or nobody answered within its time. It sees new files, moves and borrow errors, which the quick look does not: f940a56156 stopped
    panzk-ledger on main for 35 minutes. CHANGE_LOOK=0 leaves it out."""
    if os.environ.get('CHANGE_LOOK') == '0' or not any(f.endswith('.rs') or Path(f).name in ('Cargo.toml', 'Cargo.lock') for f in changed):
        return ''
    script = Path(__file__).with_name('rust_compile_look.sh').read_bytes()
    diff = git('diff', '--binary', '--full-index', '--no-ext-diff', '--no-textconv', parent, rev)
    remote = f't=$(mktemp) && head -c {len(script)} > "$t" && bash "$t" {parent}; rm -f "$t"'
    start, said, verdict, report = time.monotonic(), [], 'none', ''
    try:
        pool = json.loads((Path.home() / 'swarm/lb.json').read_text())
        hosts = [h for h in pool['boxes'] if h not in pool.get('closed', [])]
    except (OSError, ValueError, KeyError) as e:
        hosts, said = [], [f'no list of boxes: {e}']
    for host in random.sample(hosts, len(hosts)):
        if verdict != 'none' or time.monotonic() - start > 25:      # another box only where one had no place
            break
        try:
            p = subprocess.run(['ssh', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=6', host, remote], input=script + diff, capture_output=True, timeout=110)
        except (OSError, subprocess.TimeoutExpired) as e:
            said.append(f'{host}: {type(e).__name__}')
            continue
        report = p.stdout.decode(errors='replace')
        said.append(f'{host}: ' + (report or p.stderr.decode(errors='replace')))
        if end := re.search(r'^END (red|green)\b', report, re.M):
            verdict = end[1]
    (logs / 'compile-look.log').write_text('\n'.join(said) + '\n')
    say(f'compile look: {verdict} ({time.monotonic() - start:.0f}s) {logs / "compile-look.log"}')
    return '\n'.join(l[4:] for l in report.splitlines() if l.startswith('NEW ')) if verdict == 'red' else ''


class Round:
    """The checks of one landing over the candidates it makes. Once one is green,
    the next is asked only what differs between the two."""
    def __init__(self, lane, pooled=False):
        self.lane, self.pooled = lane, pooled
        self.selected, self.tree, self.verified, self.receipts = (), None, {}, {}

    def jobs(self, tree, parent, changed, land=True):
        selected, notes = plan(tree, parent, changed)
        selected = ([pool_cargo(j) if j.engine == 'desk' else j for j in selected] if self.pooled
                    else route(selected, self.lane, self.selected))
        if self.tree:
            jobs = retry_jobs(self.selected, selected, self.tree, tree, changed, self.receipts)
            say(f'main advanced, reusing {len(selected) - len(jobs)} unchanged checks')
        else:
            jobs = selected.copy()
            for note in notes:
                say('  ' + note)
        self.selected, self.tree = selected, tree
        gate = Job('lb', ('scripts/check-artifacts', tree.commit))
        if land and gate not in jobs:
            jobs.append(gate)
        for job in jobs:
            say('  ' + str(job))
        return jobs

    def check(self, tmp, parent, tree, jobs, logs):
        self.verified = {j: base for j, base in self.verified.items() if j in self.selected and j not in jobs}
        status, reason = check(tmp, self.lane, parent, tree, jobs, logs, self.verified)
        self.receipts = {} if status else cargo_receipts(jobs, logs)
        return status, reason

    def evidence(self, parent):
        return land_evidence(self.selected, self.verified, parent)


def push(rev, parent, logs):
    """None once origin/main has the commit, else the tip that was there first."""
    say(f'pushing {rev[:12]} to origin/main')
    p = subprocess.run(['git', 'push', '--porcelain', 'origin', rev + ':refs/heads/main'],
                       capture_output=True, text=True)
    (logs / 'push.log').write_text(p.stdout + p.stderr)
    if p.returncode == 0:
        return None
    say(f'push log {logs / "push.log"}')
    tip = main_tip()
    if subprocess.run(['git', 'merge-base', '--is-ancestor', rev, tip]).returncode == 0:
        return None
    if tip == parent or not re.search('rejected|non-fast-forward|fetch first|cannot lock ref', p.stdout + p.stderr):
        raise ValueError('push failed: ' + (p.stderr or p.stdout)[-450:])
    return tip


def breaks_everybody(parent, tree, changed):
    """What would stop other lanes and the emission and is known here in seconds: a script that does not parse, a generated file that nobody writes.
    A registry that is wrong on main already is not this change's fault."""
    for f in sorted(changed):
        if f.startswith('scripts/') and f.endswith('.py') and tree.files.get(f):
            try:
                compile(git('cat-file', 'blob', tree.files[f][1]), f, 'exec')
            except SyntaxError as e:
                return f'{f}:{e.lineno} {e.msg}'

    def registry_of(rev):
        try:
            p = subprocess.run(['scripts/check-artifacts', rev], capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired):
            return ''                  # no answer is no red; the integrator asks the same
        return (p.stdout + p.stderr).strip()[-600:] if p.returncode == 1 else ''
    found = registry_of(tree.commit)
    return found if found and not registry_of(parent) else ''


def execute(args):
    root = Path(git('rev-parse', '--show-toplevel').decode().strip())
    name = args.lane or os.getenv('SWARM_LANE') or os.getenv('LB_LANE')
    paths = args.files
    if not paths and not args.copies:
        name, paths = lane_files(name, root)
    if not name:
        try:
            name = session_lane(json.loads(subprocess.check_output(
                ['cv', 'bus', 'overview', '--channel', 'dww', '--json'], timeout=3, stderr=subprocess.DEVNULL)))
        except (OSError, ValueError, KeyError, subprocess.SubprocessError):
            pass
    if not name:
        session = os.getenv('CODEX_THREAD_ID') or os.getenv('CLAUDE_SESSION_ID') or str(os.getppid())
        name = 'change-' + hashlib.sha256(session.encode()).hexdigest()[:16]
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
    edits, edited_from = {}, before.files

    def source(f):
        value = read(sources[f])
        # A copy written by `git show REV:f > copy` has lost the execute bit, and that is no edit.
        if value and sources[f] != root / f and edited_from.get(f, ('',))[0] == '100755':
            return '100755', value[1]
        return value

    for f in sources:
        if f not in before.files and subprocess.run(['git', 'check-ignore', '-q', '--', f]).returncode == 0:
            raise ValueError(f'{f} is ignored. Name the emitter instead')
        value = source(f)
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
        checks = Round(name)
        for attempt in range(12):
            tree, changed = candidate(tmp, parent, before, edits, msg)
            rev = tree.commit
            say(f'main {parent[:12]}, candidate {rev[:12]}\n' + '\n'.join('  ' + f for f in sorted(changed)))
            jobs = checks.jobs(tree, parent, changed, args.land)
            if args.plan:
                rust_base(tmp, parent, tree, rust_jobs(jobs))
                return 2, 'plan only, no checks requested'
            logs = home / ('change-log-' + rev[:12] + '-' + secrets.token_hex(3))
            logs.mkdir()
            if (not attempt or any(j.args[0] != 'scripts/check-artifacts' for j in jobs)) and quick_look(rev, changed, logs):
                return 1, f'quick Rust diagnostic, see {logs / "look.log"}'
            # ember, 2026-12-27 16:10, with forty landings standing behind tests on the build boxes: "we need to get this shit fucking MERGED AND UP".
            # A landing pushes after the quick look; the integrator tests main and names what broke. CHANGE_TESTS=1 asks for the tests first, as before.
            fast = args.land and os.environ.get('CHANGE_TESTS') != '1'
            # Once, over the first candidate: a main that moved meanwhile gets no second look.
            if fast and not attempt and (found := compile_look(rev, parent, changed, logs)):
                say(found)
                return 1, 'this does not compile over main, which does without it (CHANGE_LOOK=0 pushes nevertheless)'
            if not fast and args.together and args.land and not attempt and any(j.engine == 'desk' or j.args[0] == 'cargo' for j in jobs):
                import landing
                held = {str(disk): read(disk) for disk in sources.values()}
                if any(source(f) != value for f, value in inputs.items()):
                    raise ValueError('an input changed during the check. Nothing pushed')
                if answer := landing.join(name, parent, tree, changed, msg.read_text(), held):
                    return answer
            if fast and (found := breaks_everybody(parent, tree, changed)):
                return 1, found
            status, reason = (0, 'pushed without its tests; the integrator tests main') if fast else checks.check(tmp, parent, tree, jobs, logs)
            if status or not args.land:
                if status or 'Rust over verified' in reason:
                    return status, reason
                return 0, f'checked {rev[:12]} on {parent[:12]}' + (' · ' + reason if reason else '')
            evidence = 'not tested before the push (CHANGE_TESTS=1 tests first)' if fast else checks.evidence(parent)
            if any(source(f) != value for f, value in inputs.items()):
                raise ValueError('an input changed during the check. Nothing pushed')
            tip = push(rev, parent, logs)
            if tip is None:
                return 0, 'landed ' + rev + ' on origin/main' + (' · ' + evidence if evidence else '')
            before, parent = Tree(parent), tip
            # Reapply only the checked delta to the new parent, never read the shared index.
            edits = {f: tree.files.get(f) for f in changed}
        raise ValueError('main advanced on twelve pushes. Last candidate ' + rev)


def main(argv):
    p = argparse.ArgumentParser(prog='scripts/check.py change', description=__doc__,
            usage='%(prog)s [land] [FILE...] [--plan] [--together] [--lane NAME] [--base REV] [--as COPY PATH] [-m MESSAGE]',
            epilog='land checks and pushes named files on origin/main using a private index.')
    p.add_argument('--plan', action='store_true', help='list checks without running or pushing')
    p.add_argument('--together', action='store_true', help='land with the other lanes that wait: one check and one push '
                   'for all, a commit for each (only where the plan has a cargo job)')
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
