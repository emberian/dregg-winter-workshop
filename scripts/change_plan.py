# SPDX-License-Identifier: AGPL-3.0-or-later
"""Select narrow checks from the proposed Git tree. Never inspect a neighbour's checkout."""
from collections import defaultdict
from dataclasses import dataclass
from pathlib import PurePosixPath as Path
import io
import os
import re
import shlex
import subprocess
import tomllib

import gate_census as census

GATES = 'scripts/integrator-gates.tsv'
ARTS = 'scripts/artifacts.tsv'


def git(*args, data=None, env=None):
    p = subprocess.run(['git', *args], input=data, capture_output=True, env=env)
    if p.returncode:
        raise ValueError((p.stderr or p.stdout).decode(errors='replace').strip() or f'git {args[0]} failed')
    return p.stdout


class Tree:
    def __init__(self, commit):
        self.files, self.commit = {}, commit
        for entry in git('ls-tree', '-rz', commit).split(b'\0'):
            if entry:
                meta, name = entry.split(b'\t', 1)
                mode, kind, oid = meta.decode().split()
                if kind == 'blob':
                    self.files[name.decode()] = (mode, oid)

    def texts(self, paths):
        names = sorted(set(paths) & self.files.keys())
        ids = ''.join(self.files[f][1] + '\n' for f in names)
        stream = io.BytesIO(git('cat-file', '--batch', data=ids.encode()))
        out = {}
        for f in names:
            size = int(stream.readline().split()[2])
            out[f] = stream.read(size).decode(errors='replace')
            stream.read(1)
        return out


@dataclass(frozen=True)
class Job:
    # Desk takes native arguments. Pool jobs are argv, never shell text from a registry.
    engine: str
    args: tuple
    cwd: str = '.'
    env: tuple = ()
    npm: bool = False

    def __str__(self):
        return f'{self.engine} {self.cwd} ' + shlex.join(self.env + self.args)


def project(f, roots):
    return next((d for d in roots if f.startswith(d + '/')), None)


def lean(tree, files, rows, notes):
    lakes = tree.texts(f for f in tree.files if Path(f).name in ('lakefile.toml', 'lakefile.lean'))
    roots = {str(Path(f).parent): str(Path(f).parent) for f in lakes}
    emitters = {}
    for f, text in lakes.items():
        d = str(Path(f).parent)
        if f.endswith('.toml'):
            cfg = tomllib.loads(text)
            for lib in cfg.get('lean_lib', []):
                if 'srcDir' in lib:
                    extra = os.path.normpath(d + '/' + lib['srcDir'])
                    if extra.startswith(d + '/') or not project(extra + '/', roots):
                        roots.setdefault(extra, d)
            for exe in cfg.get('lean_exe', []):
                emitters[d, exe['name']] = exe.get('root', 'Main')
    ordered = sorted(roots, key=len, reverse=True)
    modules = {}
    for f in tree.files.keys() | files:
        if f.endswith('.lean') and (d := project(f, ordered)):
            modules[f] = (roots[d], f[len(d)+1:-5].replace('/', '.'))
    if unknown := files - modules.keys():
        raise ValueError('no Lake project for ' + ', '.join(sorted(unknown)))
    names = {modules[f][1] for f in files}
    targets = defaultdict(set)
    # Restrict imports to direct clients. A build of a client also builds its imports.
    for f, s in tree.texts(modules).items():
        if f in files or any(n in names for n in re.findall(
                r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.\']+)', s, re.M)):
            d, mod = modules[f]
            targets[d].add('+' + mod)
    if not targets:
        raise ValueError('no surviving Lean module or importer to check')
    for d, mods in sorted(targets.items()):
        yield Job('lb', ('lake', '--log-level=error', 'build', *sorted(mods)), d)
    for name, kind, d, target, args, outputs, cap, after in rows:
        if any(proj == d and root in names and (target == exe if kind == 'lean'
               else re.search(r'(?<![\w-])' + re.escape(exe) + r'(?![\w-])', target))
               for (proj, exe), root in emitters.items()):
            notes.append(f'{name} writes {len(outputs.split())} outputs')
            yield Job('lb', ('scripts/emit-all', name))


def touched_tests(text, hunks):
    """Functions whose bodies intersect an added or removed line."""
    hits = set()
    for m in re.finditer(r'(?m)^[ \t]*(?:pub )?(?:async )?fn\s+(\w+)\b[^;{]*\{', text):
        start = text.count('\n', 0, m.start()) + 1
        if not any(end >= start for _, end in hunks):
            continue
        i, depth = m.end(), 1
        while depth and (t := census.TOKEN.search(text, i)):
            i = census.block_end(text, t.start()) if t['block'] else t.end()
            depth += int(bool(t['open'])) - int(bool(t['close']))
        end = text.count('\n', 0, i) + 1
        if any(start <= b and a <= end for a, b in hunks):
            hits.add(m[1])
    return hits


def rust(tree, base, directory, files, gates, notes):
    manifest = directory + '/Cargo.toml'
    src = tree.texts(f for f in tree.files if f.startswith(directory + '/') and
                     (f == manifest or f.endswith('.rs')))
    cfg = tomllib.loads(src[manifest])
    package = cfg['package']['name']
    crate = 'path:' + directory if any(g[1] == 'path:' + directory for g in gates) else package
    # Supply gate_census.walk with candidate blobs, including mod, #[path] and include!.
    class File(Path):
        def is_file(self):
            return os.path.normpath(self) in src

        def read_text(self, **kwargs):
            return src[os.path.normpath(self)]

    roots = {}
    library = cfg.get('lib', {}).get('path', 'src/lib.rs')
    if directory + '/' + library in src:
        roots['lib'] = library
    for kind, folder in [('bin', 'src/bin'), ('test', 'tests'), ('example', 'examples')]:
        if kind == 'bin' and directory + '/src/main.rs' in src:
            roots['bin:' + package] = 'src/main.rs'
        for f in src:
            rel = f[len(directory)+1:]
            m = re.fullmatch(folder + r'/([^/]+?)(?:/main)?\.rs', rel)
            if m:
                roots[kind + ':' + m[1]] = rel
        for item in cfg.get(kind, []):
            if 'path' in item:
                roots = {k: v for k, v in roots.items() if v != item['path']}
                roots[kind + ':' + item['name']] = item['path']
    wanted = {f for f in files if f in src and f.endswith('.rs') and not f.endswith('/build.rs')}
    checked, seen_files = set(), set()
    groups = defaultdict(set)
    for target, root in roots.items():
        if target != 'lib' and not any(f == directory + '/' + root or
                f.startswith(directory + '/' + str(Path(root).parent) + '/') for f in wanted):
            continue
        tests, seen = [], set()
        path = File(directory) / root
        census.walk(path, (), path.parent, tests, seen)
        for file, prefix in seen:
            f = os.path.normpath(file)
            if f not in wanted:
                continue
            seen_files.add(f)
            diff = git('diff', '--no-ext-diff', '-U0', base, tree.commit, '--', f).decode(errors='replace')
            hunks = [(int(n), int(n) + max(0, int(c or '1') - 1))
                     for n, c in re.findall(r'^@@ .*?\+(\d+)(?:,(\d+))? @@', diff, re.M)]
            hits = touched_tests(src[f], hunks)
            local = [(name, ignored) for name, ignored in tests if name.split('::')[:len(prefix)] == list(prefix)
                     and '$' not in name and (prefix or name.split('::')[-1] in hits or '::' not in name)]
            direct = [(n, i) for n, i in local if n.split('::')[-1] in hits]
            # For a helper pick one close, runnable test. Prefer a light registered gate.
            choices = []
            for name, ignored in direct or local:
                matches = [g for g in gates if g[1] == crate and g[2] in (target, 'all')
                           and census.matches([(name, ignored)], g[4], g[7])]
                gate = min(matches, key=lambda g: (g[5] != 'light', bool(g[6]), len(g[4])), default=None)
                if ignored and not gate:
                    continue
                choices.append((not gate or gate[5] != 'light', name, gate))
            if not choices:
                checked.add(target)
            for _, name, gate in sorted(choices)[:len(direct) or 1]:
                features, env, args = (gate[3], gate[6], gate[7]) if gate else ('', '', '')
                notes.append(f'{name} ({gate[0] if gate else "unregistered"})')
                groups[target, features, env, args].add(name)
    if missing := wanted - seen_files:
        raise ValueError('no Cargo target reaches ' + ', '.join(sorted(missing)))
    for (target, features, env, args), names in sorted(groups.items()):
        yield cargo_test(crate, target, features, env, args, sorted(names))
        checked.discard(target)
    if files - wanted:
        checked.add('lib' if 'lib' in roots else next(iter(roots)))
    for t in sorted(checked):
        yield Job('desk', ('cargo', crate, *target_args(t)))


def target_args(target):
    kind, _, name = target.partition(':')
    return ('--' + kind,) + ((name,) if name else ())


def cargo_test(crate, target, features, env, args, names, exact=True):
    flags = ('--features', features) if features else ()
    opts = tuple(shlex.split(args))
    if exact and '--exact' not in opts:
        opts += ('--exact',)
    if env:
        pkg = ('--manifest-path', crate[5:] + '/Cargo.toml') if crate.startswith('path:') else ('-p', crate)
        return Job('lb', ('cargo', 'test', '--locked', *pkg, *target_args(target), *flags, '--', *names, *opts),
                   env=tuple(shlex.split(env)))
    return Job('desk', ('test', crate, target, *flags, *names, '--', *opts))


def web(tree, files, gates):
    remaining = set(files)
    dirs = {g[1][5:].split(',')[0] for g in gates if g[1].startswith('tree:') and g[2] in ('node', 'browser')}
    sources = tree.texts(f for f in tree.files if f.endswith(('.js', '.ts', '.tsx', '.mjs'))
                         and any(f.startswith(d + '/') for d in dirs))
    for lane, crate, target, features, filters, grade, env, args in gates:
        if not crate.startswith('tree:') or target not in ('node', 'browser'):
            continue
        d = crate[5:].split(',')[0]
        for pattern in shlex.split(filters):
            for f in sorted(sources):
                if not f.startswith(d + '/') or not Path(f[len(d)+1:]).match(pattern):
                    continue
                linked, todo, need = set(), [f], target == 'browser'
                while todo:
                    name = todo.pop()
                    if name in linked:
                        continue
                    linked.add(name)
                    for x in re.findall(r"""(?:^import (?!type\b)(?:[^'"]*?from\s*)?|import\(\s*)['"]([^'"]+)""",
                                        sources.get(name, ''), re.M):
                        if x.startswith('.'):
                            path = os.path.normpath(str(Path(name).parent / x))
                            for ext in ('', '.tsx', '.ts', '.js', '.mjs', '/index.ts'):
                                if path + ext in sources:
                                    todo.append(path + ext)
                                    break
                        elif not x.startswith('node:'):
                            need = True
                if linked & files:
                    rel = f[len(d)+1:]
                    cmd = ('node', '--test', rel) if target == 'node' else ('bash', '../../scripts/browser-gate.sh', rel)
                    yield Job('lb', cmd + tuple(shlex.split(args)), d, tuple(shlex.split(env)),
                              need and d.startswith('dreggference/web'))
                    remaining -= linked
    for f in sorted(remaining):
        if f.endswith('.test.mjs'):
            yield Job('lb', ('node', '--test', Path(f).name), str(Path(f).parent))
        elif f.endswith(('.ts', '.tsx', '.css', '.html', '.json')):
            d = next((str(p) for p in Path(f).parents if str(p / 'tsconfig.json') in tree.files), None)
            if not d or f.endswith(('.css', '.html')):
                raise ValueError('no focused web gate for ' + f)
            yield Job('lb', ('node', 'node_modules/typescript/bin/tsc', '--noEmit'), d, npm=True)
        elif f.endswith(('.js', '.mjs')):
            yield Job('lb', ('node', '--check', f))
        else:
            raise ValueError('no web gate for ' + f)


def added(tree, base, path):
    diff = git('diff', '--no-ext-diff', '--no-renames', '-U0', base, tree.commit, '--', path)
    for line in diff.decode().splitlines():
        if line.startswith('+') and not line.startswith(('+++ ', '+#', '+name\t')) and line[1:].strip():
            yield tuple('' if x == '-' else x for x in line[1:].split('\t'))


def added_gates(tree, base, jobs, scripts):
    """A new row must exercise a test. Do not repeat a filter covered by an exact selection."""
    for lane, crate, target, features, filters, grade, env, args in added(tree, base, GATES):
        if crate.startswith('tree:'):
            d = crate[5:].split(',')[0]
            if target in ('node', 'browser'):
                for pattern in shlex.split(filters):
                    matches = [f for f in tree.files if f.startswith(d + '/') and Path(f[len(d)+1:]).match(pattern)]
                    if not matches:
                        raise ValueError(f'{lane} has no script matching {pattern}')
                    scripts.update(matches)
            elif target == 'tsc':
                jobs.append(Job('lb', ('node', 'node_modules/typescript/bin/tsc', '--noEmit'), d, npm=True))
            elif target == 'forge' and filters:
                jobs.append(Job('lb', ('forge', 'test', '--match-contract', '^(' + '|'.join(filters.split()) + ')$'), d))
            else:
                raise ValueError(f'no narrow runner for {lane} {target}')
            continue
        if not filters or target == 'all':
            raise ValueError(f'{lane} needs a focused target and filter')
        names = set()
        for j in jobs:
            if j.args[:3] == ('test', crate, target) and '--exact' in j.args:
                start = 5 if j.args[3:4] == ('--features',) else 3
                names.update(j.args[start:j.args.index('--')])
        remaining = [f for f in filters.split() if not any(n == f if '--exact' in args else f in n for n in names)]
        if remaining:
            jobs.append(cargo_test(crate, target, features, env, args, remaining, exact=False))


def plan(tree, base, paths):
    jobs, notes, leans, crates, scripts = [], [], set(), defaultdict(set), set()
    meta = tree.texts([GATES, ARTS])
    gates = [tuple('' if s == '-' else s for s in l.split('\t')) for l in meta.get(GATES, '').splitlines()
             if l.strip() and not l.startswith('#')]
    rows = [l.split('\t') for l in meta.get(ARTS, '').splitlines()
            if l.strip() and not l.startswith(('#', 'name\t'))]
    if any(len(r) != 8 for r in gates + rows):
        raise ValueError('expected eight columns per registry row')
    for f in sorted(paths):
        if f.endswith('.lean') and not f.endswith('lakefile.lean'):
            leans.add(f)
        elif f.endswith(('.rs', '/Cargo.toml')):
            d = next((str(p) for p in Path(f).parents if str(p / 'Cargo.toml') in tree.files), None)
            if not d or d == '.':
                raise ValueError('no crate for ' + f)
            crates[d].add(f)
        elif f.endswith(('.js', '.mjs', '.ts', '.tsx')) or f.startswith('dreggference/web/') and not f.endswith('.md'):
            scripts.add(f)
        elif f in (GATES, ARTS, '.gitignore', 'scripts/check-artifacts'):
            jobs.append(Job('lb', ('scripts/check-artifacts', tree.commit)))
        elif f.endswith(('.md', '.txt', '.rst')):
            jobs.append(Job('lb', ('git', 'diff', '--check', base, tree.commit)))
        elif f.endswith('.py'):
            if f in ('scripts/check.py', 'scripts/change.py', 'scripts/change_plan.py', 'scripts/test_change.py'):
                scripts.add('scripts/test_change.test.mjs')
            elif f in ('scripts/integrator.py', 'scripts/test_integrator.py'):
                jobs.append(Job('lb', ('python3', '-B', 'scripts/test_integrator.py', '-v')))
            else:
                jobs.append(Job('lb', ('python3', '-m', 'py_compile', f)))
        elif f.endswith('.sh'):
            jobs.append(Job('lb', ('bash', '-n', f)))
        else:
            raise ValueError('no narrow check known for ' + f)
    if leans:
        jobs.extend(lean(tree, leans, rows, notes))
    for d, files in crates.items():
        jobs.extend(rust(tree, base, d, files, gates, notes))
    if GATES in paths:
        added_gates(tree, base, jobs, scripts)
    if scripts:
        jobs.extend(web(tree, scripts, gates))
    # A freshly generated file must reach its consumer in the same workspace.
    emit = {j.args[1] for j in jobs if j.args[0] == 'scripts/emit-all'}
    if ARTS in paths:
        emit.update(r[0] for r in added(tree, base, ARTS))
    for name, kind, d, command, args, outputs, cap, after in rows:
        if kind == 'cmd' and any(
                (d in crates and f.startswith(d + '/src/')) or
                (f.startswith('scripts/') and f in command + ' ' + args) or
                ('/examples/' in f and '--example ' + Path(f).stem in command + ' ' + args)
                for f in paths):
            emit.add(name)
    if emit:
        notes.append('emitting ' + ', '.join(sorted(emit)) + ' before consumers')
        jobs = [j for j in jobs if j.args[0] == 'lake'] + [Job('lb', ('scripts/emit-all', *sorted(emit)))] + [
            pool_cargo(j) if j.engine == 'desk' else j for j in jobs if j.args[0] not in ('lake', 'scripts/emit-all')]
    return list(dict.fromkeys(jobs)), notes


def pool_cargo(job):
    action, crate, *args = job.args
    pkg = ('--manifest-path', crate[5:] + '/Cargo.toml') if crate.startswith('path:') else ('-p', crate)
    if action == 'cargo':
        return Job('lb', ('cargo', 'check', '--locked', *pkg, *args))
    target = args.pop(0)
    flags = args[:2] if args[:1] == ['--features'] else []
    sep = args.index('--')
    return Job('lb', ('cargo', 'test', '--locked', *pkg, *target_args(target), *flags, '--',
                      *args[len(flags):sep], *args[sep+1:]))
