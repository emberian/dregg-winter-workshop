# SPDX-License-Identifier: AGPL-3.0-or-later
"""Select narrow checks from the proposed Git tree. Never inspect a neighbour's checkout."""
from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace
from pathlib import PurePosixPath as Path
import os
import re
import shlex
import subprocess
import tomllib

import gate_census as census

import registries
from registries import GATES, ARTIFACTS as ARTS
# lb-rustc enables incremental test builds for these packages. Source paths
# and test names always come from the proposed manifests and module trees.
INCREMENTAL = {'panzk-vm', 'panzk-ledger', 'panzk-orders', 'panzk-programs', 'panzk-tibe', 'panzk-notes', 'panzk-contracts', 'panzk-samasika', 'panzk-sequencing', 'solana-squared-runtime', 'solana-squared-rehearsal', 'solana-squared-wire', 'solana-squared-web', 'solana-squared-book', 'solana-squared-prover-market', 'panzk-zkvm', 'solana-squared-node', 'dreggference-node', 'dreggference-sdk'}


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
        if not names:
            return {}
        try:
            stream = registries.batch_blobs('.', (self.files[f][1].encode() for f in names))
        except subprocess.CalledProcessError as e:
            raise ValueError((e.stderr or e.output).decode(errors='replace').strip() or 'git cat-file failed') from e
        out = {}
        for f in names:
            size = int(stream.readline().split()[2])
            out[f] = stream.read(size).decode(errors='replace')
            stream.read(1)
        return out

    def includers(self, path):
        """The Rust sources that compile in the file at `path` by `include_str!` or `include_bytes!`."""
        named = subprocess.run(['git', 'grep', '-l', '-F', Path(path).name, self.commit, '--', '*.rs'], capture_output=True, text=True).stdout
        near = {l.split(':', 1)[1] for l in named.splitlines()} & self.files.keys()
        return sorted(f for f, text in self.texts(near).items() if any(
            os.path.normpath(str(Path(f).parent / x)) == path for x in re.findall(r'include_(?:str|bytes)!\(\s*"([^"]+)"', text)))


@dataclass(frozen=True)
class Job:
    # Desk takes native arguments. Pool jobs are argv, never shell text from a registry.
    engine: str
    args: tuple
    cwd: str = '.'
    env: tuple = ()
    npm: bool = False
    omitted: tuple = ()
    sources: frozenset = field(default_factory=frozenset, compare=False, repr=False)

    # Set on an emitting retry only. Its presence does not change the command.
    prior_inputs: str = field(default="", compare=False, repr=False)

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
    edited, local = {modules[f] for f in files}, set(modules.values())
    targets = defaultdict(set)
    # Ask for direct clients. Track their full import closure to decide whether a
    # green can be carried over a concurrent change to main.
    imports, paths = {}, defaultdict(set)
    for f, s in tree.texts(modules).items():
        d, mod = modules[f]
        paths[mod].add(f)
        imports[f] = set(re.findall(r"^[ \t]*(?:public )?(?:meta )?import (?:all )?([\w.']+)", s, re.M))
        # A project's own module comes before one of the same name elsewhere.
        if f in files or any((d, m) in edited or (d, m) not in local for m in names & imports[f]):
            targets[d].add('+' + mod)
    if not targets:
        raise ValueError('no surviving Lean module or importer to check')
    # Finish the edited modules first. Lake otherwise keeps building unrelated
    # dependencies of clients long after finding an error in the edit.
    direct = {'+' + name for name in names}
    phases = [(d, mods & direct) for d, mods in sorted(targets.items())]
    phases += [(d, mods - direct) for d, mods in sorted(targets.items())]
    for d, mods in phases:
        if not mods:
            continue
        deps, todo = set(), [m[1:] for m in mods]
        while todo:
            for path in paths[todo.pop()] - deps:
                deps.add(path)
                todo.extend(imports[path])
        yield Job('lb', ('lake', '--log-level=error', 'build', *sorted(mods)), d, sources=frozenset(deps))
    # An emitter is often a thin root over the edited module: it is written again
    # with the direct clients above. One further away is named, not run: an edit
    # low in a project would write everything.
    def reaches(d, root):
        seen, todo = set(), [root]
        while todo:
            for path in paths[todo.pop()] - seen:
                if path in files:
                    return True
                seen.add(path)
                todo.extend(imports[path])
        return False

    far = []
    for name, kind, d, target, args, outputs, cap, after in rows:
        written = [root for (proj, exe), root in emitters.items() if proj == d and (target == exe if kind == 'lean'
                   else re.search(r'(?<![\w-])' + re.escape(exe) + r'(?![\w-])', target))]
        # A local root (often Main) shadows homonyms in other projects. The
        # project-qualified targets already include edits and direct importers.
        if any('+' + root in targets.get(d, ()) or (root in names and (d, root) not in local) for root in written):
            notes.append(f'{name} writes {len(outputs.split())} outputs')
            yield Job('lb', ('scripts/emit-all', name))
        elif any(reaches(d, root) for root in written):
            far.append(name)
    if far:
        notes.append(f'not written again, their emitters import the edit from further away: {" ".join(far)}')


def rust(tree, directory, files, gates, notes, *, new_member=False):
    manifest = directory + '/Cargo.toml'
    src = tree.texts(f for f in tree.files if f.startswith(directory + '/') and
                     (f == manifest or f.endswith('.rs')))
    cfg = tomllib.loads(src[manifest])
    package = cfg['package']['name']
    # A crate that is a workspace of its own has no name in the root's.
    alone = directory != '.' and 'workspace' in cfg
    crate = 'path:' + directory if alone or any(g[1] == 'path:' + directory for g in gates) else package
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
        auto = cfg['package'].get('auto' + kind + 's', True)
        if auto and kind == 'bin' and directory + '/src/main.rs' in src:
            roots['bin:' + package] = 'src/main.rs'
        for f in src if auto else ():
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
    groups, omitted, graphics = defaultdict(set), defaultdict(set), set()
    for target, root in roots.items():
        if target != 'lib' and not any(f == directory + '/' + root or
                f.startswith(directory + '/' + str(Path(root).parent) + '/') for f in wanted):
            continue
        tests, seen = [], set()
        path = File(directory) / root
        needs = {}
        census.walk(path, (), path.parent, tests, seen, needs)
        local = set()
        for file, prefix in seen:
            f = os.path.normpath(file)
            if f not in wanted:
                continue
            seen_files.add(f)
            checked.add(target)
            if prefix:
                local.update(t for t in tests if t[0].startswith('::'.join(prefix) + '::'))
            else:
                # A root edit covers inline tests there, never all the crate's submodules.
                class Root(File):
                    def is_file(self):
                        return os.path.normpath(self) == f
                inline = []
                census.walk(Root(f), (), Root(f).parent, inline, set())
                local.update(inline)
        relevant = [g for g in gates if g[1] in (package, 'path:' + directory) and g[2] in (target, 'all')]
        for name, ignored in sorted(local):
            if '$' in name:
                continue
            matches = [g for g in relevant if census.matches([(name, ignored)], g[4], g[7])]
            heavy = next((g for g in relevant if g[5] == 'heavy' and
                          census.matches([(name, ignored)], g[4], g[7] + ' --include-ignored')), None)
            if heavy:
                notes.append(f'omit {name} (heavy {heavy[0]})')
                omitted[target].add(name)
                continue
            if ignored and not matches:
                # Surveys and tools wait behind #[ignore] for somebody who sets them up.
                notes.append(f'omit {name} (ignored, and no gate asks for it)')
                omitted[target].add(name)
                continue
            # Project each matching gate onto this module. Several registered
            # filters can cover the same name. Only distinct configurations
            # need separate invocations, and --skip was applied by matches().
            configs = set()
            for gate in matches:
                opts = shlex.split(gate[7])
                args = tuple(x for i, x in enumerate(opts) if x not in ('--exact', '--skip', '--nocapture')
                             and not (i and opts[i - 1] == '--skip'))
                configs.add((gate[3], gate[6], args))
            # A test behind a feature is not there for a row without it. Where
            # another row of the plan has the feature, the test counts there.
            for need in needs.get(name, ()):
                configs = {c for c in configs if need in re.split(r'[ ,]+', c[0])} or configs
            # A row that demands a GPU runs on hbox, by the integrator. Here its configuration is only compiled.
            gpu = {c for c in configs if GPU in c[1]}
            graphics.update((target, c[0]) for c in gpu)
            if gpu and gpu == configs:
                notes.append(f'omit {name} (needs a GPU, the integrator runs it)')
                omitted[target].add(name)
                continue
            for features, env, args in configs - gpu or [('', '', ())]:
                groups[target, features, env, args].add(name)
            notes.append(name + ' (' + (', '.join(sorted({g[0] for g in matches})) or 'unregistered') + ')')
    if missing := wanted - seen_files:
        raise ValueError('no Cargo target reaches ' + ', '.join(sorted(missing)))
    for (target, features, env, args), names in sorted(groups.items()):
        job = cargo_test(crate, target, features, env, shlex.join(args), sorted(names))
        yield replace(job, omitted=tuple(sorted(omitted[target])))
        checked.discard(target)
    for target, features in sorted(graphics):
        yield compiled(crate, target, features)
    if files - wanted:
        checked.add('lib' if 'lib' in roots else next(iter(roots)))
    # A recorder package can introduce dozens of binaries. One locked check
    # with repeated --bin flags needs just one pass through the emission guard.
    if new_member:
        bins = sorted(t for t in checked if t.startswith('bin:') and not omitted[t])
        if len(bins) > 1:
            yield Job('desk', ('cargo', crate, *(arg for t in bins for arg in target_args(t))))
            checked.difference_update(bins)
    for t in sorted(checked):
        job = Job('desk', ('cargo', crate, *target_args(t)), omitted=tuple(sorted(omitted[t])))
        yield job


def target_args(target):
    kind, _, name = target.partition(':')
    return ('--' + kind,) + ((name,) if name else ())


GPU = 'DSIG_VULKAN_REQUIRE_GPU=1'


def compiled(crate, target, features):
    """The test program of a gate that cannot run here, type-checked."""
    pkg = ('--manifest-path', crate[5:] + '/Cargo.toml') if crate.startswith('path:') else ('-p', crate)
    return Job('lb', ('cargo', 'check', '--locked', *pkg, *target_args(target), *(('--features', features) if features else ()), '--profile', 'test'))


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


def web(tree, files, gates, notes):
    remaining, browser = set(files), set()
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
                if target == 'browser':
                    browser.add(f)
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
                    if target == 'browser':
                        # It needs a built site and Chromium, which only the integrator's machine has.
                        notes.append(f'omit {rel} (browser, the integrator runs it)')
                        continue
                    if grade == 'heavy':
                        notes.append(f'omit {rel} (heavy {lane}, the integrator runs it)')
                        remaining -= linked
                        continue
                    yield Job('lb', ('node', '--test', rel) + tuple(shlex.split(args)), d, tuple(shlex.split(env)),
                              need and d.startswith('dreggference/web'))
                    remaining -= linked
    for f in sorted(remaining):
        if f.endswith('.test.mjs') and f not in browser:
            yield Job('lb', ('node', '--test', Path(f).name), str(Path(f).parent))
        elif f.endswith(('.ts', '.tsx', '.css', '.html', '.json')):
            d = next((str(p) for p in Path(f).parents if str(p / 'tsconfig.json') in tree.files), None)
            if not d:
                raise ValueError('no focused web gate for ' + f)
            if f.endswith(('.css', '.html')):
                # Nothing narrower than the site's build reads a stylesheet or a page, and that build is the integrator's.
                notes.append(f'omit {f} (the site\'s build, the integrator runs it)')
                continue
            # A project below its package takes the compiler from there.
            home = next((str(p) for p in (Path(d), *Path(d).parents) if str(p / 'package.json') in tree.files), d)
            below = () if home == d else ('-p', os.path.relpath(d, home))
            yield Job('lb', ('node', 'node_modules/typescript/bin/tsc', '--noEmit', *below), home, npm=True)
        elif f.endswith(('.js', '.mjs')):
            yield Job('lb', ('node', '--check', f))
        else:
            raise ValueError('no web gate for ' + f)


def table(tree, key):
    return registries.combine(tree.texts(registries.paths(tree.files, key)), key)


def added(tree, base, key):
    # A move between fragments, including the initial split, must not run
    # every light gate or re-emit the entire workshop. Keep multiplicities.
    old = Counter(registries.at('.', base, key).splitlines())
    for line in table(tree, key).splitlines():
        if old[line]:
            old[line] -= 1
        elif line.strip() and not line.startswith(('#', 'name\t')):
            yield tuple('' if x == '-' else x for x in line.split('\t'))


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
        if grade == 'heavy':
            continue
        if not filters or target == 'all':
            raise ValueError(f'{lane} needs a focused target and filter')
        if GPU in env:
            jobs.append(compiled(crate, target, features))
            continue
        names = set()
        for j in jobs:
            if j.args[:3] == ('test', crate, target) and '--exact' in j.args:
                start = 5 if j.args[3:4] == ('--features',) else 3
                names.update(j.args[start:j.args.index('--')])
            elif j.args[:2] == ('cargo', 'test') and '--exact' in j.args:
                prefix = pool_cargo(cargo_test(crate, target, features, '', '', [])).args
                cut = prefix.index('--') + 1
                if j.args[:cut] == prefix[:cut]:
                    names.update(n for n in j.args[cut:] if not n.startswith('-'))
        remaining = [f for f in filters.split() if not any(n == f if '--exact' in args else f in n for n in names)]
        if remaining:
            jobs.append(cargo_test(crate, target, features, env, args, remaining, exact=False))


def check_lock_alone(old, tree, paths):
    """Cargo.lock without Cargo.toml: members whose manifests change with it may name other packages that the lock already holds.
    No package comes, goes or moves to another version, and nobody else's dependencies change. The crate checks build the members."""
    (prior, lock) = ([dict(p) for p in tomllib.loads(t.texts({'Cargo.lock'})['Cargo.lock']).get('package', [])] for t in (old, tree))
    manifests = tree.texts(f for f in paths if f.endswith('/Cargo.toml'))
    own = {tomllib.loads(text).get('package', {}).get('name') for text in manifests.values()}
    for p in prior + lock:
        if 'source' not in p and p['name'] in own:
            p.pop('dependencies', None)
    if prior != lock or not own:
        raise ValueError('the workspace lock changes more than the dependencies of crates whose Cargo.toml is in this change')


def check_new_members(tree, base, paths):
    """The crate checks cover new workspace members and references to them.
    Other root edits can affect the resolution or build of unchanged crates.
    """
    old = Tree(base)
    root = {'Cargo.toml', 'Cargo.lock'}
    if 'Cargo.toml' not in paths and 'Cargo.lock' in old.files.keys() & tree.files.keys():
        check_lock_alone(old, tree, paths)
        return set()
    if not root <= paths or not root <= old.files.keys() & tree.files.keys():
        raise ValueError('adding workspace members requires both Cargo.toml and Cargo.lock')
    before, after = old.texts(root), tree.texts(root)
    a, b = (tomllib.loads(t['Cargo.toml']) for t in (before, after))
    members = a.get('workspace', {}).pop('members', [])
    proposed = b.get('workspace', {}).pop('members', [])
    added = set(proposed) - set(members)
    if (a != b or not added or len(proposed) != len(members) + len(added)
            or [m for m in proposed if m not in added] != members):
        raise ValueError('no narrow check for workspace changes beyond adding members')

    # Only literal paths with new package manifests. Each also goes through rust().
    manifests = tree.texts(f'{d}/Cargo.toml' for d in proposed if f'{d}/Cargo.toml' in paths)
    configs = {str(Path(f).parent): tomllib.loads(text) for f, text in manifests.items()}
    if (not added <= configs.keys() or any(f'{d}/Cargo.toml' in old.files for d in added)
            or any('workspace' in cfg or not cfg.get('package', {}).get('name') for cfg in configs.values())):
        raise ValueError('expected a new package manifest for each new workspace member')

    # Cargo.lock omits features. A new member requesting a registry dependency
    # or forwarding extra features can change the unified build of old members.
    # Accept simple dependencies on packages the workspace already builds.
    # A path dependency can still enable defaults that another caller disables.
    # The integrator checks the unified build, here we check the changed packages.
    for d in added:
        cfg = configs[d]
        if (any(k in cfg for k in ('target', 'build-dependencies', 'dev-dependencies'))
                or any('/' in f for group in cfg.get('features', {}).values() for f in group)):
            raise ValueError('no narrow check for new workspace feature or target dependencies')
        for name, dep in cfg.get('dependencies', {}).items():
            rootdir = d
            if isinstance(dep, dict) and dep.get('workspace') and not dep.get('features'):
                dep = b['workspace'].get('dependencies', {}).get(name)
                rootdir = '.'
            if (not isinstance(dep, dict) or 'path' not in dep or dep.get('features')
                    or os.path.normpath(os.path.join(rootdir, dep['path'])) not in proposed):
                raise ValueError('new workspace members must use local dependencies without extra features')
    new = {configs[d]['package']['name'] for d in added}
    callers = {configs[d]['package']['name'] for d in configs.keys() - added}

    # Removing the additions must recover the old lock exactly, including every
    # external version, source, checksum and dependency of an existing package.
    prior, lock = (tomllib.loads(t['Cargo.lock']) for t in (before, after))
    packages = []
    seen = set()
    for pkg in lock.get('package', []):
        if 'source' not in pkg:
            if pkg['name'] in new:
                seen.add(pkg['name'])
                continue
            if pkg['name'] in callers and 'dependencies' in pkg:
                deps = [d for d in pkg.pop('dependencies') if d not in new]
                if deps:
                    pkg['dependencies'] = deps
        packages.append(pkg)
    lock['package'] = packages
    if seen != new or lock != prior:
        raise ValueError('no narrow check for other workspace lock changes')
    return added


def solidity(tree, changed, notes):
    """Run suites that import a changed Solidity file, including through test helpers."""
    d = 'dreggference/evm'
    sources = tree.texts(f for f in tree.files if f.startswith(d + '/') and f.endswith('.sol'))
    readers = defaultdict(set)
    suites = {}
    for f, source in sources.items():
        for imp in re.findall(r"""^\s*import\s+(?:[^;]*?\s+from\s+)?["']([^"']+)["']""", source, re.M):
            path = Path(f).parent / imp if imp.startswith('.') else Path(d) / imp
            readers[os.path.normpath(str(path))].add(f)
        if f.startswith(d + '/test/') and f.endswith('.t.sol'):
            suites[f] = re.findall(r'^\s*contract\s+([a-zA-Z_$][\w$]*)', source, re.M)
    selected = set()
    for f in sorted(changed):
        seen, todo, tests = set(), [f], set()
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            tests.update(suites.get(name, ()))
            todo.extend(readers[name])
        if not tests:
            if f not in tree.files:
                notes.append('removed, no remaining Foundry import: ' + f)
                continue
            raise ValueError('no importing Foundry suite for ' + f)
        selected.update(tests)
    if selected:
        pattern = '^(' + '|'.join(map(re.escape, sorted(selected))) + ')$'
        yield Job('lb', ('forge', 'test', '--match-contract', pattern), d)


def plan(tree, base, paths):
    jobs, notes, leans, crates, scripts = [], [], set(), defaultdict(set), set()
    meta = {key: table(tree, key) for key in (GATES, ARTS)}
    for key, raw in tree.texts(set(paths) & {GATES, ARTS}).items():
        if raw.startswith(registries.MARKER) and not git('ls-tree', base, '--', registries.DIRECTORY[key]):
            if registries.at('.', base, key) != meta[key]:
                raise ValueError(f'cutover changed {key}, regenerate the split from {base}')
    gates = [tuple('' if s == '-' else s for s in l.split('\t')) for l in meta.get(GATES, '').splitlines()
             if l.strip() and not l.startswith('#')]
    rows = [l.split('\t') for l in meta.get(ARTS, '').splitlines()
            if l.strip() and not l.startswith(('#', 'name\t'))]
    if any(len(r) != 8 for r in gates + rows):
        raise ValueError('expected eight columns per registry row')
    paths = set(paths)
    workspace = {'Cargo.toml', 'Cargo.lock'} & paths
    added_members = check_new_members(tree, base, paths) if workspace else set()
    if workspace:
        jobs.append(Job('lb', ('scripts/check-artifacts', tree.commit)))
    contracts = {f for f in paths if f.startswith(('dreggference/evm/src/', 'dreggference/evm/test/', 'dreggference/evm/script/')) and f.endswith('.sol')}
    if contracts:
        jobs.extend(solidity(tree, contracts, notes))
    for f in sorted(paths - workspace - contracts):
        if f.endswith('.lean') and not f.endswith('lakefile.lean'):
            leans.add(f)
        elif f == 'scripts/emit-all':
            jobs.append(Job('lb', ('bash', '-n', f)))
            scripts.add('scripts/test_emit_cache.test.mjs')
        elif f == 'activities/CheckRust.rs':
            # Included by the lease host outside its crate. The audit also needs
            # the activity compiler, its paths and the generated settlement driver.
            jobs.append(Job('lb', ('activities/build.sh', '--check')))
        elif f.endswith(('.rs', '/Cargo.toml', '/Cargo.lock')) or '/shaders/' in f and f.endswith(('.comp', '.glsl')):
            # A shader is compiled by its crate's build script, with the compiler the crate pins: a check of the crate runs it.
            d = next((str(p) for p in Path(f).parents if str(p / 'Cargo.toml') in tree.files), None)
            if not d or d == '.':
                raise ValueError('no crate for ' + f)
            crates[d].add(f)
        elif f.endswith('.sh') or f in ('scripts/check-consensus-wave', 'scripts/release-node'):
            jobs.append(Job('lb', ('bash', '-n', f)))
        elif f == 'scripts/check-cohort-cutover':
            jobs.append(Job('lb', (f, '--self-test')))
        elif Path(f).name == '.gitignore':
            jobs.append(Job('lb', ('scripts/check-artifacts', tree.commit)))
        elif (f.startswith('dreggference/web/') and f.endswith('.txt') or f.endswith('.tsv')) and (readers := tree.includers(f)):
            # The Rust tests that hold these words in them say whether they are right.
            for r in readers:
                crates[next(str(p) for p in Path(r).parents if str(p / 'Cargo.toml') in tree.files)].add(r)
        elif f.endswith(('.js', '.mjs', '.ts', '.tsx')) or f.startswith('dreggference/web/') and not f.endswith('.md'):
            scripts.add(f)
        elif any(registries.matches(f, key) for key in (GATES, ARTS)) or f == 'scripts/check-artifacts':
            jobs.append(Job('lb', ('scripts/check-artifacts', tree.commit)))
        elif Path(f).name in ('lakefile.toml', 'lakefile.lean', 'lake-manifest.json'):
            # Lake reads and resolves the project. What a new target builds is checked by its modules.
            jobs.append(Job('lb', ('sh', '-c', 'lake env true'), str(Path(f).parent)))
        elif f == 'scripts/lean_spec_locks.json' or (
                Path(f).parent == Path('scripts/lean_known_findings') and f.endswith('.tsv')):
            jobs.append(Job('lb', ('python3', '-B', 'scripts/check_lean_spec_lock.py')))
        elif f.startswith('docs/papers/') and f.endswith(('.json', '.tsv')):
            if f.endswith('.json') and f in tree.files:
                jobs.append(Job('lb', ('python3', '-m', 'json.tool', f, '/dev/null')))
            jobs.append(Job('lb', ('git', 'diff', '--check', base, tree.commit)))
        elif f.endswith(('.md', '.txt', '.rst', '.tex', '.bib', '.typ')):
            jobs.append(Job('lb', ('git', 'diff', '--check', base, tree.commit)))
        elif f.endswith('.py') or f == 'scripts/protocol-benchmarks':
            if f in ('scripts/check.py', 'scripts/change.py', 'scripts/change_plan.py', 'scripts/test_change.py',
                     'scripts/landing.py', 'scripts/test_landing.py', 'scripts/registries.py', 'scripts/split_registries.py'):
                scripts.add('scripts/test_change.test.mjs')
            elif f in ('scripts/integrator.py', 'scripts/test_integrator.py'):
                jobs.append(Job('lb', ('python3', '-B', 'scripts/test_integrator.py', '-v')))
            else:
                jobs.append(Job('lb', ('python3', '-m', 'py_compile', f)))
        else:
            raise ValueError('no narrow check known for ' + f)
    if any(f.startswith('docs/manual/') for f in paths):
        jobs.append(Job('lb', ('python3', '-B', 'scripts/check_manual_sources.py', tree.commit)))
    if leans:
        jobs.extend(lean(tree, leans, rows, notes))
    for d, files in crates.items():
        jobs.extend(rust(tree, d, files, gates, notes, new_member=d in added_members))
    if any(registries.matches(f, GATES) for f in paths):
        added_gates(tree, base, jobs, scripts)
    if scripts:
        jobs.extend(web(tree, scripts, gates, notes))
    # A freshly generated file must reach its consumer in the same workspace.
    emit = {j.args[1] for j in jobs if j.args[0] == 'scripts/emit-all'}
    if any(registries.matches(f, ARTS) for f in paths):
        emit.update(r[0] for r in added(tree, base, ARTS))
    for name, kind, d, command, args, outputs, cap, after in rows:
        if kind == 'cmd' and any(
                (d in crates and f.startswith(d + '/src/')) or
                (f.startswith('scripts/') and f in command + ' ' + args) or
                ('/examples/' in f and '--example ' + Path(f).stem in command + ' ' + args)
                for f in paths):
            emit.add(name)
    # What is made from a file that changes changes with it: a program beside older shapes fails in key generation.
    while more := {r[0] for r in rows if emit & set(r[7].split(','))} - emit:
        emit |= more
    if emit:
        notes.append('emitting ' + ', '.join(sorted(emit)) + ' before consumers')
        jobs = [j for j in jobs if j.args[0] == 'lake'] + [Job('lb', ('scripts/emit-all', *sorted(emit)))] + [
            pool_cargo(j) if j.engine == 'desk' else j for j in jobs if j.args[0] not in ('lake', 'scripts/emit-all')]
    elif workspace:
        # Check the fresh members with --locked in the candidate workspace.
        jobs = [pool_cargo(j) if j.engine == 'desk' else j for j in jobs]
    return list(dict.fromkeys(jobs)), notes


def pool_cargo(job):
    action, crate, *args = job.args
    pkg = ('--manifest-path', crate[5:] + '/Cargo.toml') if crate.startswith('path:') else ('-p', crate)
    if action == 'cargo':
        return Job('lb', ('cargo', 'check', '--locked', *pkg, *args), omitted=job.omitted)
    target = args.pop(0)
    flags = args[:2] if args[:1] == ['--features'] else []
    sep = args.index('--')
    return Job('lb', ('cargo', 'test', '--locked', *pkg, *target_args(target), *flags, '--',
                      *args[len(flags):sep], *args[sep+1:]), omitted=job.omitted)


def cargo_package(job):
    a = job.args
    return a[1] if job.engine == 'desk' else (a[4] if a[3] == '-p' else 'path:' + str(Path(a[4]).parent))


def cargo_roots(tree, crate):
    """Local dependencies, including workspace aliases and test/build dependencies."""
    manifests = tree.texts(f for f in tree.files if Path(f).name == 'Cargo.toml')
    configs = {str(Path(f).parent): tomllib.loads(s) for f, s in manifests.items()}
    workspace = configs.get('.', {}).get('workspace', {}).get('dependencies', {})
    todo = [crate[5:]] if crate.startswith('path:') else [
        d for d, cfg in configs.items() if cfg.get('package', {}).get('name') == crate]
    found = set()
    while todo:
        d = todo.pop()
        if d in found:
            continue
        found.add(d)
        cfg = configs.get(d, {})
        for table in [cfg, *cfg.get('target', {}).values()]:
            for section in ('dependencies', 'dev-dependencies', 'build-dependencies'):
                for name, spec in table.get(section, {}).items():
                    root = d
                    if isinstance(spec, dict) and spec.get('workspace'):
                        spec, root = workspace.get(name), '.'
                    if isinstance(spec, dict) and 'path' in spec:
                        todo.append(os.path.normpath(os.path.join(root, spec['path'])))
    return tuple(d + '/' for d in found)


# The node's consensus, the vault's programs and the ledger's step with its books.
TIP = re.compile(r'panzk/crates/solana-squared-(?:runtime|node)/src/(?:.*/)?(?:core|sequencer|committee|producers)(?:/|\.rs$|_)|'
                 r'dsig-v2/crates/(?:solana-squared-sbf|crossing-counter-sbf|dsig-solana-wire)/|solana-lift/lean/|'
                 r'panzk/crates/panzk-ledger/src/solana_squared/step|panzk/lean/PanZk/Zkvm/SolanaSquared')


def retry_jobs(previous, selected, old, tree, edited=(), receipts=None):
    """Compare consecutive candidate trees, not the moving shared checkout.

    No compiler or test reads the list of gates, and a row that selects other
    tests makes another job. For the paths of TIP a new row counts all the same.
    """
    shared = {'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'rust-toolchain', 'scripts/registries.py', 'scripts/check-artifacts'}
    sensitive = any(TIP.match(f) for f in edited)
    delta = {f for f in old.files.keys() | tree.files.keys() if old.files.get(f) != tree.files.get(f)}
    lake_config = any(Path(f).name in ('lakefile.toml', 'lakefile.lean', 'lean-toolchain', 'lake-manifest.json')
                      for f in delta)
    roots = {}
    emitting = any(j.args[0] == 'scripts/emit-all' for j in selected)

    conditional = {}

    def needed(job):
        if job.args[0] == 'git':  # diff --check, restricted to our own delta
            return False
        if job not in previous:
            return True
        if job.args[0] == 'lake':
            prior = next(j for j in previous if j == job)
            return lake_config or prior.sources != job.sources or bool(job.sources & delta)
        if job.args[0] == 'scripts/emit-all':
            return True  # the emission cache decides which jobs have changed
        if job.engine == 'desk' or job.args[0] == 'cargo':
            crate = cargo_package(job)
            if crate not in roots:
                roots[crate] = cargo_roots(tree, crate)
            if not roots[crate] or any(
                    f in shared or registries.matches(f, ARTS) or (sensitive and registries.matches(f, GATES)) or
                    f.startswith(roots[crate] + ('.cargo/', 'scripts/emit')) for f in delta):
                return True
            # Emitting plans always put Rust on the pool, after the emitters.
            # Inputs supplied by a gate's environment may live outside the
            # generated inventory. For these, and unknown jobs, run as before.
            if emitting and receipts and job in receipts and job.engine == "lb" and not job.env:
                conditional[job] = receipts[job]
            return emitting
        if 'scripts/test_integrator.py' in job.args and 'scripts/integrator.py' in delta:
            return True
        if job.cwd != '.':
            directory = 'dreggference/web' if job.cwd.startswith('dreggference/web') else job.cwd
            return any(f.startswith(directory + '/') for f in delta)
        return bool(set(job.args) & delta)
    return [replace(job, prior_inputs=conditional[job]) if job in conditional else job
            for job in selected if needed(job)]
