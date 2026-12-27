# SPDX-License-Identifier: AGPL-3.0-or-later
"""Quick Rust diagnostics and refactoring previews over the pool's in-memory LSP."""
from collections import Counter
import difflib
from pathlib import Path
import re
import time
from urllib.parse import unquote, urlsplit

MOUNT = Path('/w/dww')
# Opt in to individual diagnostics. Never block on an arbitrary RA diagnostic.
CODES = frozenset(('E0004', 'E0609', 'syntax-error'))
# A mismatch between primitive values is distinct from tuple/nominal/unknown
# types inferred across versions of an API. The latter failed historical replay.
PRIMITIVE = r"(?:[ui](?:8|16|32|64|128|size)|f(?:32|64)|bool|char|&(?:'static )?str)"
PRIMITIVE_MISMATCH = re.compile(rf'expected {PRIMITIVE}, found {PRIMITIVE}')
SYMBOL_LIMIT = 3
USER_LIMIT = 3


def local(root, path):
    f = root / path
    if (not path.endswith('.rs') or not f.is_relative_to(root)
            or any(part in ('.git', '..', 'target', '.lb') for part in f.relative_to(root).parts)
            or Path(path).is_absolute() or f.resolve() != f or str(f.relative_to(root)) != path):
        raise ValueError(f'{path}: unsupported path')
    if not f.is_file():
        raise ValueError(f'{path}: new or absent from pool base')
    return f


def uri(path):
    return (MOUNT / path).as_uri()


def relative(url):
    parts = urlsplit(url)
    if parts.scheme == 'file' and not parts.netloc:
        path = Path(unquote(parts.path))
        if path.is_relative_to(MOUNT) and path.suffix == '.rs' and '..' not in path.parts:
            return str(path.relative_to(MOUNT))
    return None


def document(path):
    return {'textDocument': {'uri': uri(path)}}


def modules(source):
    # Include inline modules and multiline declarations. Be conservative about
    # path attributes, include! and macro-generated modules.
    return re.findall(r'(?m)^[^\n]*?\bmod\s+(?:r#)?\w+\s*[;{]|\bpath\s*=\s*[^\]\n]+|\binclude!\s*[^\n]+', source)


def validate(root, changes):
    errors, originals = [], {}
    for path, text in changes.items():
        try:
            if text is None:
                raise ValueError(f'{path}: deletion')
            if Path(path).name in ('Cargo.toml', 'Cargo.lock', 'build.rs', 'rust-toolchain.toml', 'config.toml'):
                raise ValueError(f'{path}: build graph change')
            old = local(root, path).read_text()
            if modules(old) != modules(text):
                raise ValueError(f'{path}: changed mod, path or include! declaration')
            originals[path] = old
        except ValueError as e:
            errors.append(str(e))
    if errors:
        raise ValueError(', '.join(errors))
    return originals


def changed_symbols(symbols, old, new):
    spans = [(i, max(i, j - 1)) for op, i, j, *_ in
             difflib.SequenceMatcher(None, old.splitlines(), new.splitlines()).get_opcodes() if op != 'equal']

    def visit(symbol):
        r = symbol['range']
        if not any(i <= r['end']['line'] and j >= r['start']['line'] for i, j in spans):
            return
        for child in symbol.get('children', []):
            yield from visit(child)
        if symbol['kind'] in (5, 6, 8, 9, 10, 11, 12, 13, 14, 22, 23, 26):
            yield symbol['selectionRange']['start']
    for symbol in symbols:
        yield from visit(symbol)


def references(ra, path, pos):
    params = dict(document(path), position=pos, context={'includeDeclaration': False})
    return ra.call('textDocument/references', params) or []


def users(ra, originals, changes):
    # Ask on the base, before a rename or removal can break name resolution.
    found, positions = set(), []
    for path, old in originals.items():
        if old != changes[path]:
            symbols = ra.call('textDocument/documentSymbol', document(path))
            positions.extend((path, p) for p in changed_symbols(symbols or [], old, changes[path]))
    done = 0
    deadline = ra.deadline
    ra.deadline = min(deadline, time.monotonic() + 1.5)
    try:
        for path, pos in positions[:SYMBOL_LIMIT]:
            for loc in references(ra, path, pos):
                f = relative(loc['uri'])
                if f and f not in changes:
                    found.add(f)
            done += 1
    except TimeoutError:
        ra.notify('$/cancelRequest', {'id': ra.serial})
    finally:
        ra.deadline = deadline
    return sorted(found)[:USER_LIMIT], len(found), len(positions), done


def errors(ra, path):
    result = ra.call('textDocument/diagnostic', document(path))
    if not result or 'items' not in result:
        raise ValueError(f'{path}: no diagnostic report')
    return [(str(item.get('code')), item['message'], item['range']['start']['line'] + 1,
             item['range']['start']['character'] + 1)
            for item in result['items'] if item.get('severity') == 1]


def delta(before, after):
    # Moved errors do not count. Preserve multiplicity for a second copy.
    seen = Counter(x[:2] for x in before)
    for x in after:
        if seen[x[:2]]:
            seen[x[:2]] -= 1
        elif x[0] in CODES or (x[0] == 'E0308' and PRIMITIVE_MISMATCH.fullmatch(x[1])):
            yield x


def offset(lines, pos):
    line, col = pos['line'], pos['character']
    if line == len(lines) and col == 0:
        return sum(map(len, lines))
    if line < 0 or line >= len(lines) or col < 0 or col * 2 > len(lines[line].encode('utf-16-le')):
        raise ValueError('invalid edit range')
    return sum(map(len, lines[:line])) + len(lines[line].encode('utf-16-le')[:2 * col].decode('utf-16-le'))


def preview(ra, changes, edit):
    if not edit:
        raise ValueError('no rename available')
    items = list(edit.get('changes', {}).items())
    for change in edit.get('documentChanges', []):
        if 'textDocument' not in change:
            raise ValueError('rename involves a file operation')
        items.append((change['textDocument']['uri'], change['edits']))
    patches, paths = [], set()
    for url, edits in items:
        path = relative(url)
        if not path or path in paths:
            raise ValueError('rename outside the workspace or in multiple steps')
        paths.add(path)
        old = changes[path] if path in changes else local(ra.root, path).read_text()
        lines = old.splitlines(True)
        new, last = old, len(old)
        ranges = [(offset(lines, e['range']['start']), offset(lines, e['range']['end']), e['newText'])
                  for e in edits]
        for a, b, text in sorted(ranges, reverse=True):
            if not 0 <= a <= b <= last:
                raise ValueError('overlapping edits')
            new, last = new[:a] + text + new[b:], a
        for line in difflib.unified_diff(lines, new.splitlines(True), 'a/' + path, 'b/' + path):
            patches.append(line if line.endswith('\n') else line + '\n\\ No newline at end of file\n')
    if not patches:
        raise ValueError('no edits returned')
    return {'patch': ''.join(patches), 'files': sorted(paths)}


def query(ra, req):
    changes, op = req['changes'], req.get('op', 'look')
    originals = validate(ra.root, changes)
    if not changes or len(changes) > 12:
        raise ValueError('name 1 to 12 Rust files')
    parent = req.get('parent', originals)
    if parent != originals:
        if parent.keys() != changes.keys():
            raise ValueError('incomplete candidate parent')
        validate(ra.root, parent)
    opened = {}

    def enter(path, old):
        ra.notify('textDocument/didOpen', {'textDocument': {
            'uri': uri(path), 'languageId': 'rust', 'version': 1, 'text': old}})
        opened[path] = old

    def change(path, text, version):
        ra.notify('textDocument/didChange', {'textDocument': {'uri': uri(path), 'version': version},
                                             'contentChanges': [{'text': text}]})
    try:
        for path, old in originals.items():
            enter(path, old)
        if op == 'look':
            callers, total, count, done = users(ra, originals, changes)
            for path in callers:
                enter(path, local(ra.root, path).read_text())
            for path in opened:
                if path not in ra.diagnostics:
                    ra.diagnostics[path] = errors(ra, path)
        for path, text in changes.items():
            if text != originals[path]:
                change(path, text, 2)
        if op in ('references', 'rename'):
            path, pos = req['path'], req['position']
            if path not in originals:
                raise ValueError('missing source')
            if op == 'rename':
                params = dict(document(path), position=pos, newName=req['name'])
                return preview(ra, changes, ra.call('textDocument/rename', params))
            locations = []
            for loc in references(ra, path, pos):
                f, start = relative(loc['uri']), loc['range']['start']
                if f:
                    locations.append((f, start['line'] + 1, start['character'] + 1))
            return {'references': sorted(set(locations))}
        # Compare to the built generation and, if different, to the input
        # files on fetched main. A reformat can move a pre-existing error
        # inside the edit. Avoid paying for a third pull on the common miss.
        after = {p: errors(ra, p) for p in opened}
        novel = {p: list(delta(ra.diagnostics[p], after[p])) for p in opened}
        if parent != originals and any(novel.values()):
            for path, text in parent.items():
                if text != changes[path]:
                    change(path, text, 3)
            for path, found in novel.items():
                if found:
                    from_parent = set(delta(errors(ra, path), after[path]))
                    novel[path] = [x for x in found if x in from_parent]
        result = [(p, *e) for p in opened for e in novel[p]]
        return {'errors': result[:30], 'users': callers, 'total': total, 'items': count,
                'examined': done}
    finally:
        # Restore synchronously on the LSP stream, even on a cancelled pull.
        # didClose alone schedules a disk read which can race the next didOpen.
        for path, old in opened.items():
            if path in changes and (changes[path] != old or parent[path] != old):
                change(path, old, 4)
            ra.notify('textDocument/didClose', document(path))


# Mac client. Called from lb before it allocates a workspace or joins a build queue.
def relevant(path):
    return path.endswith('.rs') or Path(path).name in ('Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml') or path == '.cargo/config.toml'


def changed_lines(git, parent, rev, path):
    diff = git('diff', '--no-textconv', '--no-ext-diff', '-U0', parent, rev, '--', path)
    for a, n in re.findall(rb'^@@ -[\d,]+ \+(\d+)(?:,(\d+))? @@', diff, re.M):
        yield range(int(a), int(a) + int(n or 1))


def current_errors(git, base, rev, changes, errors):
    # The built pool can be hours behind. Don't block a candidate for an
    # unrelated line that landed on main, or for a user that has since changed.
    if not errors:
        return errors
    parent = rev + '^'
    affected = set(git('diff', '--name-only', '--no-renames', '-z', base, parent, '--',
                       *changes, *(x[0] for x in errors)).decode().split('\0'))
    result = []
    for e in errors:
        path, _, _, line, _ = e
        if path not in affected or (path in changes and any(line in span for span in changed_lines(git, parent, rev, path))):
            result.append(e)
    return result


def question(args, top):
    import os
    from change_plan import git
    if args.candidate:
        rev = args.candidate
        if not re.fullmatch('[a-f0-9]{40}', rev):
            raise ValueError('expected candidate commit')
        paths = git('diff', '--name-only', '-z', '--no-renames', rev + '^', rev).decode().split('\0')
        gone = set(git('diff', '--name-only', '-z', '--no-renames', '--diff-filter=D', rev + '^', rev).decode().split('\0'))
        changes = {f: None if f in gone else git('show', rev + ':' + f).decode() for f in paths if relevant(f)}
        added = set(git('diff', '--name-only', '-z', '--no-renames', '--diff-filter=A', rev + '^', rev).decode().split('\0'))
        if added.intersection(changes) or gone.intersection(changes):
            reasons = [f'{p}: new file' for p in sorted(added.intersection(changes))]
            reasons += [f'{p}: deletion' for p in sorted(gone.intersection(changes))]
            raise ValueError(', '.join(reasons))
        parent = {f: git('show', rev + '^:' + f).decode() for f in changes}
        return {'changes': changes, 'parent': parent}
    files = args.files
    req = {'op': 'look'}
    if args.references or args.rename:
        if not files:
            raise ValueError('give FILE:LINE:COLUMN (1-based UTF-16)')
        path, line, col = files[0].rsplit(':', 2)
        if min(int(line), int(col)) < 1:
            raise ValueError('line and column start at 1')
        files[0] = path
        req.update(op='rename' if args.rename else 'references', path=os.path.relpath(path, top),
                   position={'line': int(line) - 1, 'character': int(col) - 1}, name=args.rename)
    if not files and not args.copies:
        from change import lane_files
        _, locks = lane_files(args.lane, top)
        files = [f for f in locks if relevant(f)]
    changes = {}
    for src, path in [(f, f) for f in files] + args.copies:
        rel, disk = os.path.relpath(path, top), Path(src)
        if rel.startswith('../') or disk.is_symlink() or not relevant(rel) or rel in changes:
            raise ValueError(f'{path}: expected a unique workspace Rust path')
        changes[rel] = disk.read_text() if disk.exists() else None
    if not changes:
        raise ValueError('name Rust files or lock them on dww')
    return dict(req, changes=changes)


def client(argv, top, boxes, ssh):
    import argparse
    import json
    import os
    import random
    import subprocess
    import sys
    from change_plan import git

    p = argparse.ArgumentParser(prog='lb look', description='Quick Rust diagnostics on named files or your dww locks.')
    p.add_argument('files', nargs='*', metavar='FILE')
    p.add_argument('--lane', default=os.getenv('SWARM_LANE') or os.getenv('LB_LANE'))
    p.add_argument('--box', choices=boxes)
    p.add_argument('--as', dest='copies', nargs=2, action='append', default=[], metavar=('COPY', 'PATH'))
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--references', action='store_true', help='first FILE is FILE:LINE:COLUMN (1-based UTF-16)')
    mode.add_argument('--rename', metavar='NEW', help='first FILE as above, print a patch without applying it')
    mode.add_argument('--status', action='store_true')
    mode.add_argument('--candidate', help=argparse.SUPPRESS)
    args = p.parse_intermixed_args(argv)
    try:
        req = {'op': 'status'} if args.status else question(args, Path(top))
        wire = (json.dumps(req, ensure_ascii=False) + '\n').encode()
        if len(wire) > 12 << 20:
            raise ValueError('question exceeds 12 MiB')
        hosts = [args.box] if args.box else random.sample(boxes, len(boxes))
        deadline = time.monotonic() + (8 if args.candidate else 23)
        for host in hosts:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ValueError('quick look timed out')
            proc = subprocess.run([*ssh(host), 'python3 -B /usr/local/lib/dww-look/rust_look_pool.py ask'],
                                  input=wire, capture_output=True, timeout=remaining)
            data = json.loads(proc.stdout) if proc.returncode == 0 and proc.stdout else {'skipped': 'unavailable'}
            if data.get('skipped') not in ('warming up', 'unavailable', 'busy'):
                break
        if 'skipped' in data:
            raise ValueError(host + ' ' + data['skipped'])
        base = data['base']
        print(f"look: {host} {base[:10]} in {data['seconds']:.2f}s", file=sys.stderr)
        if args.status:
            print(f"ready ({data['health']}), warming {data['warming'] or 'none'}")
        elif args.references:
            for path, line, col in data['references']:
                print(f'{path}:{line}:{col}')
            print(f"{len(data['references'])} workspace references", file=sys.stderr)
        elif args.rename:
            print(data['patch'], end='')
            print(f"preview only, {len(data['files'])} files", file=sys.stderr)
        else:
            print(f"look: {len(req['changes'])} edited files, {data['examined']}/{data['items']} changed items, "
                  f"{len(data['users'])}/{data['total']} direct users" +
                  (' (' + ', '.join(data['users']) + ')' if data['users'] else ''))
            found = data['errors']
            if args.candidate:
                found = current_errors(git, base, args.candidate, req['changes'], found)
                if len(found) != len(data['errors']):
                    print('look: omitted stale pool findings outside this edit')
            if found:
                for path, code, msg, line, col in found:
                    print(f'{path}:{line}:{col}: {code} {" ".join(msg.splitlines())}')
                print('look: this cannot compile')
                return 1
            print('nothing found by a quick look; borrow checking and tests not done')
        return 0
    except subprocess.TimeoutExpired:
        print('look: skipped: quick look timed out', file=sys.stderr)
        return 2
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        print('look: skipped:', exc, file=sys.stderr)
        return 2
