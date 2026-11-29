#!/usr/bin/env python3
"""Collect the OpenTheory articles of some HOL4 theories and all their ancestors.

usage: collect.py OUTDIR ROOT_THEORY... -- TREE...
       collect.py --plan ROOT_THEORY... -- TREE...

Each TREE is a built HOL4 or CakeML source tree (logging kernel).  Every
<thy>Theory.dat found under the trees gives the theory's directory and its
direct parents.  The ancestor closure of the root theories is written to
OUTDIR in a parents-first order: <thy>.ot.art.xz for each theory that has an
article next to its script, plus ORDER (one file name per line, the order to
link them in) and MANIFEST.tsv (theory, tree-relative path, lines, sha256 of
the uncompressed article, and the theory's id: the SHA-1 of its .dat, which
is what its children record).  Every parent edge walked is checked against
that id, so a closure mixing theories from different builds is refused.  Theories without an article (the primitive theory
min, and any theory the logging kernel did not log) are listed in MISSING, and
on stderr; nothing is invented for them.

With --plan nothing is written: each theory of the closure that has a script
is printed as "<directory> <theory>", parents first, for building its article
(Holmake <theory>.ot.art in that directory).
"""
import hashlib
import lzma
import os
import re
import sys

HEADER = re.compile(r'\(theory\s*\(\s*"([^"]+)"((?:\s*\("[^"]+"\s*\.\s*"[0-9a-f]*"\))*)\s*\)')
PARENT = re.compile(r'\("([^"]+)"\s*\.\s*"([0-9a-f]*)"\)')


# HOL4's primitive theory: it has no script, no .dat and no article.
PRIMITIVE = {'min'}


def index(trees):
    thys = {}
    for tree in trees:
        for d, dirs, files in os.walk(tree):
            dirs[:] = [x for x in dirs if x != '.git']
            for f in files:
                if not f.endswith('Theory.dat'):
                    continue
                path = os.path.join(d, f)
                with open(path, errors='replace') as h:
                    head = h.read(65536)
                m = HEADER.match(head)
                if not m:
                    sys.exit(f'cannot parse theory header of {path}')
                name = m.group(1)
                # (parent, SHA-1 of the parent's .dat file when this one was written)
                parents = PARENT.findall(m.group(2))
                with open(path, 'rb') as h:
                    dat_sha1 = hashlib.sha1(h.read()).hexdigest()
                # objects live in <dir>/.hol/objs; the article sits in <dir>
                src = d[:-len('/.hol/objs')] if d.endswith('/.hol/objs') else d
                if name in thys:
                    sys.exit(f'theory {name} has two .dat files: {thys[name][3]} and {path}')
                thys[name] = (src, parents, tree, path, dat_sha1)
    return thys


def closure(thys, roots):
    order, state = [], {}

    def visit(t):
        if state.get(t) == 'done':
            return
        if state.get(t) == 'active':
            sys.exit(f'cycle through {t}')
        if t not in thys:
            if t in PRIMITIVE:
                state[t] = 'done'
                order.append(t)
                return
            sys.exit(f'no built theory {t}')
        state[t] = 'active'
        for p, h in thys[t][1]:
            # the parent on disk must be the one this theory was built against
            if p in PRIMITIVE and p not in thys:
                if h != '':
                    sys.exit(f'{t}: primitive parent {p} recorded with id {h}')
            elif p in thys and thys[p][4] != h:
                sys.exit(f'{t} was built against {p} with .dat SHA-1 {h}, but '
                         f'{thys[p][3]} has {thys[p][4]}: rebuild {t}')
            visit(p)
        state[t] = 'done'
        order.append(t)

    for r in roots:
        visit(r)
    return order


def main(argv):
    if '--' not in argv or len(argv) < 4:
        sys.exit(__doc__)
    i = argv.index('--')
    out, roots, trees = argv[1], argv[2:i], argv[i + 1:]
    if not roots or not trees:
        sys.exit('no root theories or no trees given\n' + __doc__)
    thys = index(trees)
    order = closure(thys, roots)
    if out == '--plan':
        for t in order:
            if t in PRIMITIVE:
                continue
            if not os.path.exists(os.path.join(thys[t][0], f'{t}Script.sml')):
                sys.exit(f'{t}: no {t}Script.sml in {thys[t][0]} to build an article from')
            print(thys[t][0], t)
        return
    os.makedirs(out, exist_ok=True)
    names, manifest, missing = [], [], []
    for t in order:
        if t in PRIMITIVE:
            missing.append(t)
            continue
        src, _, tree, _, dat_sha1 = thys[t]
        art = os.path.join(src, f'{t}.ot.art')
        if not os.path.exists(art):
            missing.append(t)
            print(f'missing article: {t} ({src})', file=sys.stderr)
            continue
        with open(art, 'rb') as h:
            data = h.read()
        rel = os.path.relpath(art, tree)
        manifest.append((t, os.path.basename(os.path.normpath(tree)), rel,
                         data.count(b'\n'), hashlib.sha256(data).hexdigest(), dat_sha1))
        name = f'{t}.ot.art.xz'
        with open(os.path.join(out, name), 'wb') as h:
            h.write(lzma.compress(data, preset=9))
        names.append(name)
    with open(os.path.join(out, 'ORDER'), 'w') as h:
        h.write(''.join(n + '\n' for n in names))
    with open(os.path.join(out, 'MANIFEST.tsv'), 'w') as h:
        h.write('theory\ttree\tpath\tlines\tsha256\ttheory_id\n')
        for row in manifest:
            h.write('\t'.join(str(x) for x in row) + '\n')
    with open(os.path.join(out, 'MISSING'), 'w') as h:
        h.write(''.join(t + '\n' for t in missing))
    print(f'{len(names)} articles, {len(missing)} theories without one', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv)
