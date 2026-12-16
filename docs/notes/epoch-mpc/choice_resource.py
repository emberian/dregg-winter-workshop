"""Check ChoiceResource.lean against actual job conflicts and tiny XOR tables.

Each edge is a mandatory job requiring one slot at both its endpoints.
Alice pins AX, Bob pins BY. All other colors can be chosen jointly later.
Python 3.10+, standard library. Run with python3 -B choice_resource.py.
"""
from functools import cache
from itertools import combinations, product


def wiring(n, x, y):
    """Four wires. P=(12), Q=(01)(23). The commutator swaps 03 and 12
    exactly on a joint 1. Only one owner's bit affects each bank.
    The bank endpoints at even layers are on the same side as X and Y.
    """
    edges = [('A', (0, 0)), ('B', 'Y')]
    identity = range(4)
    for i in range(n):
        p = (0, 2, 1, 3) if x >> i & 1 else identity
        q = (1, 0, 3, 2) if y >> i & 1 else identity
        for layer, perm in enumerate((p, q, p, q), start=4*i):
            edges.extend(((layer, j), (layer+1, perm[j])) for j in range(4))
    edges.extend([((4*n, 0), 'B'), ((4*n, 3), 'C'), ('C', 'Y')])
    return edges


def conflicts(edges):
    incident = {}
    for i, (u, v) in enumerate(edges):
        for vertex in (u, v):
            incident.setdefault(vertex, []).append(i)
    assert max(map(len, incident.values())) == 2
    graph = [set() for _ in edges]
    for jobs in incident.values():
        for i, j in combinations(jobs, 2):
            graph[i].add(j)
            graph[j].add(i)
    assert 1 not in graph[0]
    return graph


def extends(graph, a, b, slots):
    """Two colors force all neighbors, and a free component can be flipped.
    With three, plain greedy works as each job has at most two neighbors.
    No switch identities, endpoint paths or inner products are used here.
    """
    colors = {0: a, 1: b}
    if slots == 2:
        for seed in range(len(graph)):
            if seed >= 2 and seed in colors:
                continue
            colors.setdefault(seed, 0)
            stack = [seed]
            while stack:
                i = stack.pop()
                for j in graph[i]:
                    if j not in colors:
                        colors[j] = 1 - colors[i]
                        stack.append(j)
                    elif colors[j] == colors[i]:
                        return False
    else:
        for i in range(2, len(graph)):
            used = {colors[j] for j in graph[i] if j in colors}
            colors[i] = min(set(range(slots)) - used)
    assert len(colors) == len(graph)
    assert all(colors[i] != colors[j] for i, js in enumerate(graph) for j in js)
    return True


def check_jobs():
    for n in range(1, 6):
        worlds = 1 << n
        for x, y in product(range(worlds), repeat=2):
            edges = wiring(n, x, y)
            assert len(edges) == 16*n + 5
            graph = conflicts(edges)
            for slots in (2, 3):
                for a, b in product(range(slots), repeat=2):
                    ok = extends(graph, a, b, slots)
                    assert ok == (slots == 3 or a ^ b == (x & y).bit_count() % 2)
        print(f'n={n} jobs={len(edges)} worlds={worlds**2} '
              f'pinned cases={worlds**2 * 13}')


def normalized(rows, columns):
    """Rows stored as integers. Make column zero constant by local flips."""
    mask = (1 << columns) - 1
    return tuple(sorted({r ^ (mask if r & 1 else 0) for r in rows}))


def dimension(rows):
    """Affine dimension over F2. The first row is Bob's local offset."""
    pivots = {}
    for r in rows[1:]:
        v = r ^ rows[0]
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


@cache
def messages(rows, k):
    """Exact minimum alphabet with k XOR-combined ideal bit transfers.
    Partition normalized rows into affine flats of dimension at most k.
    Any covered row can be assigned to just one flat. Try every possible
    message class of the first row and recurse on the uncovered rows.
    """
    if not rows:
        return 0
    if dimension(rows) <= k:
        return 1
    best = len(rows)
    for size in range(1, min(1 << k, len(rows)) + 1):
        for others in combinations(rows[1:], size - 1):
            block = rows[:1] + others
            if dimension(block) <= k:
                rest = tuple(r for r in rows if r not in block)
                best = min(best, 1 + messages(rest, k))
    return best


def direct_classes(columns, k):
    """Independent enumeration of all attainable one-message row sets.
    Enumerate Bob's offset and k selector truth tables. Each transfer's
    four sender offers contribute 0, 1, the selector or its complement.
    Alice can also flip her pin. Normalize only after enumerating offers.
    """
    mask = (1 << columns) - 1
    classes = set()
    for offset, *selectors in product(range(mask + 1), repeat=k + 1):
        possible = {offset, offset ^ mask}
        for s in selectors:
            possible = {r ^ z for r in possible for z in (0, mask, s, s ^ mask)}
        classes.add(frozenset(normalized(possible, columns)))
    return classes


def check_tables():
    # Exhaustive tiny XOR games. Compare two independent routes to the
    # optimal alphabet, for all 4x4 Boolean tables and k=0,1,2,3.
    cols = 4
    tables = range(1 << cols)
    normalized_sets = {normalized(t, cols) for t in product(tables, repeat=4)}
    for k in range(4):
        classes = direct_classes(cols, k)
        cover = {frozenset(): 0}
        for rows in sorted(normalized_sets, key=len):
            goal = frozenset(rows)
            cover[goal] = 1 + min(cover[goal - c] for c in classes if goal & c)
            assert cover[goal] == messages(rows, k)
    print(f'{len(tables)**4} tables, {len(normalized_sets)} normalized row sets, '
          'all budgets matched direct search')
    for n in range(1, 4):
        domain = range(1 << n)
        ip = tuple(sum(((x & y).bit_count() % 2) << y for y in domain) for x in domain)
        curve = [messages(normalized(ip, len(domain)), k) for k in range(n+1)]
        assert curve == [1 << (n-k) for k in range(n+1)]
        print(f'inner product n={n}, alphabet sizes by transfer count {curve}')
    # Four rows fit two public bits but can require three XOR transfers.
    tetra = (0, 2, 4, 8)
    assert [messages(tetra, k) for k in range(4)] == [4, 2, 2, 1]
    # Counterexample to applying the rank bound to arbitrary decoders.
    # Bob optionally ignores the received bit. This reveals it even on
    # skipped inputs, so there is no sender privacy claim.
    skip = (0, 2, 4, 6)  # columns are skip, bit 0, bit 1
    assert [messages(skip, k) for k in range(3)] == [4, 2, 1]
    for x, y in product(range(4), range(3)):
        offers = (x & 1, x >> 1)
        received = offers[int(y == 2)]
        assert (received if y else 0) == (skip[x] >> y & 1)
    print('tetrahedron [4, 2, 2, 1], optional read [4, 2, 1] '
          'or one transfer without XOR recombination')


if __name__ == '__main__':
    check_jobs()
    check_tables()
