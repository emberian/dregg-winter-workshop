"""Guaranteed total on a frozen portfolio before any draws. No settlement.
Run python3 -B docs/notes/epoch-mpc/claim_floor.py from the workshop root.
"""
from collections import Counter
from itertools import product
from random import Random

from tree_law import OPTIONS, brute, graph


def join(children):
    # Same legal local patterns as the sampler. Minimize over every
    # positive-mass completion instead of sampling one.
    return tuple(min(sum(child[t] for child, t in zip(children, row))
                     for row in rows) for rows in OPTIONS)


TABLE = {mask: join([(0, bit) for bit in mask]) for mask in product((0, 1), repeat=6)}
assert all(b - a in (0, 1) for a, b in TABLE.values())


def combine(children):
    # Only the six marginal bits affect the newly guaranteed amount.
    base = sum(child[0] for child in children)
    mask = tuple(b - a for a, b in children)
    f, t = TABLE[mask]
    return base + f, base + t


def minimum(owned):
    if type(owned) is int:
        return 0, owned
    return combine([minimum(child) for child in owned])


def unowned_components(edges, n, mask):
    labels = list(range(n))
    for (u, v, _), mine in zip(edges, mask):
        if not mine:
            a, b = labels[u], labels[v]
            labels = [a if label == b else label for label in labels]
    return len(set(labels))


def exhaustive():
    spec = ((1,)*6, 1, 1, 1, 1, 1)
    edges, n = graph(spec)
    trees = brute(spec)
    extra = Counter()
    for mask in product((0, 1), repeat=len(edges)):
        parts = (mask[:6], *mask[6:])
        f, t = minimum(parts)
        assert t - f in (0, 1)
        exact = min(sum(mask[i] for i in tree) for tree in trees)
        assert exact == t == unowned_components(edges, n, mask) - 1
        extra[t - sum(minimum(child)[0] for child in parts)] += 1
    print(len(trees), 'trees,', sum(extra.values()), 'portfolios, extra over child floors', extra)


def structured():
    # One whole child owns each edge inside it. Restricting the global
    # tree to a child determines the exact count from its boundary bit.
    child = (0, 1)
    for _ in range(6):
        child = combine([child] * 6)
    assert child == (18662, 18663)
    possible = Counter(child[row[0]] for row in OPTIONS[1])
    assert possible == Counter({18662: 8, 18663: 8})
    print('one whole child, payouts over root patterns', possible)
    # Each root pattern selects exactly three of the six residual units.
    assert all(sum(child[t] for t in row) == 111975 for row in OPTIONS[1])

    rng = Random(516)
    for _ in range(2):
        mask = [1] * (6**6) + [0] * (5 * 6**6)
        rng.shuffle(mask)
        level = [(0, v) for v in mask]
        while len(level) > 1:
            level = [combine(level[i:i+6]) for i in range(0, len(level), 6)]
        print('scattered', sum(mask), 'tickets, guaranteed', level[0][1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('checks need assertions')
    exhaustive()
    structured()
