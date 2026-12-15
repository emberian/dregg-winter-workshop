"""Exact small-field check of the conditional rank in shared-round-algebra.md."""
from functools import reduce
from itertools import product
from operator import xor

# GF(16), x^4 + x + 1. All ranks are over GF(16).
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (0x13 if x & 8 else 0)
        y >>= 1
    return z


def prod(xs):
    return reduce(mul, xs, 1)


def add(xs):
    return reduce(xor, xs, 0)


inv = {x: prod([x] * 14) for x in range(1, 16)}
assert all(mul(x, inv[x]) == 1 for x in inv)


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            j = next(i for i, x in enumerate(row) if x)
            if j not in pivots:
                pivots[j] = [mul(x, inv[row[j]]) for x in row]
                break
            row = [x ^ mul(row[j], y) for x, y in zip(row, pivots[j])]
    return len(pivots)


def interpolate(values, r):
    nodes = range(len(values))
    return add(prod([v] + [mul(r ^ j, inv[i ^ j]) for j in nodes if i != j])
               for i, v in enumerate(values))


def cube(n):
    return product((0, 1), repeat=n)


def rounds(f, r, d):
    # Enumerate actual Boolean suffix sums, independently of the recurrence.
    assert add(f(x) for x in cube(len(r))) == 0
    messages = []
    claim = 0
    for i, coin in enumerate(r):
        full = [add(f(r[:i] + (x,) + tail) for tail in cube(len(r) - i - 1))
                for x in range(d + 1)]
        assert full[0] ^ full[1] == claim
        messages.extend(full[:1] + full[2:])
        claim = interpolate(full, coin)
    assert claim == f(r)
    return messages


def check(r, d):
    n = len(r)
    widths = (n, n - 1, n - 2)
    h = len(widths)
    k = n * d
    # Each row is the effect of changing one independent random coordinate.
    naive = [rounds(lambda z: prod([z[i]] * j), r, d)
             for i in range(n) for j in range(d + 1)]
    assert rank(naive) == d + 1

    bank = []
    for i in range(n):
        for power in [0] + list(range(2, d + 1)):
            def mask(z):
                x = z[i]
                v = 1 if power == 0 else prod([x] * power) ^ x
                return mul(v, prod(z[i + 1:]))
            bank.append(rounds(mask, r, d) + [0] * h + [mask(r)])
    assert rank([row[:k] for row in bank]) == k
    assert rank([row[-1:] for row in bank]) == 1

    # A host with m variables enters on the last m challenges. Its variation
    # at the inactive all-ones row contributes M(z)=prod(z), W(z)=1+z[-1].
    # The Boolean dot product stays fixed but the product at r can change.
    weights = [mul(i + 2, 1 ^ r[-1]) for i in range(h)]
    pads = []
    for i, m in enumerate(widths):
        msgs = [0] * (d * (n - m)) + rounds(
            lambda z: prod([i + 2, 1 ^ z[-1], *z]), r[-m:], d)
        values = [0] * h
        values[i] = prod(r[-m:])
        pads.append(msgs + values + [0])

    # Free coordinates determine the last claim under fixed insertions.
    for row in bank + pads:
        claim = 0
        for i, coin in enumerate(r):
            sent = row[d * i:d * (i + 1)]
            claim = interpolate([sent[0], claim ^ sent[0]] + sent[1:], coin)
        assert claim == row[-1] ^ add(mul(w, y) for w, y in zip(weights, row[k:-1]))

    visible = sum(bool(prod(r[-m:])) for m in widths)
    joint = rank(bank + pads)
    assert joint == rank([row[:-1] for row in bank + pads]) == k + visible
    if visible == h:
        # Reuse one pad across all three hosts, or reveal the whole bank.
        tied = list(map(add, zip(*pads)))
        assert rank(bank + [tied]) == k + 1
        identity = [[int(i == j) for j in range(k)] for i in range(k)]
        revealed = [row + unit for row, unit in zip(bank, identity)]
        assert rank(revealed) - rank(identity) == 0
    return rank(naive), k, k - 1, visible, joint


if __name__ == '__main__':
    print('coins, degree -> separable, triangular, given endpoint, visible pads, joint')
    for coins in [(2, 3, 4, 5), (1, 1, 1, 1), (0, 3, 4, 5), (2, 3, 4, 0)]:
        for degree in (2, 3):
            print(coins, degree, '->', check(coins, degree))
