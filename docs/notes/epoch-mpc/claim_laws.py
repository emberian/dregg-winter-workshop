"""Exact finite experiments at one ask tick. Run with python3 claim_laws.py.

Ties are uniform among current units, with newcomers shuffled amongst
survivors. No one observes per-order outcomes before irrevocable exit.
This is a different venue rule from FIFO or immutable random rank keys.
The tree uses one leaf per unclaimed order. No private sampler or storage.
The two traces differ in entry history. The collision applies to a claim
algorithm reading only entry snapshots and the final accumulator, not one
that also has access to this history.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb

LIMIT = 4


def law(run, choices=()):
    """Enumerate all branches, replaying the small fixture from scratch."""
    stream = iter(choices)

    class Split(Exception):
        pass

    def choose(options):
        try:
            return next(stream)
        except StopIteration:
            raise Split(options) from None

    try:
        return Counter({run(choose): F(1)})
    except Split as split:
        result = Counter()
        for value, weight in split.args[0]:
            for payout, p in law(run, choices + (value,)).items():
                result[payout] += weight * p
        return result


class Eager:
    """Enumerate equally likely surviving labelled subsets after each fill."""
    def __init__(self, choose):
        self.choose, self.live, self.paid = choose, (), {}

    def enter(self, i, n):
        self.live += (i,) * n
        self.paid[i] = 0

    def fill(self, n):
        keep = len(self.live) - n
        weight = F(1, comb(len(self.live), keep))
        survivors = self.choose((s, weight) for s in combinations(self.live, keep))
        for i in self.paid:
            self.paid[i] += LIMIT * (self.live.count(i) - survivors.count(i))
        self.live = survivors

    def improve(self, price):
        for i in self.live:
            self.paid[i] += price
        self.live = ()

    def exit(self, i):
        x = self.live.count(i)
        self.live = tuple(j for j in self.live if j != i)
        return x, self.paid.pop(i)


class Lazy:
    """Root-only closes. Entry and exit split a single path before editing.

    A node's count is the number left after fills at LIMIT, before any
    terminal improvement. Children still describe an older population.
    Nested uniform subsets give a uniform subset of the older population.
    A strict close freezes that count and the terminal price.
    """
    def __init__(self, choose):
        self.choose = choose
        self.n = [0] * 16
        self.price = [None] * 16
        self.face = {}

    def active(self, t):
        return self.n[t] if self.price[t] is None else 0

    def fill(self, n):
        assert 0 <= n <= self.active(1)
        self.n[1] -= n

    def improve(self, price):
        assert price > LIMIT
        if self.active(1):
            self.price[1] = price

    def edit(self, i, size, t=1):
        if t >= 8:
            remaining, price = self.n[t], self.price[t]
            payout = (self.active(t), LIMIT * (self.face.get(i, 0) - remaining)
                      + (price or 0) * remaining)
            self.n[t], self.price[t] = size, None
            return payout
        a, b = 2*t, 2*t+1
        l, r, k = self.active(a), self.active(b), self.n[t]
        assert 0 <= k <= l+r
        j = self.choose((x, F(comb(l, x)*comb(r, k-x), comb(l+r, k)))
                        for x in range(max(0, k-r), min(k, l)+1))
        for child, count in ((a, j), (b, k-j)):
            # Old generations already closed at a better price stay closed.
            if self.price[child] is None:
                self.n[child], self.price[child] = count, self.price[t]
        self.price[t] = None
        bit = (i >> (3-t.bit_length())) & 1
        payout = self.edit(i, size, a+bit)
        self.n[t] = self.active(a) + self.active(b)
        return payout

    def enter(self, i, n):
        assert 0 <= i < 8 and i not in self.face
        previous = self.edit(i, n)
        assert previous == (0, 0)
        self.face[i] = n

    def exit(self, i):
        payout = self.edit(i, 0)
        del self.face[i]
        return payout


def check(arrivals, owner, harvest=False):
    active = [0] + [i for i, new in enumerate(arrivals, 1) if new]

    def experiment(book):
        book.enter(0, 2)
        for i, (new, fill) in enumerate(zip(arrivals, (1, 2, 1)), 1):
            if new:
                book.enter(i, new)
            book.fill(fill)
        first = book.exit(owner)
        # Cancel and replace, or withdraw only proceeds and recommit all
        # remaining lots. The latter explicitly reveals the residual.
        if harvest and not first[0]:
            pending = [i for i in active if i != owner]
        else:
            book.enter(owner, first[0] if harvest else 2)
            pending = active
        book.fill(1 + first[0] % 2)
        book.improve(7)
        book.enter(6, 2)
        book.fill(1)
        book.improve(9)
        return first, tuple(book.exit(i) for i in pending + [6])

    eager = law(lambda choose: experiment(Eager(choose)))
    lazy = law(lambda choose: experiment(Lazy(choose)))
    assert lazy == eager and sum(lazy.values()) == 1
    return sum((p for (first, _), p in lazy.items() if first[0] == 2), F())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for arrivals, expected in [((0, 5, 0), 0), ((1, 2, 2), F(1, 36))]:
        n, product, earned = 2, F(1), F(0)
        for new, fill in zip(arrivals, (1, 2, 1)):
            n += new
            earned += product * LIMIT * fill / n
            product *= F(n-fill, n)
            n -= fill
        assert (n, product, earned) == (3, F(1, 4), F(3))
        both = check(arrivals, 0)
        assert both == expected
        print(arrivals, "mass", n, "P", product, "S", earned, "Pr[both]", both)
        check(arrivals, 0, harvest=True)
        for i, new in enumerate(arrivals, 1):
            if new:
                check(arrivals, i)
                check(arrivals, i, harvest=True)
    # Permanent independent ranks. C enters after the earlier A or B filled.
    wins = sum(rank[-1] != "C" for rank in permutations("ABC"))
    assert F(wins, 6) == F(2, 3)
    print("12 adaptive joint payout laws matched. Permanent-key newcomer wins 2/3.")
