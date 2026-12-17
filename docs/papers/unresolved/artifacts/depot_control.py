"""Exact enumeration for the depot example. No network, ledger or cryptography."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def views(n, k, t, where, fresh):
    sets = [frozenset(s) for s in combinations(range(n), k) if where in s]
    histories = product(sets, repeat=t) if fresh else ((a,)*t for a in sets)
    return Counter(histories)


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    count = 0
    for n in range(2, 8):
        for k in range(1, n+1):
            for t in range(1, 4):
                for fresh in (False, True):
                    a = views(n, k, t, 0, fresh)
                    b = views(n, k, t, 1, fresh)
                    assert a.total() == b.total()
                    tv = Q((a-b).total(), a.total())
                    overlap = Q(sum(len(frozenset.intersection(*h))*p
                                    for h, p in a.items()), a.total())
                    assert tv == 1 - Q(k-1, n-1)**(t if fresh else 1)
                    assert k >= overlap == 1 + (n-1)*(1-tv)
                    count += 1
                    if (n,k) == (4,2):
                        print("epochs", t, "fresh" if fresh else "fixed",
                              "distance", tv, "expected intersection", overlap)
    print(count, "finite laws checked for a representative pair by symmetry")


if __name__ == '__main__':
    run()
