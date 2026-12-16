"""Exact finite check of two successive exits from a single equal-price bin."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def draws(n, owned, sold):
    for k in range(max(0, sold - (n - owned)), min(sold, owned) + 1):
        yield k, Fraction(comb(owned, k) * comb(n - owned, sold - k), comb(n, sold))


def layouts(n, a, b):
    # A taps first. B and a third LP survive in their previous relative order.
    for positions in combinations(range(n), a):
        for other in combinations(range(n-a), b):
            yield positions, other


def experiment(n, a, b, orders, sold):
    # Observe A's sold count, then let the trader choose the next signed
    # request from it. This includes reversing direction and exhausting a side.
    def advance(k, request):
        return max(0, min(n-a, sold - k + request))

    for adaptive in (False, True):
        for delta in range(-n, n+1):
            def request(k):
                return delta if not adaptive or k % 2 == 0 else -delta

            count = Counter()
            for left, right in orders:
                k = sum(i < sold for i in left)
                cursor = advance(k, request(k))
                count[k, sum(i < cursor for i in right)] += 1
            fixed = {pair: Fraction(c, len(orders)) for pair, c in count.items()}
            deferred = {
                (k, j): pk * pj
                for k, pk in draws(n, a, sold)
                for j, pj in draws(n-a, b, advance(k, request(k)))
            }
            assert fixed == deferred
            yield 1


if __name__ == "__main__":
    cases = 0
    for n in range(3, 9):
        for a in range(1, n-1):
            for b in range(1, n-a):
                orders = list(layouts(n, a, b))
                for sold in range(n+1):
                    cases += sum(experiment(n, a, b, orders, sold))
    print("Fixed and deferred exit distributions agree in", cases, "cases")
    print("N=10, A=4, sold=5:", dict(draws(10, 4, 5)))
