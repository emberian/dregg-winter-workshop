"""Finite checks for private-dispatch.md. No matching service or proof backend."""
from fractions import Fraction as F
from itertools import combinations, product


def subsets(n, k):
    return [sum(1 << i for i in group) for group in combinations(range(n), k)]


def dispatch():
    cases = 0
    for n in range(1, 9):
        for demand in range(1, n + 2):
            draws = subsets(n, min(n, demand))
            for eligible in range(1 << n):
                fills = [draw & eligible for draw in draws]
                assert all(f.bit_count() <= demand for f in fills)
                for i in range(n):
                    if eligible & (1 << i):
                        count = sum((f >> i) & 1 for f in fills)
                        assert F(count, len(fills)) == F(min(n, demand), n)
                k = eligible.bit_count()
                outside = F(sum(f.bit_count() for f in fills), len(fills))
                assert outside == k * F(min(n, demand), n)
                assert outside <= min(k, demand)
                cases += 1
    print("Eligibility masks and demand cases", cases)


def causal():
    # Rust Plant::step restricted to always available, min=1, initial=0, up=2.
    def plans(capacity, down):
        return [q for q in product(range(capacity + 1), repeat=3)
                if all(-down <= b - a <= 2 for a, b in zip((0,) + q, q))]

    def starts(demand):
        return {(a[0], b[0]) for a, b in product(plans(4, 1), plans(2, 2))
                if tuple(x + y for x, y in zip(a, b)) == demand}

    low, high = starts((2, 0, 0)), starts((2, 6, 6))
    assert low == {(0, 2), (1, 1)} and high == {(2, 0)}
    assert not low & high
    print("Compatible initial outputs for low and high", sorted(low), sorted(high))


def tickets():
    # Sorted matching vs. taking the most expensive eligible ask on arrival.
    def serve(asks, prices):
        stock = list(asks)
        for p in prices:
            options = [a for a in stock if a <= p]
            if not options:
                return False
            stock.remove(max(options))
        return True

    books = ([3] * 6 + [5] * 4, [3] * 5 + [5] * 5)
    tested = accepted = 0
    for size in range(12):
        for seq in product((3, 5), repeat=size):
            both = all(serve(b, seq) for b in books)
            assert both == (size <= 10 and seq.count(3) <= 5)
            tested += 1
            accepted += both
    print("Common price-only sequences accepted", accepted, "of", tested)


def release():
    points = splits = 0
    for lots, width in product(range(1, 33), repeat=2):
        for phase in range(width):
            previous = 0
            for t in range(width + 1):
                due = (lots * t + phase) // width
                assert previous <= due <= lots
                assert abs(due * width - lots * t) < width
                for cut in range(lots + 1):
                    assert min(due, cut) + max(0, due - cut) == due
                    splits += 1
                points += 1
                previous = due
            assert previous == lots
    print("Private schedule points and splits", points, splits)


if __name__ == "__main__":
    dispatch()
    causal()
    tickets()
    release()
