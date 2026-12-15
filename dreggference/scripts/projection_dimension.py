"""Exact finite enumeration and integer controls for docs/notes/projection-dimension.md."""
from collections import defaultdict
from itertools import product

P = 3


def rank(rows):
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if a % P == 0:
                continue
            if i not in basis:
                basis[i] = [(x * pow(a, -1, P)) % P for x in row]
                break
            row = [(x - a * y) % P for x, y in zip(row, basis[i])]
    return len(basis)


def score(x, c):
    return tuple(a * b for a in x for b in c)


def observe(rows, w):
    return tuple(sum(a * b for a, b in zip(row, w)) % P for row in rows)


def check(label, cache, requests, expected):
    # Compare the exact set of answers in every nonempty cache fiber to the
    # number predicted by elimination. All 81 possible two-by-two matrices.
    answers = defaultdict(set)
    for w in product(range(P), repeat=4):
        answers[observe(cache, w)].add(observe(requests, w))
    delta = rank(cache + requests) - rank(cache)
    assert delta == expected
    assert set(map(len, answers.values())) == {P**delta}
    print(f"{label:31} {delta} new trits, {P**delta} possible answers per cache value")


def integer_controls():
    # U all ones and V all +/-1 attain the endpoints of both ranges.
    limits = [128] * 16 + [256] * 120
    for sign in (-1, 1):
        packed = 0
        for bound in limits:
            packed = (packed << (2 * bound).bit_length()) | (sign * bound + bound)
        assert len(packed.to_bytes(168, "big")) == sum((2 * b).bit_length() for b in limits) // 8
        for bound in reversed(limits):
            bits = (2 * bound).bit_length()
            assert (packed % (1 << bits)) - bound == sign * bound
            packed >>= bits
        assert packed == 0

    # Unscaled ternary W.
    k, n = 2048, 6144
    sums = [i % 33 - 16 for i in range(k)]
    # Row i has +1 or -1 in its first |sums[i]| positions and zero elsewhere.
    for offset in (1, 7, 19):
        x = [(i + offset) % 256 - 128 for i in range(k)]
        y = [0] * n
        for a, s in zip(x, sums):
            for j in range(abs(s)):
                y[j] += a if s > 0 else -a
        assert sum(y) == sum(a * s for a, s in zip(x, sums))
    for choices in (3, 2 * n + 1):
        minimum = ((choices**k - 1).bit_length() + 7) // 8
        fixed = (k * (choices - 1).bit_length() + 7) // 8
        print(f"{choices} values per row, {minimum} B minimum, {fixed} B fixed-width")


if __name__ == "__main__":
    a, b, c = (1, 0), (0, 1), (1, 1)
    inputs = [a, b, c]
    one = [score(x, c) for x in inputs]
    full = [score(x, y) for x in inputs for y in (a, b)]
    check("first token, one score", [], one[:1], 1)
    check("first token, both scores", [], full[:2], 2)
    check("three tokens, one score", [], one, 2)
    check("three tokens, both scores", [], full, 4)
    check("known direction, both scores", one[:2], full, 2)
    check("dependent token, both scores", full[:4], full[4:], 0)
    check("paired quadratic queries", [], [score(x, x) for x in inputs], 3)
    integer_controls()
