"""Compare exact distances of Cartesian evaluation spaces and their Schur squares.

Run with python3 -B dreggference/scripts/hyperbolic_screen.py. Distinct evaluation
points in each axis suffice. This does not estimate a proximity test's error.
"""
from heapq import heappop, heappush
from itertools import product
from math import prod


def hyperbolic(n, m, k):
    """The k largest footprints. Break equal-distance ties by first exponent."""
    queue = [(-n * m, 0, 0)]
    heights = []
    for _ in range(k):
        _, i, j = heappop(queue)
        if j == 0:
            heights.append(0)
            if i + 1 < n:
                heappush(queue, (-(n - i - 1) * m, i + 1, 0))
        heights[i] += 1
        if j + 1 < m:
            heappush(queue, (-(n - i) * (m - j - 1), i, j + 1))
    return heights


def square(heights):
    """Minkowski sum. Entry i stores the *count* of allowed y exponents."""
    out = [0] * (2 * len(heights) - 1)
    for i, x in enumerate(heights):
        for j, y in enumerate(heights):
            out[i + j] = max(out[i + j], x + y - 1)
    return out


def distance(n, m, heights):
    assert 0 < len(heights) <= n and m >= heights[0] > 0
    assert all(a >= b > 0 for a, b in zip(heights, heights[1:]))
    return min((n - i) * (m - h + 1) for i, h in enumerate(heights))


def checks():
    for n, m in [(7, 11), (11, 7), (8, 8)]:
        for k in range(1, 11):
            h = hyperbolic(n, m, k)
            assert sum(h) == k
            best = sorted(((n-i)*(m-j) for i in range(n) for j in range(m)), reverse=True)
            assert distance(n, m, h) == best[k-1]
            support = {(i, j) for i, top in enumerate(h) for j in range(top)}
            expected = {(a+c, b+d) for (a, b), (c, d) in product(support, repeat=2)}
            assert expected == {(i, j) for i, top in enumerate(square(h)) for j in range(top)}
            for shape in (h, square(h)):
                # Exhibit an actual minimum-weight polynomial on the grid in F_13.
                i = min(range(len(shape)), key=lambda x: (n-x)*(m+1-shape[x]))
                j = shape[i] - 1
                weight = sum(bool(prod(x-a for a in range(i))*prod(y-b for b in range(j)) % 13)
                             for x, y in product(range(n), range(m)))
                assert weight == distance(n, m, shape)


def main():
    checks()
    n, m, k = 2048, 4096, 1 << 14
    for label, h in [('64x256', [256]*64), ('128x128', [128]*128),
                     ('hyperbolic', hyperbolic(n, m, k))]:
        assert sum(h) == k
        for kind, shape in [('base', h), ('square', square(h))]:
            d = distance(n, m, shape)
            print(f'{label:12} {kind:6} dim={sum(shape):6} box={len(shape)}x{shape[0]} '
                  f'distance={d} relative={d/(n*m):.6%}')
    print(f'Univariate RS reference: {(n*m-k+1)/(n*m):.6%} '
          f'square={(n*m-2*k+2)/(n*m):.6%}')


if __name__ == '__main__':
    main()
