"""Exact certificates for the power-basis ceilings in docs/notes/ring71-metric.md."""
from fractions import Fraction as Q
from math import factorial, isqrt

N = 71


def sine(x, terms):
    # Alternating Taylor bounds on [0, 1].
    assert 0 <= x <= 1
    return sum((-1)**i * x**(2*i+1) / factorial(2*i+1) for i in range(terms))


def certificate(t1, t2, cap, bound):
    # Squared Fourier peak via signed roots on a regular 142-gon.
    lo = Q(333, 106) / (2*N)
    hi = Q(355, 113) / (2*N)
    peak = sum(sine(k*hi, 5) for k in [t1+t2, t2]) / sine(lo, 2)
    assert peak**2 <= cap
    half_energy = N*(t1+4*t2)//2
    remainder = half_energy - cap
    assert 0 <= remainder <= cap < bound
    assert sum(2*Q(a, bound-a) for a in (cap, remainder)) <= 1
    ceiling = isqrt(bound-1)+1

    # A legal challenge and one integer power iteration of M^T M.
    c = [(-1)**i * (1 + (t1//2 <= i < t1//2+t2)) if i < t1+t2 else 0
         for i in range(N)]
    assert c[-1] == 0
    assert [list(map(abs, c)).count(k) for k in (1, 2)] == [t1, t2]
    d = N-1
    matrix = [[c[(i-j) % N]-c[d-j] for j in range(d)] for i in range(d)]

    def apply(rows, x):
        return [sum(a*b for a, b in zip(row, x)) for row in rows]

    x = [c[d-j] for j in range(d)]
    x = apply(zip(*matrix), apply(matrix, x))
    y = apply(matrix, x)
    ratio = Q(sum(v*v for v in y), sum(v*v for v in x))
    assert (ceiling-1)**2 < ratio <= bound
    print(f'C({t1},{t2})  {ratio} <= max squared norm <= {bound}  ceiling {ceiling}')


if __name__ == '__main__':
    certificate(30, 11, 2163, 7183)
    certificate(28, 9, 1764, 6079)
