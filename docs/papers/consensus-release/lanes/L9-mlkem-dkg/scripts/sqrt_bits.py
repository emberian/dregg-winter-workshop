# Exhaustive check of the square-root bit trick over GF(3329):
# for x uniform in F_q^*, b = (x / c + 1)/2 with c = canonical root of x^2 in [1,(q-1)/2]
# is a bit, uniform, and independent of the opened y = x^2.
q = 3329
half = (q - 1) // 2
inv2 = pow(2, q - 2, q)
roots = {}
for r in range(1, half + 1):
    roots[r * r % q] = r            # canonical root table: one entry per nonzero square
assert len(roots) == half
count = {0: 0, 1: 0}
per_y = {}
for x in range(1, q):
    y = x * x % q
    c = roots[y]
    b = (x * pow(c, q - 2, q) + 1) * inv2 % q
    assert b in (0, 1)
    count[b] += 1
    per_y.setdefault(y, set()).add(b)
assert all(v == {0, 1} for v in per_y.values())   # each opened y is consistent with both bits
print("q =", q, "q mod 4 =", q % 4, "bits:", count, "every y leaves both bit values possible:", True)
# CBD_2 from 4 bits: exact distribution
from itertools import product
from fractions import Fraction
dist = {}
for a0, a1, b0, b1 in product((0, 1), repeat=4):
    v = a0 + a1 - b0 - b1
    dist[v] = dist.get(v, 0) + Fraction(1, 16)
print("CBD_2 =", {k: str(v) for k, v in sorted(dist.items())})
# probability that a key (6400 squarings) hits at least one x = 0
p0 = 1 / q
print("expected zero-openings per key (6400 draws): %.2f" % (6400 * p0))
