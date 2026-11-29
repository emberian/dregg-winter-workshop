"""How the cyclotomic polynomials Phi_m near degree 64 split modulo p61 (notes/compress.md).

Phi_m factors modulo a prime p not dividing m into phi(m) / k irreducibles of degree k, where k
is the multiplicative order of p modulo m.
"""
from math import gcd

P61 = 2**61 - 2**54 + 1


def phi(m):
    return sum(1 for a in range(1, m + 1) if gcd(a, m) == 1)


def order(p, m):
    k, x = 1, p % m
    while x != 1:
        x = x * p % m
        k += 1
    return k


for m in [53, 59, 67, 71, 79, 83, 128, 160, 192]:
    k = order(P61, m)
    print(f"m={m:3d} degree {phi(m):3d}: {phi(m) // k} factor(s) of degree {k}")
