#!/usr/bin/env python3
"""Committee sampling for the anonymity layer (exact hypergeometric tails).

n validators, f = floor((n-1)/3) corrupt (static adversary, committee drawn after corruption by a
public beacon the adversary cannot bias). A committee of k is drawn without replacement.

  any-trust   : privacy fails iff ALL k members are corrupt.
  honest-maj  : privacy fails iff the number of corrupt members is >= ceil(k/2)   (t < k/2 protocols)
  third       : privacy/robustness fails iff corrupt members >= ceil(k/3)        (t < k/3 protocols)

Run: python3 -I committee.py
"""
from math import comb, log2, ceil

def tail(n, f, k, c):
    """P[X >= c], X ~ Hypergeometric(n, f, k)."""
    tot = comb(n, k)
    s = sum(comb(f, x) * comb(n - f, k - x) for x in range(c, min(f, k) + 1))
    return s / tot

def lg(p):
    return float('-inf') if p == 0 else log2(p)

def smallest_k(n, f, kind, target_bits):
    for k in range(1, n + 1):
        c = {'any': k, 'half': ceil(k / 2), 'third': ceil(k / 3)}[kind]
        if c == 0:
            continue
        if lg(tail(n, f, k, c)) <= -target_bits:
            return k
    return None

for n in (100, 2000):
    f = (n - 1) // 3
    print(f"n={n} f={f}")
    print("  k   log2 P[all corrupt]  log2 P[>=k/2 corrupt]  log2 P[>=k/3 corrupt]")
    for k in (2, 3, 4, 8, 16, 20, 32, 34, 40, 64, 100, 200, 400):
        if k > n:
            continue
        print(f"  {k:<4d}{lg(tail(n,f,k,k)):>12.1f}{lg(tail(n,f,k,ceil(k/2))):>22.1f}{lg(tail(n,f,k,ceil(k/3))):>22.1f}")
    for bits in (40, 64):
        print(f"  smallest k for 2^-{bits}: any-trust {smallest_k(n,f,'any',bits)}, "
              f"honest-majority {smallest_k(n,f,'half',bits)}, third {smallest_k(n,f,'third',bits)}")
