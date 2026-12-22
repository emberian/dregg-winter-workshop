#!/usr/bin/env python3
"""Arora-Ge / Groebner cost for binary-error LWE with m = C*n samples.

Two estimates:
 (1) the closed form of Albrecht-Cid-Faugere-Fitzpatrick-Perret, eprint 2014/1018,
     Theorem (iii): time 2^{omega * n * (1+beta) * H2(beta/(1+beta))},
     beta = C - 1/2 - sqrt(C(C-1)).
 (2) degree of regularity of a semi-regular system of m quadrics in n variables:
     first non-positive coefficient of (1-z^2)^m / (1-z)^n, then
     cost = binom(n+d, d)^omega.
Run: python3 ag_estimate.py
"""
from math import comb, log2, sqrt


def h2(x):
    return -x * log2(x) - (1 - x) * log2(1 - x)


def acfp(n, m, omega):
    c = m / n
    beta = c - 0.5 - sqrt(c * (c - 1))
    return omega * n * (1 + beta) * h2(beta / (1 + beta))


def dreg(n, m, maxd=400):
    # coefficients of (1-z^2)^m * (1-z)^(-n)
    num = [0] * (maxd + 1)
    for j in range(0, maxd // 2 + 1):
        if j > m:
            break
        num[2 * j] = (-1) ** j * comb(m, j)
    for d in range(maxd + 1):
        s = 0
        for i in range(d + 1):
            if num[i]:
                s += num[i] * comb(n - 1 + d - i, d - i)
        if s <= 0:
            return d
    return None


print("binary-error LWE, dimension n, m samples, q irrelevant to the algebraic attack")
print(f"{'n':>6} {'m':>6} {'C':>5} | {'ACFP bits w=2':>14} {'w=2.37':>8} | {'d_reg':>5} {'log2 binom':>10} {'bits w=2':>9}")
for n, m in [(512, 6144), (768, 6144), (1024, 6144), (1536, 6144), (768, 3072), (768, 1536),
             (256, 6144), (384, 6144), (768, 12288)]:
    d = dreg(n, m)
    lb = log2(comb(n + d, d))
    print(f"{n:>6} {m:>6} {m/n:>5.1f} | {acfp(n, m, 2):>14.0f} {acfp(n, m, 2.37):>8.0f} | {d:>5} {lb:>10.0f} {2*lb:>9.0f}")
