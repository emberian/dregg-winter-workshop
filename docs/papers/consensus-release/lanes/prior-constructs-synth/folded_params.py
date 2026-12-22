# Folded Reed-Solomon release: privacy threshold reachable with f bundle errors, by the
# Guruswami-Wang linear-algebraic list decoder. n validators, each holds a bundle of m evaluations
# of a polynomial of degree < K; w secret slots; privacy c = floor((K-w)/m); honest agreement t = n-f.
# Decoding condition (interpolation degrees chosen as in GW): unknowns (D+1)s + D + K > n(m-s+1) and
# t(m-s+1) > D + K - 1.
def best_K(n, f, m, s):
    t = n - f
    cons = n * (m - s + 1)
    best = 0
    lo, hi = 1, t * m
    for K in range(hi, 0, -1):
        # smallest D with (D+1)*(s+1) + K - 1 > cons
        D = max(0, -(-(cons - K + 2) // (s + 1)) - 1)
        while (D + 1) * (s + 1) + K - 1 <= cons: D += 1
        if t * (m - s + 1) > D + K - 1:
            return K, D
    return 0, 0
def row(n, m, w=None, field=None):
    f = (n - 1) // 3
    w = m if w is None else w
    best = (0, 0, 0, 0)
    for s in range(1, min(m, 24) + 1):
        K, D = best_K(n, f, m, s)
        c = (K - w) // m if K >= w else -1
        if c > best[0]: best = (c, s, K, D)
    return f, best
import math
print("n   f   m   w | privacy c  (s, K, D) | unique-RS f | GS (route B) | 2f | points n*m")
for n in (100, 400, 1000, 2000):
    f = (n - 1) // 3
    gs = ((n - f) ** 2 - 1) // n   # largest D with (n-f)^2 > n*D ; privacy = D
    for m in (8, 16, 32, 64, 128, 256):
        f_, (c, s, K, D) = row(n, m)
        print(f"{n:4d} {f:3d} {m:3d} {m:3d} | {c:5d}      ({s},{K},{D}) | {f:4d} | {gs:4d} | {2*f:4d} | {n*m}")
