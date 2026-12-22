# L13 arithmetic. Run: python3 -I numbers.py
from math import comb, log2, ceil

CT, U, V, WRAP = 1088, 960, 128, 48   # ML-KEM-768 ct, its u and v parts; wrapped share 32 B + 16 B tag
SEED = 64

print("== 1. policy ciphertext bytes (payload and header excluded)")
print("leaves  n    A(per-leaf KEM)   A+mKEM(shared u)   B(one key per leaf)")
for leaves in (1, 2, 4, 8, 30):
    for n in (16, 100, 400):
        a = leaves * n * (CT + WRAP)
        m = U + leaves * n * (V + WRAP)
        b = leaves * (CT + WRAP)
        print(f"{leaves:6d} {n:4d} {a:14,d} {m:18,d} {b:18,d}")

print("\n== 2. dyadic cover of an interval inside [0, 2^k)")
def cover(a, b):          # canonical dyadic cover of [a, b)
    out = 0
    while a < b:
        step = a & -a if a else 1 << (b.bit_length())
        while a + step > b:
            step >>= 1
        out += 1
        a += step
    return out
for k in (8, 12, 16, 20):
    N = 1 << k
    worst = max(cover(1, N - 1), cover(1, N // 2 + N // 4 - 1))
    # exhaustive for small k
    if k <= 10:
        worst = max(cover(a, b) for a in range(N) for b in range(a + 1, N + 1))
    print(f"k={k:2d}  N={N:8d}  worst cover={worst}  bound 2(k-1)={2*(k-1)}  releases per event (path)={k+1}")

print("\n== 3. sender-sampled roster of m out of n operators, c corrupt in the full set")
def hyper_tail(n, c, m, x):   # P[corrupt in sample >= x]
    return sum(comb(c, i) * comb(n - c, m - i) for i in range(x, min(c, m) + 1)) / comb(n, m)
print(" n   c   m   t'   P[secrecy lost]=P[corrupt>=t']   P[stall]=P[honest<t']")
for n, c in ((100, 33), (100, 20), (100, 10), (400, 133), (400, 80)):
    for m in (20, 40):
        best = None
        for t in range(1, m + 1):
            sec = hyper_tail(n, c, m, t)
            stall = hyper_tail(n, c, m, m - t + 1)   # corrupt >= m-t+1 <=> honest < t
            worst = max(sec, stall)
            if best is None or worst < best[0]:
                best = (worst, t, sec, stall)
        _, t, sec, stall = best
        print(f"{n:4d} {c:3d} {m:3d} {t:3d}   {sec:.2e}   {stall:.2e}   ct bytes={m*(CT+WRAP):,}")

print("\n== 4. wide calendar under A (per operator)")
KEYGEN_US = 30.0     # assumed ML-KEM-768 keygen cost, microseconds (not measured here)
for lanes, k, rounds in ((16, 4, 7200), (1000, 4, 7200), (1000, 4, 216000)):
    slots = lanes * k * rounds
    print(f"lanes={lanes} outcomes={k} rounds/day={rounds}: slots/day={slots:,}  keygen CPU={slots*KEYGEN_US/1e6/60:.1f} min  "
          f"pk bytes if stored={slots*1184/1e9:.1f} GB  leaf hashes={slots*32/1e6:.0f} MB  depth={ceil(log2(slots))}")
print("release bytes in one vote, A: lanes resolved x 64:", [(r, r * SEED) for r in (1, 16, 100, 1000)])

print("\n== 5. branch-sealed disclosure, k branches, n operators (A, A+mKEM, B)")
for k in (2, 4, 8):
    n = 100
    print(f"k={k}: A={k*n*(CT+WRAP):,}  A+mKEM={U + k*n*(V+WRAP):,}  B={k*(CT+WRAP):,}")

print("\n== 6. mask-sum release over A: order bytes, T buckets of w bits, n operators")
def order(n, T, wbits, pack=1, mkem=False):
    share = ceil(T / pack) * wbits // 8
    per = (V if mkem else CT) + share + 16
    return (U if mkem else 0) + n * per + T * wbits // 8      # + the masked vector itself
for T in (64, 256, 1024):
    for n in (16, 100):
        print(f"T={T:5d} n={n:3d}: plain={order(n,T,32):,}  mKEM={order(n,T,32,mkem=True):,}  "
              f"mKEM+pack12={order(n,T,32,pack=12,mkem=True):,}")
print("aggregate share released per operator per batch (bytes):", [(T, T * 4) for T in (64, 256, 1024)])

print("\n== 7. Tulva sets that cover a 67-of-100 quorum (min(t, K-t) = 33 needs window w >= 33)")
print("only K=128, w=64 rows (S.4 / L.4) qualify among Table 1; K=128, w=16 and K=512, w=16 do not")
