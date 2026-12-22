# Toy check of "folded release": Guruswami-Wang linear-algebraic list decoding of a folded
# Reed-Solomon sharing over GF(3329), with f adversarial bundles, at a privacy threshold above
# what Guruswami-Sudan reaches. Then prune the affine list by anchoring on one bundle.
import numpy as np, sys, time
p = 3329
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
pattern = sys.argv[2] if len(sys.argv) > 2 else "garbage"
n, f, m, s = 61, 20, 32, 5
t = n - f
cons = n * (m - s + 1)
K = 1035
D = 112
assert (D + 1) * s + D + K > cons and t * (m - s + 1) > D + K - 1
w = m; c = (K - w) // m
def inv(a): return pow(int(a), p - 2, p)
# generator of GF(p)*
def is_gen(g):
    return all(pow(g, (p - 1) // r, p) != 1 for r in (2, 13))
g = next(x for x in range(2, p) if is_gen(x))
pts = np.array([[pow(g, j * m + i, p) for i in range(m)] for j in range(n)], dtype=np.int64)
slots = np.array([pow(g, n * m + a, p) for a in range(w)], dtype=np.int64)
def ev(coef, xs):
    xs = np.asarray(xs, dtype=np.int64); r = np.zeros_like(xs)
    for a in coef[::-1]: r = (r * xs + int(a)) % p
    return r
def polymul(a, b):
    r = np.zeros(len(a) + len(b) - 1, dtype=np.int64)
    for i, ai in enumerate(a):
        if ai: r[i:i + len(b)] = (r[i:i + len(b)] + int(ai) * b) % p
    return r
P = rng.integers(0, p, K, dtype=np.int64)
Y = ev(P, pts)
bad = rng.choice(n, f, replace=False)
honest = np.array([j for j in range(n) if j not in set(bad)])
alt = None
if pattern == "garbage":
    Y[bad] = rng.integers(0, p, (f, m))
elif pattern in ("frame", "frame_other_secret"):
    # second codeword agreeing with f+1 honest bundles and all f corrupt ones (L12 2.1 attack)
    H1 = honest[: f + 1]
    roots = list(pts[H1].ravel()) + (list(slots) if pattern == "frame" else [])
    Z = np.array([1], dtype=np.int64)
    for r in roots: Z = polymul(Z, np.array([(-int(r)) % p, 1], dtype=np.int64))
    gq = rng.integers(0, p, K - len(Z) + 1, dtype=np.int64)
    alt = (P + polymul(Z, gq)[:K]) % p
    assert len(polymul(Z, gq)) <= K
    Y[bad] = ev(alt, pts[bad])
elif pattern == "half":   # half the corrupt bundles garbage, half one common shifted codeword
    Y[bad[: f // 2]] = rng.integers(0, p, (f // 2, m))
    Y[bad[f // 2:]] = (Y[bad[f // 2:]] + 7) % p
# --- interpolation: Q = A0(X) + sum_l A_l(X) Y_l, deg A0 <= D+K-1, deg A_l <= D
t0 = time.time()
rows = []
xs = pts[:, : m - s + 1].ravel()
pw = np.ones((len(xs), D + K), dtype=np.int64)
for d in range(1, D + K): pw[:, d] = pw[:, d - 1] * xs % p
blocks = [pw]
for l in range(s):
    yl = Y[:, l: l + m - s + 1].ravel()
    blocks.append(pw[:, : D + 1] * yl[:, None] % p)
M = np.concatenate(blocks, axis=1) % p
R, C = M.shape
piv = []; r = 0
for col in range(C):
    if r == R: break
    nz = np.nonzero(M[r:, col])[0]
    if len(nz) == 0: continue
    k = r + nz[0]
    if k != r: M[[r, k]] = M[[k, r]]
    M[r] = M[r] * inv(M[r, col]) % p
    fac = M[:, col].copy(); fac[r] = 0
    idx = np.nonzero(fac)[0]
    M[idx] = (M[idx] - fac[idx, None] * M[r][None, :]) % p
    piv.append(col); r += 1
free = [cidx for cidx in range(C) if cidx not in set(piv)]
q = np.zeros(C, dtype=np.int64); q[free[0]] = 1
for i, col in enumerate(piv): q[col] = (-M[i, free[0]]) % p
A0 = q[: D + K]; A = [q[D + K + l * (D + 1): D + K + (l + 1) * (D + 1)] for l in range(s)]
t1 = time.time()
# divide out common power of X
v = 0
while A0[v] == 0 and all(a[v] == 0 if v <= D else True for a in A): v += 1
A0 = A0[v:]; A = [a[v:] for a in A]
# --- solve A0 + sum_l A_l(X) P(g^l X) = 0 coefficient by coefficient; p_d affine in free params
gl = [pow(g, l, p) for l in range(s)]
aff = np.zeros((K, s + 1), dtype=np.int64)   # column 0 constant, columns 1.. free params
nfree = 0
for d in range(K):
    Bd = sum(int(A[l][0]) * pow(gl[l], d, p) for l in range(s)) % p
    rhs = np.zeros(s + 1, dtype=np.int64)
    rhs[0] = (-int(A0[d])) % p if d < len(A0) else 0
    for l in range(s):
        jmax = min(d, len(A[l]) - 1)
        if jmax >= 1:
            js = np.arange(1, jmax + 1)
            coeff = A[l][1: jmax + 1] * np.array([pow(gl[l], d - int(j), p) for j in js], dtype=np.int64) % p
            rhs = (rhs - (coeff[:, None] * aff[d - js]).sum(axis=0)) % p
    if Bd == 0:
        nfree += 1; aff[d, nfree] = 1
    else:
        aff[d] = rhs * inv(Bd) % p
t2 = time.time()
# --- prune: anchor on each bundle, solve for the free params, count agreement
E = np.stack([ev(aff[:, k], pts) for k in range(nfree + 1)])   # (nfree+1, n, m)
cands = {}
def solve_small(Ms, bs):
    Ms = np.concatenate([Ms, bs[:, None]], axis=1) % p; r = 0; pv = []
    for col in range(Ms.shape[1] - 1):
        nz = np.nonzero(Ms[r:, col])[0]
        if len(nz) == 0: return None
        k = r + nz[0]; Ms[[r, k]] = Ms[[k, r]]
        Ms[r] = Ms[r] * inv(Ms[r, col]) % p
        fac = Ms[:, col].copy(); fac[r] = 0
        Ms = (Ms - fac[:, None] * Ms[r][None, :]) % p; r += 1
    if np.any(Ms[r:, -1]): return None
    return Ms[:r, -1]
for j in range(n):
    if nfree == 0: th = np.zeros(0, dtype=np.int64)
    else:
        th = solve_small(E[1:, j, :].T.copy(), (Y[j] - E[0, j]) % p)
        if th is None: continue
    cand = (E[0] + sum(int(th[k]) * E[k + 1] for k in range(nfree))) % p
    agree = int(np.sum(np.all(cand == Y, axis=1)))
    if agree >= t: cands[tuple(int(x) for x in th)] = agree
t3 = time.time()
out = []
for th, agree in cands.items():
    coef = (aff[:, 0] + sum(th[k] * aff[:, k + 1] for k in range(nfree))) % p
    out.append((agree, bool(np.array_equal(coef, P)), bool(alt is not None and np.array_equal(coef, alt)),
                bool(np.array_equal(ev(coef, slots), ev(P, slots)))))
print(f"pattern={pattern} n={n} f={f} t={t} m={m} s={s} K={K} privacy c={c} (unique RS {f}, GS {((t*t-1)//n)})")
print(f"system {R}x{C}, free params in solution space: {nfree} (bound s-1={s-1})")
print(f"list (agreement, is_true_P, is_adversary_alt, same_secret_slots): {sorted(out, reverse=True)}")
print(f"times: interpolate {t1-t0:.1f}s, solve {t2-t1:.1f}s, prune {t3-t2:.1f}s")
