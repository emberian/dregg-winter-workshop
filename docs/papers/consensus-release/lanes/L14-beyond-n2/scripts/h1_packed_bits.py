#!/usr/bin/env python3
"""H1 check: packed square-root bits where each party receives ONE evaluation per
packed block (the interpolant of the public inverse roots at its own point), not all
l public values. Also: the same trick over GF(q^2) so that n > 3328 parties fit.

Pure python, small parameters. Run: python3 -I h1_packed_bits.py
"""
import random

Q = 3329
INV2 = pow(2, Q - 2, Q)

# ---------- GF(q) packed Shamir ----------
def interp_eval(xs, ys, x0, q=Q):
    """Lagrange-evaluate at x0 the poly through (xs, ys)."""
    tot = 0
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num, den = 1, 1
        for j, xj in enumerate(xs):
            if j != i:
                num = num * (x0 - xj) % q
                den = den * (xi - xj) % q
        tot = (tot + yi * num * pow(den, q - 2, q)) % q
    return tot

def packed_share(secrets, D, betas, alphas, rng):
    """degree-D poly with p(beta_p)=secrets[p]; D-l+1 random extra points."""
    l = len(secrets)
    extra_x = [1000 + i for i in range(D + 1 - l)]  # points not used elsewhere
    extra_y = [rng.randrange(Q) for _ in extra_x]
    xs, ys = betas + extra_x, list(secrets) + extra_y
    return [interp_eval(xs, ys, a) for a in alphas]

def reconstruct(shares, alphas, pts):
    return [interp_eval(alphas, shares, b) for b in pts]

def canon_root(y):
    for c in range(1, Q // 2 + 1):
        if c * c % Q == y:
            return c
    return None

def run_gfq(n=16, l=3, trials=200, seed=1):
    rng = random.Random(seed)
    f = (n - 1) // 3
    D = f + l - 1
    assert 2 * D + 1 <= n, "need 2D+1 <= n for the square"
    betas = [(-p) % Q for p in range(l)]          # slots 0,-1,..
    alphas = list(range(1, n + 1))                # parties 1..n
    counts = [0, 0]
    flips_ok = 0
    for _ in range(trials):
        x = [rng.randrange(1, Q) for _ in range(l)]
        xs = packed_share(x, D, betas, alphas, rng)
        o = packed_share([0] * l, 2 * D, betas, alphas, rng)  # zero-slot mask, degree 2D
        sq = [(a * a + b) % Q for a, b in zip(xs, o)]
        # king reconstructs the l squares from the degree-2D sharing
        y = reconstruct(sq, alphas, betas)
        assert y == [v * v % Q for v in x]
        cinv = [pow(canon_root(v), Q - 2, Q) for v in y]
        # king sends party j ONE element: U(alpha_j), U = interpolant of cinv on betas
        U = [interp_eval(betas, cinv, a) for a in alphas]
        bit_sh = [((u * s) + 1) * INV2 % Q for u, s in zip(U, xs)]   # degree D+l-1
        assert D + l - 1 <= n - 1
        b = reconstruct(bit_sh, alphas, betas)
        for v in b:
            assert v in (0, 1)
            counts[v] += 1
        # malicious king flips the sign of slot 0's root: still a bit, = 1 - b
        cinv2 = [(-cinv[0]) % Q] + cinv[1:]
        U2 = [interp_eval(betas, cinv2, a) for a in alphas]
        b2 = reconstruct([((u * s) + 1) * INV2 % Q for u, s in zip(U2, xs)], alphas, betas)
        flips_ok += (b2[0] == 1 - b[0] and b2[1:] == b[1:])
    print(f"GF(q) n={n} l={l} f={f} D={D}: bits 0/1 = {counts}, sign-flip gives 1-b in {flips_ok}/{trials}")
    print(f"  per-party inbound per packed block: 1 element (U(alpha_j)) vs l={l} public values")

# ---------- GF(q^2) square-root bits ----------
def find_nonresidue():
    for a in range(2, Q):
        if pow(a, (Q - 1) // 2, Q) == Q - 1:
            return a
NR = find_nonresidue()

def m2(a, b):  # (a0 + a1 i)(b0 + b1 i), i^2 = NR
    return ((a[0] * b[0] + NR * a[1] * b[1]) % Q, (a[0] * b[1] + a[1] * b[0]) % Q)

def pw2(a, e):
    r = (1, 0)
    while e:
        if e & 1:
            r = m2(r, a)
        a = m2(a, a); e >>= 1
    return r

def inv2(a):
    return pw2(a, Q * Q - 2)

def canon2(z):
    """canonical representative of {z, -z}: smaller (a1, a0) lexicographically."""
    neg = ((-z[0]) % Q, (-z[1]) % Q)
    return min(z, neg, key=lambda t: (t[1], t[0]))

def run_gfq2(samples=20000, seed=2):
    rng = random.Random(seed)
    counts = {}
    for _ in range(samples):
        x = (rng.randrange(Q), rng.randrange(Q))
        if x == (0, 0):
            continue
        y = m2(x, x)
        # the king only learns y; it computes a square root r of y (here via x for speed,
        # canonicalised so it is a function of y alone), then c = canon(r)
        c = canon2(x)
        # check c is a function of y only: both roots of y map to the same c
        negx = ((-x[0]) % Q, (-x[1]) % Q)
        assert canon2(negx) == c and m2(c, c) == y
        q = m2(x, inv2(c))           # = +-1
        assert q in ((1, 0), (Q - 1, 0))
        b = ((q[0] + 1) * INV2) % Q  # lies in prime subfield
        counts[b] = counts.get(b, 0) + 1
    print(f"GF(q^2) (i^2={NR}): {samples} uniform nonzero x -> bits {counts}; bits lie in GF(q)")
    print(f"  GF(q^2) has {Q*Q-1} nonzero points -> up to {Q*Q-1} parties+slots (vs 3328 in GF(q))")

if __name__ == "__main__":
    run_gfq(16, 3)
    run_gfq(31, 6, trials=100)
    run_gfq2()
