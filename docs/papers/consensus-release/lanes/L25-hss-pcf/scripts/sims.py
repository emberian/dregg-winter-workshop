#!/usr/bin/env python3
"""Sanity simulations for the L25 designs (correctness only; these are not security proofs).

 S1  additive pairwise-PRF zero masks replace the degree-2f zero sharing in the square opening
 S2  the dot's indirect utility is a degree-K polynomial in unary shares; local Shamir evaluation
 S3  sign of a shared aggregate from two one-hot digit tables and one triple, linear releases only
 S4  exhaustive check in a tiny field that the S1 collector view depends only on y

Run: python3 sims.py
"""
import hashlib
import itertools
import random

random.seed(11)


def inv(a, p):
    return pow(a % p, p - 2, p)


def lagrange_at(xs, x0, p):
    out = []
    for i, xi in enumerate(xs):
        num, den = 1, 1
        for j, xj in enumerate(xs):
            if i != j:
                num = num * (x0 - xj) % p
                den = den * (xi - xj) % p
        out.append(num * inv(den, p) % p)
    return out


def share(secret, d, n, p):
    co = [secret] + [random.randrange(p) for _ in range(d)]
    return [sum(c * pow(i, e, p) for e, c in enumerate(co)) % p for i in range(1, n + 1)]


def recon(shares, pts, p, at=0):
    lam = lagrange_at(pts, at, p)
    return sum(l * s for l, s in zip(lam, shares)) % p


def prf(key, label, p):
    h = hashlib.shake_128(key + label).digest(8)
    return int.from_bytes(h, "big") % p


# ---------------------------------------------------------------- S1
def s1():
    q, n, f = 3329, 10, 3
    pts = list(range(1, n + 1))
    basis = list(range(2 * f + 1))                  # the collector's 2f+1 senders
    keys = {(i, j): bytes([i, j]) + b"pairwise-secret" for i in basis for j in basis if i < j}
    lam = lagrange_at([pts[i] for i in basis], 0, q)
    ok = 0
    rows = 200
    for m in range(rows):
        x = random.randrange(1, q)
        xs = share(x, f, n, q)
        label = b"sess0/row%d" % m
        sent = []
        for bi, i in enumerate(basis):
            z = 0
            for j in basis:
                if j == i:
                    continue
                k = keys[(min(i, j), max(i, j))]
                v = prf(k, label, q)
                z = (z + v) % q if i < j else (z - v) % q
            sent.append((lam[bi] * xs[i] * xs[i] + z) % q)
        y = sum(sent) % q
        ok += (y == x * x % q)
    print(f"S1  additive PRZS square opening: {ok}/{rows} rows give y = x^2 "
          f"(n={n}, f={f}, {len(basis)} senders, 0 dealt mask sharings)")


# ---------------------------------------------------------------- S4
def s4():
    """Tiny exact check: field F_7, n = 4, f = 1, basis of 3 senders, corrupt = sender 0 plus the
    collector.  For fixed corrupt share and fixed y, the multiset of collector views over all honest
    randomness is the same for every x consistent with them."""
    p, n, f = 7, 4, 1
    pts = [1, 2, 3, 4]
    basis = [0, 1, 2]
    lam = lagrange_at([pts[i] for i in basis], 0, p)
    views = {}
    for x in range(1, p):
        for c1 in range(p):                       # degree-1 polynomial x + c1 X
            sh = [(x + c1 * pt) % p for pt in pts]
            corrupt_share = sh[0]
            y = x * x % p
            for k01 in range(p):                  # masks: z0 = k01 + k02, z1 = -k01 + k12, z2 = -k02 - k12
                for k02 in range(p):
                    for k12 in range(p):
                        z = [(k01 + k02) % p, (-k01 + k12) % p, (-k02 - k12) % p]
                        v = tuple((lam[b] * sh[i] * sh[i] + z[b]) % p for b, i in enumerate(basis))
                        # adversary knows k01, k02 (it is party 0) and all of v
                        key = (corrupt_share, y)
                        views.setdefault(key, {}).setdefault(x, {})
                        obs = (k01, k02, v)
                        views[key][x][obs] = views[key][x].get(obs, 0) + 1
    bad = 0
    multi = 0
    for key, byx in views.items():
        dists = list(byx.values())
        if len(dists) > 1:
            multi += 1
        for d in dists[1:]:
            if d != dists[0]:
                bad += 1
    print(f"S4  exact view check in F_7: {len(views)} (corrupt share, y) classes, {multi} with two candidate x, "
          f"{bad} classes where the view distribution differs between candidates")


# ---------------------------------------------------------------- S2
def s2():
    p = 2**32 - 5
    T = 12
    n, d = 13, 2                                   # privacy d; degree-K output needs K*d+1 shares
    pts = list(range(1, n + 1))
    for K in (1, 2, 3):
        fails = 0
        for trial in range(40):
            b = [random.randrange(0, T + 1) for _ in range(K)]
            price = [random.randrange(0, T + 1) for _ in range(K)]
            truth = max(0, max(bi - pi for bi, pi in zip(b, price)))
            # unary vectors G_i[x] = 1[b_i < x], x in 0..2T+1, Shamir-shared by the owner
            G = [[1 if b[i] < x else 0 for x in range(2 * T + 2)] for i in range(K)]
            Gs = [[share(G[i][x], d, n, p) for x in range(2 * T + 2)] for i in range(K)]
            # every validator: sum_{s=1..T} (1 - prod_i G_i[p_i + s]) on its own shares
            outs = []
            for v in range(n):
                acc = 0
                for s in range(1, T + 1):
                    prod = 1
                    for i in range(K):
                        prod = prod * Gs[i][price[i] + s][v] % p
                    acc = (acc + 1 - prod) % p
                outs.append(acc)
            need = K * d + 1
            got = recon(outs[:need], pts[:need], p)
            fails += (got != truth)
        print(f"S2  dot utility as degree-{K} local evaluation: {40-fails}/40 correct "
              f"(order = {K} unary vectors of length {2*T+2}; {K}*d+1 = {K*d+1} shares reconstruct)")


# ---------------------------------------------------------------- S3
def s3():
    """Sign of a shared aggregate E in [-B, B], over the Mersenne field F_P, P = 2^13 - 1 = 2B + 1.
    Preprocessing (input independent): uniform r in F_P, one-hot vectors of its two digits
    (r = rh*Ll + rl), two Beaver triples.  Three releases, each a degree-f share that is
    Reed-Solomon correctable:
       1. c = E + r                       (uniform, reveals nothing)
       2. four Beaver differences
       3. the bit [E >= 0]
    E >= 0  <=>  r lies in the cyclic interval [c - B, c]  <=>  a difference of two thresholds [r < a]."""
    P = 2**13 - 1
    B = (P - 1) // 2
    Ll = 128
    Lh = (P + Ll - 1) // Ll                         # 64
    n, f = 7, 2
    pts = list(range(1, n + 1))
    sub = pts[:f + 1]

    def opn(sh):
        return recon(sh[:f + 1], sub, P)

    def less_than_shares(a, oh, ol, tri):
        """shares of [r < a] for public a in [0, P]; one triple."""
        if a <= 0:
            return [0] * n, None
        if a >= P:
            return [1] * n, None                    # the constant 1 (a degree-0 sharing)
        ah, al = a // Ll, a % Ll
        LTh = [sum(oh[j][v] for j in range(0, ah)) % P for v in range(n)]      # [rh < ah]
        EQh = [oh[ah][v] for v in range(n)]                                    # [rh = ah]
        LTl = [sum(ol[j][v] for j in range(0, al)) % P for v in range(n)]      # [rl < al]
        As, Bs, Cs = tri
        d1 = opn([(EQh[v] - As[v]) % P for v in range(n)])                     # release 2
        e1 = opn([(LTl[v] - Bs[v]) % P for v in range(n)])
        return [(LTh[v] + Cs[v] + d1 * Bs[v] + e1 * As[v] + d1 * e1) % P for v in range(n)], (d1, e1)

    good, trials = 0, 400
    for _ in range(trials):
        E = random.randrange(-B, B + 1)
        Es = share(E % P, f, n, P)
        r = random.randrange(P)
        rh, rl = r // Ll, r % Ll
        oh = [share(1 if j == rh else 0, f, n, P) for j in range(Lh)]
        ol = [share(1 if j == rl else 0, f, n, P) for j in range(Ll)]
        tris = []
        for _t in range(2):
            a, b = random.randrange(P), random.randrange(P)
            tris.append((share(a, f, n, P), share(b, f, n, P), share(a * b % P, f, n, P)))
        rs = [sum(j * Ll * oh[j][v] for j in range(Lh)) % P for v in range(n)]
        rs = [(rs[v] + sum(j * ol[j][v] for j in range(Ll))) % P for v in range(n)]
        c = opn([(Es[v] + rs[v]) % P for v in range(n)])                        # release 1
        hi = c + 1                                                               # r < c+1
        lo = c - B                                                               # r < c-B (may be negative)
        if lo >= 0:
            s_hi, _ = less_than_shares(hi, oh, ol, tris[0])
            s_lo, _ = less_than_shares(lo, oh, ol, tris[1])
            nonneg = [(s_hi[v] - s_lo[v]) % P for v in range(n)]
        else:                                                                    # interval wraps
            s_hi, _ = less_than_shares(hi, oh, ol, tris[0])
            s_lo, _ = less_than_shares(lo + P, oh, ol, tris[1])
            nonneg = [(s_hi[v] + 1 - s_lo[v]) % P for v in range(n)]
        bit = opn(nonneg)                                                        # release 3
        good += (bit == (1 if E >= 0 else 0))
    print(f"S3  sign from two one-hot digit tables ({Lh}+{Ll} entries), two triples, degree-f releases only, "
          f"field 2^13-1, |E| <= {B}: {good}/{trials} correct")


s1()
s4()
s2()
s3()
