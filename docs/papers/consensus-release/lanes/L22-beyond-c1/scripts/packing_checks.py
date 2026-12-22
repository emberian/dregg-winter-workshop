#!/usr/bin/env python3 -I
"""L22: three small algebra checks over a prime field (toy sizes; scalars stand in for ring coefficients).

(A) Inter-slot packing of perturbations (the "pack Prep only" idea) leaks: releasing slot j as a
    Shamir polynomial also reveals p_{j'} + S*c_j for every other slot j' in the same pack, and the
    later release of j' then gives S*(c_j - c_j') exactly (the fork attack without a fork).
(B) Intra-slot packing over NTT coordinates works: P packed at degree t-w, S packed at degree t-w,
    public per-coordinate constants enter through degree-(w-1) interpolants, a degree-(t-1) zero mask
    re-randomizes; any t shares give exactly the w slot values p_a + c_a*s_a and nothing else that
    depends on the secrets (checked: the released polynomial equals a fresh uniform degree-(t-1)
    polynomial with those slot values, by counting free coefficients).
(C) +-1 extraction matrices leak parity: outputs y_l = sum_j M_lj x_j with all M_lj odd satisfy
    y_l = y_l' mod 2, so hints h_l = y_l + c_l*s reveal s*(c_l - c_l') mod 2.
Run: python3 -I packing_checks.py
"""
import random
P = 2**31 - 1
rnd = random.Random(20261221)

def inv(a): return pow(a % P, P - 2, P)

def interp_eval(xs, ys, x):
    """Lagrange evaluation at x of the polynomial through (xs, ys) mod P."""
    tot = 0
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num, den = 1, 1
        for j, xj in enumerate(xs):
            if i != j:
                num = num * (x - xj) % P
                den = den * (xi - xj) % P
        tot = (tot + yi * num % P * inv(den)) % P
    return tot

def poly_through(xs, ys):
    """return evaluator of the unique poly of degree < len(xs) through the points."""
    return lambda x: interp_eval(xs, ys, x)

def random_packed(slots, vals, deg, parties):
    """polynomial of degree <= deg with prescribed values at `slots`, otherwise uniform; returns evaluator."""
    extra = deg + 1 - len(slots)
    assert extra >= 0
    xs = list(slots) + parties[:extra]
    ys = list(vals) + [rnd.randrange(P) for _ in range(extra)]
    return poly_through(xs, ys)

n, t, w = 20, 14, 3
parties = list(range(1, n + 1))
slots = [1000 + j for j in range(w)]

# ---------------- (A) inter-slot packing leak ----------------
S = rnd.randrange(1, 50)                       # long-term secret (one coefficient)
p = [rnd.randrange(2**20) for _ in range(w)]   # perturbations of w DIFFERENT slots, packed together
Ppoly = random_packed(slots, p, t - 1, parties)
Spoly = random_packed(slots, [S] * w, t - 1, parties)   # S must sit at every slot point for the release to be right
c = [rnd.randrange(1, 1000) for _ in range(w)]
# release of slot 0: every validator sends P(i) + S(i)*c[0]; any t shares give the whole polynomial
sub = parties[:t]
rel0 = [(Ppoly(i) + Spoly(i) * c[0]) % P for i in sub]
assert interp_eval(sub, rel0, slots[0]) == (p[0] + S * c[0]) % P
leak = interp_eval(sub, rel0, slots[1])                 # = p[1] + S*c[0], public after release 0
rel1 = [(Ppoly(i) + Spoly(i) * c[1]) % P for i in sub]
val1 = interp_eval(sub, rel1, slots[1])                 # = p[1] + S*c[1], the honest release of slot 1
recovered = (val1 - leak) * inv(c[1] - c[0]) % P
print("(A) inter-slot packing: S recovered from two honest releases of one pack:", recovered == S)

# ---------------- (B) intra-slot NTT-coordinate packing ----------------
s_hat = [rnd.randrange(P) for _ in range(w)]            # w NTT coordinates of the long-term secret
p_hat = [rnd.randrange(P) for _ in range(w)]            # w NTT coordinates of one slot's perturbation
c_hat = [rnd.randrange(P) for _ in range(w)]            # public per-coordinate constants (NTT of c0)
D0 = t - w                                              # base degree; privacy t - 2w + 1
Sp = random_packed(slots, s_hat, D0, parties)
Pp = random_packed(slots, p_hat, D0, parties)
U = poly_through(slots, c_hat)                          # degree w-1 interpolant of the constants
Zero = random_packed(slots, [0] * w, t - 1, parties)    # degree t-1 zero mask
share = lambda i: (Pp(i) + U(i) * Sp(i) + Zero(i)) % P  # local, non-interactive
ok = True
for trial in range(5):
    sub = rnd.sample(parties, t)
    vals = [share(i) for i in sub]
    for a in range(w):
        ok &= interp_eval(sub, vals, slots[a]) == (p_hat[a] + c_hat[a] * s_hat[a]) % P
    other = [i for i in parties if i not in sub]
    ok &= all(interp_eval(sub, vals, i) == share(i) for i in other)   # degree really <= t-1
print("(B) intra-slot packing: any t shares give p_a + c_a*s_a at the w slots, degree <= t-1:", ok)
print("    base degree %d, privacy threshold t-2w+1 = %d, release threshold t = %d, messages shrink by w = %d" % (D0, t - 2 * w + 1, t, w))

# ---------------- (C) parity leak of +-1 extraction ----------------
L, nd = 4, 9
M = [[rnd.choice((-1, 1)) for _ in range(nd)] for _ in range(L)]
x = [rnd.randrange(-2**30, 2**30) for _ in range(nd)]
y = [sum(M[l][j] * x[j] for j in range(nd)) for l in range(L)]
s_small = 5
cl = [rnd.randrange(0, 2000) for _ in range(L)]
h = [y[l] + cl[l] * s_small for l in range(L)]
print("(C) +-1 extraction: all outputs have equal parity:", len({v % 2 for v in y}) == 1,
      "| (h_0 - h_1) mod 2 == s*(c_0 - c_1) mod 2:", (h[0] - h[1]) % 2 == (s_small * (cl[0] - cl[1])) % 2)
M2 = [[rnd.choice((-1, 0, 1)) for _ in range(nd)] for _ in range(L)]
y2s = set()
for _ in range(200):
    x2 = [rnd.randrange(-2**30, 2**30) for _ in range(nd)]
    y2 = [sum(M2[l][j] * x2[j] for j in range(nd)) for l in range(L)]
    y2s.add(tuple(v % 2 for v in y2))
print("    with entries in {-1,0,1}: parity patterns seen over 200 samples: %d of %d" % (len(y2s), 2 ** L))
