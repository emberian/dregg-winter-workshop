from math import comb, log2, erf, sqrt, exp, log
def hyp_all(n, c, D):
    p = 1.0
    for i in range(D):
        p *= max(c - i, 0) / (n - i)
    return p
for n, D in [(106, 50), (200, 36), (500, 36), (1000, 36), (2000, 34), (2000, 36)]:
    f = (n - 1) // 3
    a = hyp_all(n, 2 * f, D); b = hyp_all(n, f, D)
    print("n=%d D=%d: Pr[committee within a fixed 2f coalition] = 2^%.1f ; within fixed f = 2^%s ; pools for 50%% (2f) = %.0f" % (
        n, D, log2(a) if a else float('-inf'), ("%.1f" % log2(b)) if b else "-inf", (log(2) / a) if a else float('inf')))
# per-row probability of |N(0, L^2/2)| >= L/2
p = 1 - erf(0.7071 / sqrt(2))
print("Gaussian row: Pr[|row| >= ||x||/2] = %.4f" % p)
def bin_lt(n, k, p):
    return sum(comb(n, i) * p**i * (1-p)**(n-i) for i in range(k))
print("log2 Pr[Bin(256,%.4f) < 26] = %.1f ; at p=1/2: %.1f" % (p, log2(bin_lt(256, 26, p)), log2(bin_lt(256, 26, 0.5))))
# chi-square lower tail for grinding: x spread, ||Rx||^2 ~ (L^2/2) chi2_256 ; accept needs <= BV2 (y = 0 best)
BV2 = 806092
for L in [60, 80, 100, 110, 120, 150, 200, 352.2]:
    k = BV2 / (L * L / 2); r = k / 256
    if r >= 1: print("L=%.0f: passes typically" % L); continue
    lp = -(256 / 2) * (r - 1 - log(r)) / log(2)
    print("L=%.1f: log2 Pr[pass per projection] ~ %.0f (chi2 Chernoff)" % (L, lp))
# wrap: after ||x||_inf <= 2T, Hoeffding for |row| >= q - T
q, T = 737281, 897
x2 = 2048 * (2 * T) ** 2
print("max ||x||^2 = %.3g; log2 Pr[row wraps] <= %.1f" % (x2, log2(2) + (-(q - T) ** 2 / (2 * x2)) / log(2)))
