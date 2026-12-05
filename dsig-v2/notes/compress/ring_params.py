"""Challenge sets, norm bounds and Module-SIS ranks for the rings compared in notes/compress.md."""
from math import comb, log2, sqrt
Q = 61.0                      # log2 q (p61)
D128 = 1.0045                 # root-Hermite factor taken as 128-bit, as in notes/compress.md

def delta(beta2_log, kappa, n):
    return 2 ** (beta2_log ** 2 / (4 * kappa * n * Q))

def min_rank(beta2_log, n):
    k = 1
    while delta(beta2_log, k, n) > D128:
        k += 1
    return k

def chal(n, need_bits):
    # exactly w nonzero coefficients, each in {+-1, +-2}: |C| = C(n, w) 4^w, ||c||_1 <= 2 w
    for w in range(1, n + 1):
        bits = log2(comb(n, w)) + 2 * w
        if bits >= need_bits:
            return w, bits
    return None

print("ring        deg  w(2^128) w(2^134)  expansion")
for name, n, exp in [("X^64+1", 64, 1), ("Phi_53", 52, 2), ("Phi_71", 70, 2)]:
    print(name, n, chal(n, 128), chal(n, 134), exp)

def coverage(bits, limbs):
    """Largest |v| that `limbs` balanced base-2^bits digits represent (params.rs balanced_coverage)."""
    base = 1 << bits
    return ((base >> 1) - 1) * ((1 << (bits * limbs)) - 1) // (base - 1)


def accepted(honest, bits):
    """Nothing bounds a folded tier vector beyond its digits, so the bound Module-SIS must bind is
    the coverage of the fewest digits that hold the honest bound."""
    limbs = 1
    while coverage(bits, limbs) < honest:
        limbs += 1
    return coverage(bits, limbs), limbs


TIER_DIGIT_BITS = 12   # tier digits in [-2047, 2048], inside the LaBRADOR input bound 2^12


def plan(name, n, exp, w_t, w_l, arity, d0d1, d0, raw_leaf, raw_z1, lab_bw):
    g = 2 * (2 * w_t)                                # ||c u||_inf <= 2 ||c||_1 ||u||_inf
    leaf, kw = accepted(d0d1 * g * g, TIER_DIGIT_BITS)
    z1, k1 = accepted(d0 * g * 2 ** 10, TIER_DIGIT_BITS)
    gl = 2 * (2 * w_l)
    fin = sum(gl ** k for k in range(arity)) * 2 ** 12   # checked by the final norm test
    out = []
    for what, binf, cols in [(f"folded leaf w (A2), {kw} digits", leaf, raw_leaf * kw), (f"folded z1 (A1), {k1} digits", z1, raw_z1 * k1), ("LaBRADOR final", fin, lab_bw)]:
        b2 = log2(binf) + 0.5 * log2(cols * n)
        out.append((what, log2(binf), b2, min_rank(b2, n), delta(b2, 12, n)))
    return out

# Shapes at 2^20 bits (the 2^8-permutation table), from the current crate: bit columns,
# d0 = 32, d0 d1 = 128, raw leaf 128 rings, raw z1 288 rings; LaBRADOR stops at 309 rings.
for name, n, exp in [("X^64+1 today (Subring4 tiers, 16-weight LaBRADOR)", 64, None), ("Phi_71", 70, 2)]:
    if exp is None:
        rows = []
        leaf, z1, fin = 2 ** 33, 2 ** 28, 4369 * 4096
        for what, binf, cols in [("folded leaf w (A2)", 2 ** 43, 128 * 4), ("folded z1 (A1)", 2 ** 33, 288 * 3), ("LaBRADOR final", fin, 309)]:
            b2 = log2(binf) + 0.5 * log2(cols * 64)
            rows.append((what, log2(binf), b2, min_rank(b2, 64), delta(b2, 12, 64)))
    else:
        w_t = chal(n, 128)[0]
        w_l = chal(n, 134)[0]
        for arity in (2, 4):
            rows = plan(name, n, exp, w_t, w_l, arity, 128, 32, 128, 6 * 9 * 4, 309)
            print(f"\n{name} arity {arity} (tier weight {w_t}, LaBRADOR weight {w_l})")
            for r in rows:
                print(f"  {r[0]:32s} accepted inf 2^{r[1]:5.1f}  l2 2^{r[2]:5.1f}  min rank {r[3]:2d}  delta at rank 12 {r[4]:.4f}")
        continue
    print(f"\n{name}")
    for r in rows:
        print(f"  {r[0]:22s} accepted inf 2^{r[1]:5.1f}  l2 2^{r[2]:5.1f}  min rank {r[3]:2d}  delta at rank 12 {r[4]:.4f}")
