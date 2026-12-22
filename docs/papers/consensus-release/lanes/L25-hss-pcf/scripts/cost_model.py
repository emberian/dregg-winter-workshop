#!/usr/bin/env python3
"""Byte model for L25. Honest runs, payload only, n = 3f+1. Not measured: arithmetic from the
pqtr-mpc-fix.md reading (x deal, o deal, squares, t-hat) and from the designs in the report.
Run: python3 cost_model.py
"""
from math import comb, ceil

EL = 1.5            # bytes per GF(3329) element
BITS = 6144         # sign bits per ML-KEM-768 key
COEF = 768          # t-hat coefficients posted


def keygen(n, przs=False, basis=False, k_seed=None, opt_that=False, pack=1):
    f = (n - 1) // 3
    him = n / (n - f)                          # dealt sharings per extracted sharing
    x_rows = (k_seed if k_seed else BITS) / pack
    x = x_rows * him * EL
    o = 0 if przs else (BITS / pack) * him * EL
    senders = (2 * f + 1) / n if basis else 1.0
    sq = (BITS / pack) * senders * EL
    that = COEF * EL * ((f + 1) / n if opt_that else 1.0)
    return x, o, sq, that, x + o + sq + that


print("A. exact ML-KEM-768 key generation, bytes per validator per key (average over validators)")
print(f"{'variant':<58}{'n':>5} {'x deal':>7} {'o deal':>7} {'squares':>8} {'t-hat':>6} {'total':>7}")
rows = [
    ("V0 pqtr-mpc as built (model; measured 38.1-38.6 kB)", dict()),
    ("V1 + pairwise-PRF zero masks (no o)", dict(przs=True)),
    ("V2 + only the 2f+1 basis sends squares", dict(przs=True, basis=True)),
    ("V3 + linear stretch, k=1536 seeds (new assumption)", dict(przs=True, basis=True, k_seed=1536)),
    ("V3' + t-hat posted by f+1 only (optimistic)", dict(przs=True, basis=True, k_seed=1536, opt_that=True)),
    ("V3'' same with k=1792 seeds", dict(przs=True, basis=True, k_seed=1792, opt_that=True)),
]
for n in (100, 2000):
    for name, kw in rows:
        x, o, sq, th, tot = keygen(n, **kw)
        print(f"{name:<58}{n:>5} {x:>7.0f} {o:>7.0f} {sq:>8.0f} {th:>6.0f} {tot:>7.0f}")

print()
print("B. committee of f+1 with additive sharing and silent square pairs (D3), per key")
for n in (100, 2000):
    f = (n - 1) // 3
    c = f + 1
    member = BITS * 2 * EL                      # open x-a and the masked product share
    avg = member * c / n
    conv = COEF * (n / (n - f) + c / n) * EL    # deal [R] among all n, committee opens s-R
    that = COEF * EL * c / n
    print(f"n={n}: committee member {member:.0f} B, average over all validators {avg:.0f} B, "
          f"additive->Shamir conversion {conv:.0f} B, t-hat {that:.0f} B, total avg {avg+conv+that:.0f} B; "
          f"pairwise PCG seeds per member: {2*(c-1)}")

print()
print("C. keys a party must hold for pseudorandom sharings (count of minimal-support codewords it is in)")
for n in (100, 2000):
    f = (n - 1) // 3
    print(f"n={n}, f={f}: degree-f Shamir PRSS: C(n-1,f) = 2^{comb(n-1,f).bit_length()-1}; "
          f"additive zero sharing over the 2f+1 basis: {2*f} pairwise keys; "
          f"zero sharing for 2 packed slots: C(2f,2) = {comb(2*f,2)}; 3 slots: C(2f,3) = {comb(2*f,3)}")

print()
print("D. preprocessing for one sign test [E >= 0] (design C3), field 2^b - 1")
print("   mult cost per validator: 2.2 elements (PRZS masks, basis sends) to 4 elements (as built)")
for b, lh, ll in ((13, 64, 128), (17, 512, 256), (19, 1024, 512), (31, 65536, 32768)):
    el = b / 8
    mults = lh + ll + 2
    lo, hi = mults * 2.2 * el, mults * 4 * el
    rel = 6 * el
    print(f"   2^{b}-1: tables {lh}+{ll}, ~{mults} mults: {lo/1e3:.1f}-{hi/1e3:.1f} kB per comparison; "
          f"256 ticks: {256*lo/1e6:.2f}-{256*hi/1e6:.2f} MB; 8-step bisection: {8*lo/1e3:.0f}-{8*hi/1e3:.0f} kB; "
          f"release {rel:.1f} B per validator per comparison")
print("   bitwise variant (b bits, ~2b triples, ~log2(b)+2 linear rounds): "
      + ", ".join(f"2^{b}-1: {(3*b)*2.2*b/8/1e3:.2f}-{(3*b)*4*b/8/1e3:.2f} kB" for b in (13, 17, 19, 31)))
