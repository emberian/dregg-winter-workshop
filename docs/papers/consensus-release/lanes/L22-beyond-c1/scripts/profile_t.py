#!/usr/bin/env python3 -I
"""L22: candidate parameter rows for a rank-1 'Profile T' (predictable identities, batched extraction,
3-smooth ring degree), using the same coarse model as params_model.py (calibrated to the four v1 presets
to within ~1 bit of noise; core-SVP = 0.292*b, primal uSVP, GSA). NOT a lattice-estimator run.
Conventions: strict (factor 2, sigma0 >= sqrt2*eta, kappa = 128), V3S leak sqrt(2.5), nu_b = 0 (v2 rule),
only 256 coefficients of v sent, hint degree = ring degree d (rank 1).
Run: python3 -I profile_t.py
"""
from math import sqrt, log2, ceil
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script dir
import params_model as pm

V = sqrt(2.5)

def row(label, d, Q, ratio, sigma_r=1.0, n=100, t=34, w=1, dealings_per_slot=None, K=1):
    r = pm.design(label, d, 1, d, Q, 128, sigma_r, ratio, verbose=False)
    if r is None:
        print("%-46s no solution" % label); return None
    qb = r["q_bits"]; nu = r["nu"]
    blk = d * qb / 8.0
    mpk = 64 + blk                                        # nu_b = 0
    ct = (d * qb + d * (qb - nu[1]) + d * (qb - nu[2]) + 256 * (qb - nu[3])) / 8.0
    pre = blk / w; rel = 2 * blk / w
    key = d * (qb - 4 + qb - 22 + 12) / 8.0               # (z1, z3, c0) entropy-ish estimate, see report
    print("%-46s d=%4d q=%2db | core-SVP ek %3.0f ct %3.0f | mpk %5.1f ct %5.1f | omega %6.2f rel %6.2f KiB (w=%d)"
          % (label, d, qb, r["ek_core"], r["ct_core"], mpk / 1024, ct / 1024, pre / 1024, rel / 1024, w))
    return r

print("== reference rows (same model) ==")
row("v2 P-R4096 (f+1 dealers, collinear g=8, Q=2^40)", 4096, 40, (1 + 33 * 8) * V)
row("v2-like at d=2048 (their P-R2048)", 2048, 40, (1 + 33 * 8) * V)
print("== n=100: ring degree x dealing model x Q ==")
for d in (2304, 2592, 3072):
    for Q in (40, 30):
        row("d=%d Q=2^%d as v2 dealing (1+f*8)" % (d, Q), d, Q, (1 + 33 * 8) * V)
        row("d=%d Q=2^%d extraction L=16 (s_min 4)" % (d, Q), d, Q, (sqrt(67) + 33 * 8) / 4.0 * V)
        row("d=%d Q=2^%d extraction, gamma=2 slack" % (d, Q), d, Q, (sqrt(67) + 33 * 2) / 4.0 * V)
print("== n=2000 ==")
for d in (2304, 2592, 3072):
    for Q in (40, 30):
        row("d=%d Q=2^%d f+1=667 dealers collinear" % (d, Q), d, Q, (1 + 666 * 8) * V, n=2000)
        row("d=%d Q=2^%d extraction L=333 worst-case" % (d, Q), d, Q, (sqrt(1334) + 666 * 8) / 17.0 * V, n=2000)
        row("d=%d Q=2^%d extraction L=333 tail 2^-40" % (d, Q), d, Q, (sqrt(1334) + 7.5 * sqrt(666) * 8) / 17.0 * V, n=2000)
print("== packing: message sizes for chosen widths (privacy p, robust e, width w): p + 2e + 2(w-1) <= n-1 ==")
for (n, p, e) in ((100, 33, 33), (100, 33, 22), (100, 33, 16), (100, 44, 16), (100, 66, 16),
                  (2000, 666, 666), (2000, 666, 500), (2000, 666, 333), (2000, 1000, 333), (2000, 1135, 333), (2000, 1333, 333)):
    w = (n - 1 - p - 2 * e) // 2 + 1
    print("  n=%4d privacy %4d robust %4d -> max width w = %3d ; reconstruction needs %4d shares" % (n, p, e, max(w, 0), p + 2 * (max(w,1) - 1) + 1))
