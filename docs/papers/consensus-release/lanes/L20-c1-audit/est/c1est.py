import sys
sys.path.insert(0, "~/tools/security-estimates")
from math import *
from MLWE_security import MLWE_optimize_attack, LWE_primal_cost, LWE_dual_cost
from model_BKZ import svp_classical
def est(label, q, n, m, s):
    r = []
    for name, atk in (("primal", LWE_primal_cost), ("dual", LWE_dual_cost)):
        mm, b, c = MLWE_optimize_attack(q, n, m, s, cost_attack=atk, cost_svp=svp_classical, verbose=False)
        r.append((name, b, round(c, 1)))
    print(label, "q=2^%.1f n=%d m=%d s=%.3f" % (log2(q), n, m, s), r)
# Theorem-1 sigma0 from the doc's formula, recomputed
def sigma0(q_bits, beta_bits, k, s_deal, p_deal, pp_deal, Q_log2, hdkg, d=256, v3s=sqrt(2.5)):
    q = 2.0**q_bits; beta = 2.0**beta_bits
    M = ceil((q-1)/(2*beta))
    ss = s_deal/v3s*sqrt(hdkg)
    sp = p_deal/v3s; spp = pp_deal/v3s
    st = sqrt(sp**2 - spp**2)
    smin = min(st, sp)
    B = 2**Q_log2 * d * (2*M+1)**2/12
    inv = 2*(1/ss**2 + B/smin**2)
    return 1/sqrt(inv), M, ss, smin, B
for name, qb, bb, k, sd, pd, ppd, Ql in [
    ("K8", 53, 42, 8, 8.0, 2**37, 2**29, 46),
    ("K9", 56, 44, 9, 4.0, 1.35*2**39, 2**31, 46),
    ("K10", 61, 49, 10, 4.0, 1.1*2**40, 2**34, 46),
]:
    for v3s in (1.0, sqrt(2.5)):
        s0, M, ss, smin, B = sigma0(qb, bb, k, sd, pd, ppd, Ql, 34, v3s=v3s)
        print(name, "v3s_factor=%.3f" % v3s, "M=%d sigma_s_hon=%.2f sigma_min=2^%.2f B=2^%.2f sigma0=%.3f" % (M, ss, log2(smin), log2(B), s0))
# smoothing eta_eps(Z^n) in sigma units
def eta(n, eps=2.0**-128):
    return sqrt(log(2*n*(1+1/eps))/pi)/sqrt(2*pi)
print("sqrt2*eta(Z^256) =", sqrt(2)*eta(256), " 1.17*sqrt(q)*eta(Z^{2kd}) K10 log2 =", log2(1.17*sqrt(2.0**61)*eta(2*2560)), " sigma'_p' K10 log2 =", log2(2**34/sqrt(2.5)))
print("K8 needs log2", log2(1.17*sqrt(2.0**53)*eta(2*2048)), "have", log2(2**29/sqrt(2.5)), "(exact-norm: ", 29, ")")
# ek: MLWE on hat_A column, n=kd secret dim, m=kd samples, width sigma0
for name, qb, k, s0 in [("K8", 53, 8, None), ("K9", 56, 9, None), ("K10", 61, 10, None)]:
    pass
print("---- core-SVP (0.292b classical) estimates ----")
est("K10 ek  (sigma0 3.24)", 2.0**61, 2560, 2560, 3.24)
est("K9  ek  (sigma0 3.24 exact)", 2.0**56, 2304, 2304, 3.24)
est("K9  ek  (sigma0 2.05 w/ V3S)", 2.0**56, 2304, 2304, 2.05)
est("K8  ek  (sigma0 1.22 strict)", 2.0**53, 2048, 2048, 1.22)
est("K8  ek  (sigma0 1.73 amber)", 2.0**53, 2048, 2048, 1.73)
est("K10 ct  u0 only (sigma_r .85)", 2.0**61, 2560, 2560, 0.85)
est("K8  ct  u0 only (sigma_r 1.5)", 2.0**53, 2048, 2048, 1.5)
est("K10 N2000 ct u0 (sigma_r 1.0)", 2.0**62, 2560, 2560, 1.0)
