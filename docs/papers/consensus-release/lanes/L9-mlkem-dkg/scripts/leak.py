# Partial leakage of a packed key: a coalition of c > t_priv holders learns (c - t_priv) linear functionals
# of each packed block of ell coefficients, for s and (if it held shares during generation) e.
# Crude model: each exact functional removes one dimension (Dachman-Soled-Ducas-Gong-Rossi perfect hints),
# so the residual primal instance is LWE with secret dim 768 - k and 768 - k samples, CBD_2 (sigma = 1), q = 3329.
# Primal uSVP, GSA, 2016 estimate: same formula as L6 scripts/est.py. Not the lattice-estimator.
from math import log2, pi, e
def delta(b): return ((pi*b)**(1/b)*b/(2*pi*e))**(1/(2*(b-1)))
def primal(n, m_max, q, ss, se):
    for b in range(40, 4000):
        ld = log2(delta(b)); nu = se/ss
        for m in range(max(1, b-n), m_max+1, max(1, m_max//400)):
            d = n+m+1
            if log2(se)+0.5*log2(b) <= (2*b-d)*ld + (m*log2(q)+n*log2(nu))/d:
                return b
    return None
q = 3329
print("check: ML-KEM-768 primal beta =", primal(768, 768, q, 1.0, 1.0), "(L6 reports 623 vs published 625)")
for frac in (0.0, 1/12, 2/12, 3/12, 4/12, 6/12, 8/12, 9/12, 10/12, 11/12):
    k = round(768*frac)
    b = primal(768-k, 768-k, q, 1.0, 1.0) if k < 768 else 0
    print(f"leaked fraction {frac:5.3f} (k={k:3d}): beta={b}, classical 0.292b={0.292*b:6.1f}, quantum 0.265b={0.265*b:6.1f}")
