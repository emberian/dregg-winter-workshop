# Core-SVP primal uSVP (GSA, 2016 estimate) and dual, coarse grid; classical 0.292b.
from math import log, log2, pi, e, sqrt, exp
def delta(b): return ((pi*b)**(1/b) * b/(2*pi*e))**(1/(2*(b-1)))
def primal(q, n, mmax, s):
    best = None
    for b in range(100, 2000, 5):
        lb = log(delta(b))
        for m in range(max(100, b - n), mmax+1, 32):
            d = n + m + 1
            # success: s*sqrt(b) <= delta^(2b-d-1) * q^(m/d)
            if log(s) + 0.5*log(b) <= (2*b-d-1)*lb + (m/d)*log(q):
                c = 0.292*b
                if best is None or c < best[0]: best = (round(c,1), b, m)
                break
        if best: break
    return best
def dual(q, n, mmax, s):
    best = None
    for b in range(100, 2000, 5):
        for m in range(100, mmax+1, 32):
            d = n + m
            l = delta(b)**(d-1) * q**(n/d)  # shortest dual vector: vol q^n in dim m+n
            tau = l*s/q
            log2eps = -2*pi*pi*tau*tau/log(2)
            # need ~eps^-2 samples; sieve gives 2^(0.2075 b)
            c = 0.292*b + max(0, -2*log2eps - 0.2075*b)
            if best is None or c < best[0]: best = (round(c,1), b, m)
    return best
for label, qb, n, m, s in [
    ("K10 ek sigma0=3.24", 61, 2560, 2560, 3.24),
    ("K9  ek sigma0=3.24 (exact-norm)", 56, 2304, 2304, 3.24),
    ("K9  ek sigma0=2.05 (with V3S leakage)", 56, 2304, 2304, 2.05),
    ("K8  ek sigma0=1.22 (strict)", 53, 2048, 2048, 1.22),
    ("K8  ek sigma0=1.73 (amber conv.)", 53, 2048, 2048, 1.73),
    ("K10 ct u0-only sigma_r=0.85", 61, 2560, 2560, 0.85),
    ("K8  ct u0-only sigma_r=1.5", 53, 2048, 2048, 1.5),
    ("K10N2000 ct u0-only sigma_r=1.0", 62, 2560, 2560, 1.0),
]:
    q = 2.0**qb
    print(f"{label:42s} primal(c,b,m)={primal(q,n,m,s)}  dual={dual(q,n,m,s)}")
