# Compares ArkLib's [CWYZ26] Theorem 4.10 bound and hypotheses with our levelBound at every level of
# every shipped BinPcs row, in exact arithmetic. Usage: python3 compare_arklib.py dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsShipped.lean
import re, sys
from fractions import Fraction as Fr
from math import isqrt
q = 2**320
def ceildiv(a,b): return -(-a//b)
def ceilSqrt(x):
    s=isqrt(x); return s if s*s==x else s+1
def S0(k): return k
def S1(k): return k*(k-1)//2          # sum_{j<k} j
def S2(k): return (k-1)*k*(2*k-1)//6  # sum_{j<k} j^2
def ours(n,d,a,m,D):
    """levelBound and its pieces, as BinPcsAffine computes them."""
    if n < a or 2**64 < n: return None
    b = (a + ceilSqrt(d*n) + 1)//2 - 1
    if not (d+1 < b < a): return None
    if b <= d+1 or b*b <= n*(d+1): return None
    lB = n*(b-(d+1)) // (b*b - n*(d+1))
    if m*a < D+1: return None
    M = min(D, (m*a - D - 1)//d)
    if M < 1: return None
    c = m*a - D; e = D+1
    ps = lambda j: (j+1, j*(j+1)//2, j*(j+1)*(2*j+1)//6)
    s = ps(M); t = ps(min(m-1, M))
    if not ((c + d*e)*s[1] + n*(m*e*t[0] + t[2]) < c*e*s[0] + d*s[2] + n*(m+e)*t[1]): return None
    T = ceildiv(4*d*d*M*M*D**3*n*n, (a-b)*(a-b))
    return dict(b=b, lB=lB, M=M, N=lB*q + D*D + T)
def theirs_surplus(n,d,a,m,D,M):
    # n * sum_{s<m} (D+1-s)(m-s)  <  sum_{j<=M} (m a - D - d j)(D+1-j), truncated subtraction
    K = min(m, D+1)                     # terms with D+1-s > 0
    L = n*sum_terms_lin(D+1, m, K)
    R = sum_terms_lin2(m*a - D, d, D+1, M+1)
    return L < R, L, R
def sum_terms_lin(x, y, K):            # sum_{s<K} (x-s)(y-s), all factors >= 0 for s < K
    return x*y*S0(K) - (x+y)*S1(K) + S2(K)
def sum_terms_lin2(c, d, e, K):        # sum_{j<K} (c - d j)(e - j), factors >= 0 for j < K
    return c*e*S0(K) - (c + d*e)*S1(K) + d*S2(K)
rows = []
for line in open(sys.argv[1]):
    mm = re.search(r'binpcs n=(\d+) target=(\w) rate=(\d+) folds=([\d,]+) final=(\d+) pow=\d+ theta=(\d+) m=(\d+) D=(\d+)', line)
    if mm: rows.append(mm.groups())
print(len(rows), "rows")
worst = None
for (bv, tgt, r, folds, f, th, m, D) in rows:
    bv, r, f, th, m, D = map(int, (bv, r, f, th, m, D)); w = bv - 6; k = w - f
    for j in range(1, k+1):
        n = 2**(w-j+r); d = 2**(w-j); loss = 2**(k-j+1) - 2
        a = ceildiv(th*n, 2**20) - loss
        o = ours(n,d,a,m,D)
        if o is None: print("ours none", bv, tgt, j); continue
        b, M = o['b'], o['M']
        # their B at eta with (sqrt rho + eta) n = a: ceil((a + sqrt(dn))/2) - 1
        s = isqrt(d*n); Bth = ((a+s+1)//2 if s*s==d*n else (a+s)//2 + 1) - 1
        ok, L, R = theirs_surplus(n,d,a,m,D,M)
        J = Fr(n*(b-d-1), b*b - n*(d+1))
        th_total = J*max(q, n*(n-1)//2) + D*D + Fr(4*d*d*M*M*D**3*n*n, (a-b)**2)
        floor_th = th_total.numerator // th_total.denominator
        excess = floor_th - o['N']
        if (bv, tgt, j) in ((24,'c',1),(13,'c',1)) or excess > 0 and worst is None:
            print(f"bitVars={bv}{tgt} j={j} n=2^{w-j+r} d=2^{w-j} A={a} B_ours={b} B_theirs={Bth} m={m} D={D} M={M} "
                  f"surplus_theirs={ok} J={float(J):.6f} floorJ={o['lB']} fracJ={float(J-o['lB']):.6f} "
                  f"floor(theirs)-ours={excess} (= {float(Fr(excess, q)):.4f} q)")
        if excess > 0 and worst is None: worst = (bv, tgt, j)
        if Bth != b or not ok: print("MISMATCH", bv, tgt, j, Bth, b, ok)
tot = ex = mis = 0; minfrac = None; integral = 0
for (bv, tgt, r, folds, f, th, m, D) in rows:
    bv, r, f, th, m, D = map(int, (bv, r, f, th, m, D)); w = bv - 6; k = w - f
    for j in range(1, k+1):
        n = 2**(w-j+r); d = 2**(w-j); a = ceildiv(th*n, 2**20) - (2**(k-j+1) - 2)
        o = ours(n,d,a,m,D); tot += 1
        b, M = o['b'], o['M']; s = isqrt(d*n); Bth = ((a+s+1)//2 if s*s==d*n else (a+s)//2 + 1) - 1
        ok = theirs_surplus(n,d,a,m,D,M)[0]
        if Bth != b or not ok or not a < n: mis += 1
        J = Fr(n*(b-d-1), b*b - n*(d+1)); fr = J - o['lB']
        if fr == 0: integral += 1
        th_total = J*q + D*D + Fr(4*d*d*M*M*D**3*n*n, (a-b)**2)
        if th_total.numerator // th_total.denominator > o['N']: ex += 1
        minfrac = fr if minfrac is None or (fr > 0 and fr < minfrac) else minfrac
print(f"levels={tot} hypothesis_mismatches(B, surplus, A<n)={mis} J_integral={integral} levels_where_floor(theirs)>ours={ex} smallest_nonzero_fracJ={float(minfrac):.3e}")
