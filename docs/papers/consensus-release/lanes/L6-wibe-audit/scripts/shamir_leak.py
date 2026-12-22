# Integer Vandermonde sharing with short randomness (sec_gated_release.rs:964-1003, 1622-1688):
# seat j's share of each coefficient = S + sum_r x_j^r R_r over Z, x_j in {1,-1,2,-2,...},
# S = sum of honest dealers' U[-4,4], R_r = sum of honest dealers' U[-5,5].
# A coalition T of t-1 seats interpolates L (deg<=t-2) through its points; then
# S = L(0) + R_{t-1} * prod_{j in T}(-x_j), so S is known modulo prod|x_j|.
import random
from fractions import Fraction
from math import prod, log2
def pt(j): m=j//2+1; return m if j%2==0 else -m
def trial(t,N,T,h,trials=20000,rng=random.Random(1)):
    xs=[pt(j) for j in T]; M=abs(prod(xs)); exact=0; bits=0.0
    for _ in range(trials):
        S=sum(rng.randint(-4,4) for _ in range(h))
        R=[sum(rng.randint(-5,5) for _ in range(h)) for _ in range(t-1)]
        ys=[S+sum(R[r-1]*x**r for r in range(1,t)) for x in xs]
        # Lagrange at 0 through t-1 points
        L0=Fraction(0)
        for u in range(t-1):
            w=Fraction(1)
            for v in range(t-1):
                if v!=u: w*=Fraction(xs[v],xs[v]-xs[u])
            L0+=w*ys[u]
        cands=[c for c in range(-4*h,4*h+1) if (Fraction(c)-L0).denominator==1 and int(Fraction(c)-L0)%M==0]
        assert S in cands
        exact+= (len(cands)==1); bits+=log2(len(cands))
    return M, exact/trials, bits/trials
for (t,N) in [(2,3),(3,5),(5,8),(7,10)]:
    # coalition = t-1 seats with largest |x|; honest dealers h = N-(t-1)
    T=sorted(range(N),key=lambda j:-abs(pt(j)))[:t-1]; h=N-(t-1)
    M,ex,b=trial(t,N,T,h)
    print(f"(t,N)=({t},{N}) coalition seats {T} x={[pt(j) for j in T]} modulus={M} honest dealers={h} S-range={8*h+1}: P[S coefficient exactly determined]={ex:.3f}, mean residual log2(#candidates)={b:.2f} bits (prior range log2={log2(8*h+1):.2f})")
