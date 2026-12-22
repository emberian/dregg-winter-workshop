# Recompute the workshop code's parameter formulas (sec_gated_release.rs:1167-1271, 3150-3313)
from fractions import Fraction
from itertools import combinations
from math import gcd, log2, comb
P = (1<<61) - (1<<54) + 1
DEG = 70; EXP = 2*DEG
QUART = P//4; R4 = P//32 - 1
def pt(j): m = j//2+1; return m if j%2==0 else -m
def lcm(a,b): return a*b//gcd(a,b)
def vander(t,N):
    tail = max(sum(abs(pt(j))**r for r in range(1,t)) for j in range(N))
    delta = 1
    for S in combinations(range(N),t):
        xs=[pt(j) for j in S]
        for u in range(t):
            num=1;den=1
            for v in range(t):
                if v!=u: num*=xs[v]; den*=xs[v]-xs[u]
            g=gcd(abs(num),abs(den)); delta=lcm(delta,abs(den)//g)
    li=0;l1=0
    for S in combinations(range(N),t):
        xs=[pt(j) for j in S]; s1=0
        for u in range(t):
            w=Fraction(delta)
            for v in range(t):
                if v!=u: w*=Fraction(xs[v],xs[v]-xs[u])
            assert w.denominator==1
            li=max(li,abs(int(w))); s1+=abs(int(w))
        l1=max(l1,s1)
    return tail,delta,li,l1
for prof,k in (("Standard128",43),("CompactEveryday",31)):
  for (t,N) in [(2,2),(2,3),(3,5),(5,8),(7,10)]:
    tail,delta,li,l1=vander(t,N)
    eta=4;br=5;w=32
    deal=eta+tail*br; agg=N*deal
    zs=w*agg; bp=max(zs,256)*16; ze=zs+bp
    wc=k*EXP*eta*(l1*(bp+ze)+l1*zs)+eta
    # WIBE
    erru=-(-P//(1<<49)); errv=-(-P//(1<<11))
    lwe=delta*k*EXP*(N*eta)*(2*eta+erru)+eta+errv
    snb=k*EXP*agg*(2*eta+erru)
    head=R4-lwe; mx=head//(2*max(l1,1)); des=max(snb,1<<24)*64
    ok = lwe<R4 and mx>=snb
    bpd=min(des,mx) if ok else None
    print(f"{prof:15s} (t,N)=({t},{N}) tail={tail} Delta={delta} lam_inf={li} lam_l1={l1} | bounded: beta_pert=2^{log2(bp):.1f} worst_noise/(p/4)=2^{log2(wc/QUART):.1f} | WIBE: share_noise=2^{log2(snb):.1f} lwe_err/R4=2^{log2(lwe/R4):.1f} beta_pdec={'2^%.1f'%log2(bpd) if bpd else 'SETUP FAILS'} ratio={bpd//snb if bpd else '-'}")
