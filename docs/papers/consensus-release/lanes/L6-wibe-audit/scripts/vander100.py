from fractions import Fraction
from math import log2
def pt(j): m=j//2+1; return m if j%2==0 else -m
t,N=67,100
xs=[pt(j) for j in range(t)]  # one t-subset (seats 0..66)
tail=max(sum(abs(pt(j))**r for r in range(1,t)) for j in range(N))
print("max row tail l1 at (67,100): 2^%.0f"%log2(tail))
ws=[]
for u in range(t):
    w=Fraction(1)
    for v in range(t):
        if v!=u: w*=Fraction(xs[v],xs[v]-xs[u])
    ws.append(w)
from math import lcm
D=1
for w in ws: D=lcm(D,w.denominator)
print("clearing scalar for this one subset: 2^%.0f; ||lambda||_1 = 2^%.0f; p61 = 2^61"%(log2(D),log2(sum(abs(w*D) for w in ws))))
