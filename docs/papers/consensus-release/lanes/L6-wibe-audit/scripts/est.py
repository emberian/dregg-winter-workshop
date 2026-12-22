# Core-SVP estimates by hand (ADPS16 / Kyber-spec methodology): primal uSVP ("2016 estimate", GSA)
# and a plain dual distinguishing attack. Not the lattice-estimator tool (needs Sage); same formulas
# as its primal_usvp(red_shape_model="gsa") and a simplified dual without hybrid.
from math import log, log2, pi, e, sqrt, exp
def delta(b): return ((pi*b)**(1/b)*b/(2*pi*e))**(1/(2*(b-1)))
def primal(n,m_max,q,ss,se):
    best=None
    for b in range(50,4000):
        ld=log2(delta(b)); nu=se/ss
        for m in range(max(1,b-n),m_max+1,max(1,m_max//400)):
            d=n+m+1
            lhs=log2(se)+0.5*log2(b)
            rhs=(2*b-d)*ld + (m*log2(q)+n*log2(nu))/d
            if lhs<=rhs: return b
    return None
def dual(n,m_max,q,se,ss):
    # find short dual vector of length l=delta^d q^(n/d)*... ; eps=exp(-2pi^2 (l*se/q)^2); cost 2^(0.292b)/eps^2 (classical) 
    best=(1e9,None)
    for b in range(50,3000,5):
        ld=log2(delta(b))
        for m in range(50,m_max+1,max(1,m_max//200)):
            d=m+n
            # scale secret part by se/ss (Bai-Galbraith); vol=q^m (se/ss)^n ... vector in lattice of dim d with det q^n
            ll=d*ld + n*log2(q)/d  # log2 length
            l=2**ll
            x=(l*se/q)
            lg_eps=-2*pi*pi*x*x/log(2)
            cost=0.292*b - 2*lg_eps
            if cost<best[0]: best=(cost,b,m)
    return best
cases=[
 ("Kyber-768 check (CBD2)",768,768,3329,1.0,1.0),
 ("workshop Standard128: n=3010,q=p61,U[-4,4] (code claims beta=500)",3010,3080,(1<<61)-(1<<54)+1,2.582,2.582),
 ("workshop CompactEveryday: n=2170",2170,2240,(1<<61)-(1<<54)+1,2.582,2.582),
 ("workshop Std128, single-honest-dealer secret only",3010,3080,(1<<61)-(1<<54)+1,2.582,2.582),
]
for name,n,m,q,ss,se in cases:
    b=primal(n,m,q,ss,se); dl=dual(n,m,q,se,ss)
    print(f"{name}: primal uSVP beta={b} -> classical 0.292b={0.292*b:.1f}, quantum 0.265b={0.265*b:.1f}; plain dual ~2^{dl[0]:.1f} (beta={dl[1]})")
