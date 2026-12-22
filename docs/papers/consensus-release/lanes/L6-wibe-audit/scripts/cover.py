# Random weight-32 supports in 256 columns (sec_gated_release.rs:1314-1336).
from math import comb, log2
m,w=256,32
def p_cov_given_union(U): return comb(U,w)/comb(m,w)
# expected P[fresh support fully covered] after Q random releases: average over union size ~ approx by E[U]
import random
rng=random.Random(7)
def sim(Q,trials=4000):
    tot=0.0
    for _ in range(trials):
        cov=set()
        for _ in range(Q): cov|=set(rng.sample(range(m),w))
        tot+=p_cov_given_union(len(cov))
    return tot/trials
for Q in [1,2,4,8,16,25,32,40,64]:
    worst=p_cov_given_union(min(m,w*Q))
    print(f"Q={Q:3d}: P[fresh id fully covered | random releases]={sim(Q):.3g}  (log2 {log2(max(sim(Q),1e-300)):.1f}); worst case (disjoint releases) log2={log2(worst):.1f} -> grinding work to find a covered id ~2^{-log2(worst):.1f}")
