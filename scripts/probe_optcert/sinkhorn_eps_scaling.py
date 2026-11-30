"""Strongest variant for idea (a): log-domain Sinkhorn with epsilon-scaling (beta annealed
geometrically from 1/C to betaC_final/C over the iteration budget, potentials carried across
stages). Float64 log-domain is an upper bound on what any fixed-point version achieves.
Instances: n x n assignment, integer costs uniform in [0, C], C >= n so OPT > 0 is non-degenerate
in the common case. Hit = rounded Sinkhorn potential u plus v_j = min_i(c_ij - u_i) is an exact
optimal dual (an integer certificate the Farkas lock could check)."""
import sys, json
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.special import logsumexp

def eps_sinkhorn(c, C, bc_final, iters):
    n = c.shape[0]
    f = np.zeros(n); g = np.zeros(n)  # potentials in cost units
    betas = np.geomspace(1.0 / C, bc_final / C, iters)
    for beta in betas:
        f = -logsumexp(-beta * (c - g[None, :]), axis=1) / beta
        g = -logsumexp(-beta * (c - f[:, None]), axis=0) / beta
    return f

def hit(c, opt, f):
    u = np.round(f - f.min())
    v = (c - u[:, None]).min(axis=0)
    return u.sum() + v.sum() == opt

def main():
    rng = np.random.default_rng(7)
    for n in (64, 256):
        for C in (100, 1000, 10000):
            insts = []
            for _ in range(20):
                c = rng.integers(0, C + 1, size=(n, n)).astype(np.float64)
                r, s = linear_sum_assignment(c)
                insts.append((c, c[r, s].sum()))
            for bcf in (160, 640, 2560, 10240, 40960):
                for iters in (8, 32, 128, 512):
                    h = sum(hit(c, o, eps_sinkhorn(c, C, bcf, iters)) for c, o in insts)
                    print(json.dumps(dict(n=n, C=C, betaC_final=bcf, iters=iters, dual=h / 20)), flush=True)

if __name__ == '__main__':
    main()
