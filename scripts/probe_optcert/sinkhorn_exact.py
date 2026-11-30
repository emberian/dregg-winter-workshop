"""Falsifier for idea (a): entropic Sinkhorn, rounded to an exact vertex, locked by a dual certificate.

Instance family: n x n assignment with integer costs in [0, C] (the transport polytope with unit
marginals; dispatch-as-matching is the case the idea targets). Ground truth is the Hungarian
optimum. For each (n, C, beta*C, iterations) we measure:

  primal hit : row-argmax of the Sinkhorn plan is a permutation with optimal cost
  dual hit   : u_i = round(-log(a_i)/beta), v_j = min_i (c_ij - u_i) is an exact optimal dual
               (sum u + sum v == OPT), i.e. an integer certificate the Farkas lock could check

Two arithmetic models:
  log     : log-domain Sinkhorn in float64 (precision is not the limit; measures iterations/beta)
  fixed61 : K = exp(-beta c) stored as 60-bit fixed point in [0, 1] (entries below 2^-60 are 0),
            scalings kept in float64 (generous: in MPC they are fixed point too). This is the
            "branch-free (+, x) matrix scaling" the idea proposes; it underflows once
            beta * C > 60 ln 2 ~ 41.6.

Kill criterion written before running: if no (beta, iterations <= 32) setting reaches >= 90% exact
dual hit rate at n >= 64 with C >= 100 in the fixed61 model, the "8 Sinkhorn steps then lock"
claim is dead for exact certificates.
"""
import sys, json
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.special import logsumexp

def sinkhorn_log(c, beta, iters):
    n = c.shape[0]
    f = np.zeros(n); g = np.zeros(n)
    M = -beta * c
    for _ in range(iters):
        f = -logsumexp(M + g[None, :], axis=1)
        g = -logsumexp(M + f[:, None], axis=0)
    logP = M + f[:, None] + g[None, :]
    return logP, f / beta  # a_i = e^{f_i}; the dual potential is log(a_i)/beta

def sinkhorn_fixed61(c, beta, iters):
    n = c.shape[0]
    K = np.floor(np.exp(-beta * c) * 2.0**60) / 2.0**60
    if (K.sum(1) == 0).any() or (K.sum(0) == 0).any():
        return None, None
    a = np.ones(n); b = np.ones(n)
    with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
        for _ in range(iters):
            a = 1.0 / (K @ b)
            b = 1.0 / (K.T @ a)
        if not (np.isfinite(a).all() and np.isfinite(b).all()):
            return None, None
        P = a[:, None] * K * b[None, :]
        logP = np.log(P)
        u = np.log(a) / beta
    return logP, u

def evaluate(c, opt, logP, u):
    if logP is None:
        return False, False
    n = c.shape[0]
    perm = np.argmax(logP, axis=1)
    primal = len(set(perm.tolist())) == n and c[np.arange(n), perm].sum() == opt
    # dual: potentials enter the dual as  u_i + v_j <= c_ij ;  Sinkhorn's log a_i / beta is u_i
    ur = np.round(u - u.min())  # shift is free
    if not np.isfinite(ur).all():
        return primal, False
    v = (c - ur[:, None]).min(axis=0)
    dual = (ur.sum() + v.sum()) == opt
    return primal, dual

def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    trials = 20
    rows = []
    for n in (16, 64, 256):
        for C in (10, 100, 1000):
            insts = []
            for _ in range(trials):
                c = rng.integers(0, C + 1, size=(n, n)).astype(np.float64)
                r, s = linear_sum_assignment(c)
                insts.append((c, c[r, s].sum()))
            for bC in (10, 40, 160, 640, 2560):
                beta = bC / C
                for iters in (8, 32, 128, 512):
                    for model in ('log', 'fixed61'):
                        hp = hd = fail = 0
                        for c, opt in insts:
                            if model == 'log':
                                logP, u = sinkhorn_log(c, beta, iters)
                            else:
                                logP, u = sinkhorn_fixed61(c, beta, iters)
                                if logP is None:
                                    fail += 1
                            p, d = evaluate(c, opt, logP, u)
                            hp += p; hd += d
                        row = dict(n=n, C=C, betaC=bC, iters=iters, model=model,
                                   primal=hp / trials, dual=hd / trials, underflow=fail / trials)
                        rows.append(row)
                        print(json.dumps(row), flush=True)
    return rows

if __name__ == '__main__':
    main()
