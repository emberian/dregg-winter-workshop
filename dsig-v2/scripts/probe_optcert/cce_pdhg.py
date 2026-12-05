# /// script
# dependencies = ["numpy", "scipy", "python-flint"]
# ///
"""Idea (c), in-MPC solver question: can a fixed-iteration PDHG (public step sizes, no pivoting)
find a pool reweighting whose dyadic rounding passes the exact CCE check? The LP is the
max-min-slack game  max t  s.t.  D mu >= t, sum mu = 1, mu >= 0,  solved by the same PDHG as
pdhg_dcopf.py (Ruiz scaling, KKT-based restarts). Monitor: every 16 iterations, normalize the
clipped mu and try dyadic denominators 2^k, k <= 16, with the exact integer check. Reports the
first passing iteration. Game utilities are private in the dark setting, so D's scaling is not
public; Ruiz scaling on D is a cost the MPC would pay once."""
import sys, json
import numpy as np
from cce_polymatrix import make_game, utilities_dev, hedge_pool
from pdhg_dcopf import pdhg

def passes(D, mu):
    mu = np.clip(mu, 0, None)
    if mu.sum() <= 0:
        return None
    mu = mu / mu.sum()
    for k in range(0, 17):
        den = 1 << k
        mi = np.floor(mu * den).astype(np.int64)
        mi[np.argmax(mu)] += den - mi.sum()
        if (D.astype(object) @ mi.astype(object) >= 0).all():
            return k
    return None

def main(seed, T):
    pref, P = make_game(seed, 'general')
    rng = np.random.default_rng(seed + 1000)
    pool = hedge_pool(pref, P, T, rng, lr=np.sqrt(8 * np.log(20) / T) / 400)
    D = np.stack([utilities_dev(pref, P, s).ravel() for s in pool], axis=1)
    nm, S = D.shape
    # variables z = (mu[S], t); rows: sum mu = 1 (equality), then D mu - t >= 0
    A = np.vstack([np.concatenate([np.ones(S), [0.0]])[None, :], np.hstack([D.astype(float), -np.ones((nm, 1))])])
    q = np.concatenate([[1.0], np.zeros(nm)])
    c = np.zeros(S + 1); c[-1] = -1.0
    lo = np.concatenate([np.zeros(S), [-1000.0]]); hi = np.concatenate([np.ones(S), [1000.0]])
    out = dict(seed=seed, T=T)
    for w in (0.1, 1.0, 10.0):
        hit = {}
        def mon(t, x, y):
            if t % 16:
                return False
            k = passes(D, x[:S])
            if k is not None:
                hit['k'] = k
                return True
            return False
        it = pdhg(A, q, c, lo, hi, 1, np.full(S + 1, 0.0), np.zeros(nm + 1), 20000, None, w, 1, mon, 1e6)
        out[f'w{w}'] = (it, hit.get('k'))
    print(json.dumps(out), flush=True)

if __name__ == '__main__':
    for s in range(int(sys.argv[1]), int(sys.argv[2])):
        for T in (64, 512):
            main(s, T)
