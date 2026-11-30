# /// script
# dependencies = ["numpy", "scipy", "python-flint"]
# ///
"""Idea (c), second pass: what the small-integer certificate costs in welfare.

For each game and pool size T: maximize welfare over the pool subject to every CCE slack being at
least delta (delta = 0 is the exact welfare-max CCE; delta > 0 leaves room to round mu to
denominator 2^k). Round to the smallest dyadic denominator whose integer check passes exactly, and
report the rounded welfare, k, and the slack bit width. Pure Nash equilibria found by best
response are added to the pool (a pure NE is a CCE with denominator 1)."""
import sys, json, time
import numpy as np
from scipy.optimize import linprog
from cce_polymatrix import make_game, utilities_dev, welfare, hedge_pool, pure_ne

def dyadic(D, W, mu):
    for k in range(0, 40):
        den = 1 << k
        mi = np.floor(mu * den).astype(np.int64)
        mi[np.argmax(mu)] += den - mi.sum()
        if (mi < 0).any():
            continue
        lhs = D.astype(object) @ mi.astype(object)
        if all(v >= 0 for v in lhs):
            return k, float(W @ mi / den), max(int(v).bit_length() for v in lhs)
    return None, None, None

def main(seed, kind):
    pref, P = make_game(seed, kind)
    rng = np.random.default_rng(seed + 1000)
    ne = [x for x in (pure_ne(pref, P, rng) for _ in range(20)) if x is not None]
    for T in (64, 512, 4096):
        pool = hedge_pool(pref, P, T, rng, lr=np.sqrt(8 * np.log(20) / T) / 400) + ne
        D = np.stack([utilities_dev(pref, P, s).ravel() for s in pool], axis=1)
        W = np.array([welfare(pref, P, s) for s in pool], dtype=float)
        S = len(pool); nm = D.shape[0]
        for delta in (0.0, 0.5, 2.0):
            t0 = time.time()
            r = linprog(-W, A_ub=-D.astype(float), b_ub=-delta * np.ones(nm), A_eq=np.ones((1, S)), b_eq=[1.0],
                        bounds=[(0, None)] * S, method='highs')
            t = time.time() - t0
            if r.status == 2:
                print(json.dumps(dict(seed=seed, kind=kind, T=T, delta=delta, feasible=False, t_lp=t)), flush=True)
                continue
            if r.status != 0:
                raise RuntimeError(f'welfare LP: {r.message}')
            k, wr, sb = dyadic(D, W, r.x) if delta > 0 else (None, None, None)
            print(json.dumps(dict(seed=seed, kind=kind, T=T, pool=S, delta=delta, t_lp=round(t, 3),
                                  welfare_lp=round(-r.fun, 2), dyadic_k=k, welfare_rounded=wr,
                                  slack_bits=sb, best_pure_ne=max((welfare(pref, P, x) for x in ne), default=None),
                                  support=int((r.x > 1e-9).sum()))), flush=True)

if __name__ == '__main__':
    for kind in ('potential', 'general'):
        for s in range(int(sys.argv[1]), int(sys.argv[2])):
            main(s, kind)
