"""PTDF-form PDHG across the eclipse step: iterations to a certified 0.5% gap with true-limit
feasibility, as a function of the solver's line-limit margin (larger margin: feasible sooner,
but the certified gap includes the cost of the tightening)."""
import sys, json
import numpy as np
from scipy.optimize import linprog
import pdhg_dcopf as P

def run(seed):
    net = P.make_network(seed)
    if P.ptdf_lp(net, net['d'] * 1.10, np.where(np.arange(len(net['cost'])) < 2, 0.0, net['gmax']), check=False) is None:
        print(json.dumps(dict(seed=seed, skipped='stepped case infeasible')), flush=True)
        return
    bd, bg = net['d'], net['gmax'].copy()
    sd = bd * 1.10; sg = bg.copy(); sg[:2] = 0.0
    _, os_ = P.ptdf_lp(net, sd, sg)
    ycap = 4 * net['cost'].max() * 50
    out = dict(seed=seed)
    for margin in MARGINS:
        Ab, qb, cb, lob, hib, _ = P.build_lp_ptdf(net, bd, bg, margin)
        rb = linprog(cb, A_eq=Ab[:1], b_eq=qb[:1], A_ub=-Ab[1:], b_ub=-qb[1:], bounds=list(zip(lob, hib)), method='highs')
        if rb.status == 2:
            out[f'm{margin}'] = 'base infeasible'; continue
        if rb.status != 0:
            raise RuntimeError(f'base LP at margin {margin}: {rb.message}')
        yw = np.concatenate([rb.eqlin.marginals, -rb.ineqlin.marginals])
        A, q, c, lo, hi, neq = P.build_lp_ptdf(net, sd, sg, margin)
        # the certificate bounds the TRUE problem: any y >= 0 is a valid dual for the margin-0 LP,
        # whose right-hand side differs only in the line rows
        _, q_true, _, _, _, _ = P.build_lp_ptdf(net, sd, sg, 0.0)
        for start in ('warm', 'cold'):
            x0 = np.clip(rb.x, lo, hi) if start == 'warm' else lo.copy()
            y0 = yw if start == 'warm' else np.zeros_like(q)
            for bits in (16, None):
                best = None
                for w in (1.0, 3.0, 10.0, 30.0, 100.0):
                    for restart in (0, 1):
                        def mon(t, x, y):
                            g2, over, ok = P.certify(net, sd, sg, x, None, os_)
                            lb = P.dual_bound(A, q_true, c, lo, hi, neq, y)
                            return over <= 0 and ok and (net['cost'] @ g2 - lb) <= 0.005 * abs(os_)
                        it = P.pdhg(A, q, c, lo, hi, neq, x0, y0, 3000, bits, w, restart, mon, ycap)
                        if it is not None and (best is None or it < best[0]):
                            best = (it, w, restart)
                out[f'm{margin}/{start}/b{bits}'] = best
    print(json.dumps(out), flush=True)

MARGINS = (0.01, 0.03, 0.05, 0.1)

if __name__ == '__main__':
    if len(sys.argv) > 3:
        P.SIZE = P.SIZES[sys.argv[3]]
        MARGINS = (0.01,)
    for s in range(int(sys.argv[1]), int(sys.argv[2])):
        run(s)
