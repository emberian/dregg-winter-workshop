# /// script
# dependencies = ["numpy", "scipy", "highspy"]
# ///
"""Idea (b), the alternative to PDHG: how many simplex pivots does a solver warm-started from the
base-case optimal basis need after the eclipse step? HiGHS's dual simplex on the PTDF form, with
the base basis installed and presolve off; the reported simplex iteration count is the pivot count.
A cold solve (no basis, presolve off) is the comparison."""
import sys, json
import numpy as np
import highspy
import pdhg_dcopf as P

def model(net, d, gmax):
    H, G, F = net['H'], net['G'], net['F']
    A = np.vstack([np.ones((1, G.shape[1])), H @ G])
    lo = np.concatenate([[d.sum()], -F + H @ d])
    hi = np.concatenate([[d.sum()], F + H @ d])
    return A, lo, hi, net['cost'], net['gmin'], gmax

def solve(net, d, gmax, basis=None):
    A, rlo, rhi, c, clo, chi = model(net, d, gmax)
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('presolve', 'off'); h.setOptionValue('solver', 'simplex')
    h.setOptionValue('simplex_strategy', 1)  # dual simplex
    lp = highspy.HighsLp()
    ng = A.shape[1]
    lp.num_col_ = ng; lp.num_row_ = A.shape[0]
    lp.col_cost_ = c; lp.col_lower_ = clo; lp.col_upper_ = chi
    lp.row_lower_ = rlo; lp.row_upper_ = rhi
    Ac = A.T  # column-wise storage
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    starts, idx, val = [0], [], []
    for j in range(ng):
        nz = np.nonzero(np.abs(Ac[j]) > 1e-14)[0]
        idx += nz.tolist(); val += Ac[j, nz].tolist(); starts.append(len(idx))
    lp.a_matrix_.start_ = starts; lp.a_matrix_.index_ = idx; lp.a_matrix_.value_ = val
    lp.a_matrix_.num_col_ = ng; lp.a_matrix_.num_row_ = A.shape[0]
    h.passModel(lp)
    if basis is not None:
        h.setBasis(basis)
    h.run()
    return h.getInfo().simplex_iteration_count, h.getInfo().objective_function_value, h.getBasis(), h.getModelStatus()

P.SIZE = P.SIZES[sys.argv[3] if len(sys.argv) > 3 else '50']
for s in range(int(sys.argv[1]), int(sys.argv[2])):
    net = P.make_network(s)
    sg = net['gmax'].copy(); sg[:2] = 0.0
    if P.ptdf_lp(net, net['d'] * 1.1, sg, check=False) is None:
        print(json.dumps(dict(seed=s, skipped='stepped case infeasible')), flush=True)
        continue
    _, ob, basis, sb = solve(net, net['d'], net['gmax'])
    it_warm, ow, _, st = solve(net, net['d'] * 1.1, sg, basis)
    it_cold, oc, _, sc = solve(net, net['d'] * 1.1, sg)
    for status in (sb, st, sc):
        if status != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError(f'seed {s}: HiGHS status {status}')
    _, ref = P.ptdf_lp(net, net['d'] * 1.1, sg)
    print(json.dumps(dict(seed=s, warm_pivots=it_warm, cold_pivots=it_cold, status=str(st),
                          obj_ok=bool(abs(ow - ref) < 1e-6 * abs(ref)))), flush=True)
