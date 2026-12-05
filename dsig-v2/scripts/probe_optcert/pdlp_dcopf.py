# /// script
# dependencies = ["numpy", "scipy", "ortools"]
# ///
"""Idea (b), the run that could reopen it: Google's PDLP (OR-tools; adaptive steps, primal-weight
updates, adaptive restarts, presolve off) on the same PTDF DC-OPF and step, with optional
feasibility polishing. PDLP runs (cold, or warm-started from the HiGHS base optimum) until its own relative
tolerance eps is met, loosest eps first, and its returned (x, y) goes through the same lock checks:
slack-balanced g inside the TRUE line limits by PTDF, and the Lagrangian bound
  L(y) = sum_i (y_i > 0 ? y_i l_i : y_i u_i) + sum_j min(lo_j r_j, hi_j r_j),  r = c - K^T y,
computed with the true row bounds, within 0.5% of the true optimum. Reports PDLP's iteration count at the
loosest tolerance whose output certifies. Float only. The solver margin is swept as in pdhg_margin_sweep.py, best per seed."""
import sys, json, os
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from ortools.pdlp.python import pdlp
from ortools.pdlp import solvers_pb2, solve_log_pb2
import pdhg_dcopf as P

def qp(net, d, gmax, margin):
    H, G, F = net['H'], net['G'], net['F']
    ng = G.shape[1]
    HG, keep = P.gen_sensitivity(net)
    K = np.vstack([np.ones((1, ng)), HG])
    H = H[keep]
    Fm = F[keep] * (1 - margin)
    q = pdlp.QuadraticProgram()
    q.objective_vector = net['cost'].copy()
    q.constraint_matrix = sp.csc_matrix(K)
    q.constraint_lower_bounds = np.concatenate([[d.sum()], -Fm + H @ d])
    q.constraint_upper_bounds = np.concatenate([[d.sum()], Fm + H @ d])
    q.variable_lower_bounds = net['gmin'].copy()
    q.variable_upper_bounds = gmax.copy()
    return q, K

def lag_bound(K, l, u, c, lo, hi, y):
    r = c - K.T @ y
    return np.sum(np.where(y > 0, y * l, y * u)) + np.sum(np.minimum(lo * r, hi * r))

def params(k, polish, eps=1e-12):
    p = solvers_pb2.PrimalDualHybridGradientParams()
    p.termination_criteria.iteration_limit = k
    p.termination_criteria.simple_optimality_criteria.eps_optimal_relative = eps
    p.termination_criteria.simple_optimality_criteria.eps_optimal_absolute = eps
    p.presolve_options.use_glop = False
    p.num_threads = 1
    p.use_feasibility_polishing = polish
    if polish:
        p.handle_some_primal_gradients_on_finite_bounds_as_residuals = False
    return p

OK_REASONS = {solve_log_pb2.TERMINATION_REASON_ITERATION_LIMIT, solve_log_pb2.TERMINATION_REASON_OPTIMAL}

def solve(q, prm, init=None):
    res = pdlp.primal_dual_hybrid_gradient(q, prm, init)
    if res.solve_log.termination_reason not in OK_REASONS:
        raise RuntimeError(solve_log_pb2.TerminationReason.Name(res.solve_log.termination_reason)
                           + ': ' + res.solve_log.termination_string)
    return res

EPS = (1e-2, 3e-3, 1e-3, 3e-4, 1e-4)

def run(seed):
    net = P.make_network(seed)
    ng = len(net['cost'])
    sd = net['d'] * 1.10; sg = net['gmax'].copy(); sg[:2] = 0.0
    if P.ptdf_lp(net, sd, sg, check=False) is None:
        print(json.dumps(dict(seed=seed, skipped='stepped case infeasible')), flush=True); return
    _, os_ = P.ptdf_lp(net, sd, sg)
    _, Ktrue = qp(net, sd, sg, 0.0)
    q0, _ = qp(net, sd, sg, 0.0)
    lt, ut = np.asarray(q0.constraint_lower_bounds), np.asarray(q0.constraint_upper_bounds)
    out = dict(seed=seed)
    for margin in (0.001, 0.002, 0.003, 0.005, 0.01):
        qb, _ = qp(net, net['d'], net['gmax'], margin)
        # warm start: the exact base optimum from HiGHS (PDLP's own base solve stops with
        # NUMERICAL_ERROR on these instances), duals mapped to PDLP's sign convention
        # (y_i > 0 where the lower row bound is active) and checked against the objective
        Kb = np.asarray(qb.constraint_matrix.todense())
        lb_, ub_ = np.asarray(qb.constraint_lower_bounds), np.asarray(qb.constraint_upper_bounds)
        rb = linprog(net['cost'], A_eq=Kb[:1], b_eq=lb_[:1], A_ub=np.vstack([Kb[1:], -Kb[1:]]),
                     b_ub=np.concatenate([ub_[1:], -lb_[1:]]), bounds=list(zip(net['gmin'], net['gmax'])), method='highs')
        if rb.status != 0:
            raise RuntimeError(f'seed {seed}: base LP {rb.message}')
        L = len(ub_) - 1
        yb = np.concatenate([rb.eqlin.marginals, rb.ineqlin.marginals[:L] - rb.ineqlin.marginals[L:]])
        gapb = abs(lag_bound(Kb, lb_, ub_, net['cost'], net['gmin'], net['gmax'], yb) - rb.fun)
        if gapb > 1e-6 * abs(rb.fun):
            raise RuntimeError(f'seed {seed}: base dual does not reproduce the optimum ({gapb})')
        init = pdlp.PrimalAndDualSolution()
        init.primal_solution = np.clip(rb.x, net['gmin'], sg)
        init.dual_solution = yb
        qs, _ = qp(net, sd, sg, margin)
        for start in ('warm', 'cold'):
            for polish in (False, True):
                key = f'{start}/polish{int(polish)}'
                out.setdefault(key, None)
                # PDLP's output at an iteration cap is not its current iterate (it repeats across
                # caps and can violate the variable bounds), so let it stop on its own relative
                # tolerance and certify what it returns, loosest tolerance first
                for eps in EPS:
                    res = pdlp.primal_dual_hybrid_gradient(qs, params(50000, polish, eps=eps),
                                                           init if start == 'warm' else None)
                    name = solve_log_pb2.TerminationReason.Name(res.solve_log.termination_reason)
                    if name != 'TERMINATION_REASON_OPTIMAL':
                        out[f'{key}/eps{eps}/{margin}'] = name
                        continue
                    g, y = np.asarray(res.primal_solution), np.asarray(res.dual_solution)
                    g2, over, box_ok = P.certify(net, sd, sg, g, None, os_)
                    lb = lag_bound(Ktrue, lt, ut, net['cost'], net['gmin'], sg, y)
                    if over <= 0 and box_ok and net['cost'] @ g2 - lb <= 0.005 * abs(os_):
                        it = res.solve_log.iteration_count
                        if out[key] is None or it < out[key][0]:
                            out[key] = (it, margin, eps)
                        break
    print(json.dumps(out), flush=True)

if __name__ == '__main__':
    if len(sys.argv) > 3:
        P.SIZE = P.SIZES[sys.argv[3]]
    for s in range(int(sys.argv[1]), int(sys.argv[2])):
        run(s)
