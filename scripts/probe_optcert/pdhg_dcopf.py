"""Falsifier for idea (b): warm-started fixed-point PDHG on a 50-bus DC-OPF across a sharp step.

Network: 50 buses, a random spanning tree plus chords (~78 lines), reactances in [0.05, 0.3] p.u.,
12 generators (2 of them zero-cost "solar"), loads on 36 buses. Line limits are calibrated so the
base case has several binding lines. The step (eclipse entry): both solar units drop to 0 MW,
and load rises 10% at every bus.

LP in the B-theta form (sparse public A, the shape the idea assumes):
  min c.g   s.t.  B theta - G g = -d    (one row per bus)
                  -F <= Bf theta <= F   (two rows per line)
                  gmin <= g <= gmax,  -pi <= theta <= pi,  theta_0 = 0
PDHG (Chambolle-Pock) with Ruiz-scaled public A, constant step 0.95/||A||, primal weight w, and
optionally fixed-period restarts to the running average (data-independent, so no comparisons).

What "solved" means here (the certificate the Farkas lock would check, all public-linear):
  * the generation g is balanced by moving the slack unit (g_slack += D - sum g) and is then
    checked line by line with the public PTDF matrix: max overload <= 0 (true limits); the solver
    runs against limits tightened by a margin so its approximate iterate lands strictly inside;
  * the dual iterate y gives a valid lower bound L(y) = q.y + sum_j min(l_j r_j, u_j r_j),
    r = c - A^T y (every variable is boxed, so any y with the right signs is a certificate);
  * certified gap (c.g - L(y)) / |c.g*| <= 0.5%.
Kill criterion written before running: warm-started 16-bit PDHG needs > 150 iterations (the
idea's own threshold) to reach a certified 0.5% gap with true-limit feasibility.
"""
import sys, json
import numpy as np
from scipy.optimize import linprog

SIZES = {'50': (50, 78, 12, 36), '300': (300, 470, 60, 216)}  # buses, lines, units, loads
SIZE = SIZES['50']

def make_network(seed):
    rng = np.random.default_rng(seed)
    N, NL, NG, ND = SIZE
    lines = set()
    for i in range(1, N):
        lines.add((int(rng.integers(0, i)), i))
    while len(lines) < NL:
        i, j = sorted(rng.choice(N, 2, replace=False).tolist())
        lines.add((i, j))
    lines = sorted(lines)
    L = len(lines)
    x = rng.uniform(0.05, 0.3, L)
    Bf = np.zeros((L, N))
    for k, (i, j) in enumerate(lines):
        Bf[k, i] = 1 / x[k]; Bf[k, j] = -1 / x[k]
    Cinc = np.zeros((L, N))
    for k, (i, j) in enumerate(lines):
        Cinc[k, i] = 1; Cinc[k, j] = -1
    B = Cinc.T @ Bf
    gen_bus = rng.choice(N, NG, replace=False)
    cost = rng.uniform(10, 60, NG); cost[:2] = 0.0  # two solar units
    gmax = rng.uniform(1.0, 4.0, NG); gmin = np.zeros(NG)
    gmin[2:] = 0.1 * gmax[2:]
    d = np.zeros(N)
    load_bus = rng.choice(N, ND, replace=False)
    d[load_bus] = rng.uniform(0.2, 0.9, ND)
    d *= 0.5 * gmax.sum() / d.sum()
    G = np.zeros((N, NG)); G[gen_bus, np.arange(NG)] = 1
    # PTDF with bus 0 as slack/reference
    Br = B[1:, 1:]
    H = np.zeros((L, N)); H[:, 1:] = Bf[:, 1:] @ np.linalg.inv(Br)
    # line limits: unconstrained merit-order flows, then cap a third of the lines below them
    g0 = solve_ed(cost, gmin, gmax, d.sum())
    f0 = H @ (G @ g0 - d)
    F = np.maximum(np.abs(f0) * rng.uniform(1.5, 3.0, L), 0.8)
    net = dict(N=N, L=L, B=B, Bf=Bf, H=H, G=G, cost=cost, gmin=gmin, gmax=gmax, d=d, F=F, gen_bus=gen_bus)
    # cap the heaviest lines below their merit-order flow, one at a time, keeping both the base and
    # the stepped case feasible, until 8 caps hold
    step_gmax = gmax.copy(); step_gmax[:2] = 0.0
    caps = 0
    for k in np.argsort(-np.abs(f0)):
        old = F[k]
        F[k] = max(np.abs(f0[k]) * 0.85, 0.05)
        if ptdf_lp(net, d, gmax, check=False) is None or ptdf_lp(net, d * 1.1, step_gmax, check=False) is None:
            F[k] = old
        else:
            caps += 1
        if caps == 8:
            break
    return net

def solve_ed(cost, gmin, gmax, D):
    r = linprog(cost, A_eq=np.ones((1, len(cost))), b_eq=[D], bounds=list(zip(gmin, gmax)), method='highs')
    return r.x

def ptdf_lp(net, d, gmax, check=True):
    """Ground truth on the g-only PTDF form."""
    H, G, F = net['H'], net['G'], net['F']
    A_ub = np.vstack([H @ G, -H @ G]); b_ub = np.concatenate([F + H @ d, F - H @ d])
    r = linprog(net['cost'], A_ub=A_ub, b_ub=b_ub, A_eq=np.ones((1, len(net['cost']))), b_eq=[d.sum()],
                bounds=list(zip(net['gmin'], gmax)), method='highs')
    if r.status == 2 and not check:
        return None  # HiGHS proved the LP infeasible
    if r.status != 0:
        raise RuntimeError(f'ptdf_lp: {r.message}')
    return r.x, r.fun

def angle_bound(net):
    """|theta_i - theta_0| <= sum over a tree path of |flow_l| x_l <= sum of F_l x_l, for every
    dispatch meeting the line limits, so this box does not cut the PTDF-feasible set."""
    N = net['N']
    adj = [[] for _ in range(N)]
    for k in range(net['L']):
        i, j = np.nonzero(net['Bf'][k])[0]
        w = net['F'][k] / abs(net['Bf'][k, i])  # F_l * x_l
        adj[i].append((j, w)); adj[j].append((i, w))
    bound = np.full(N, np.inf); bound[0] = 0.0
    order = [0]
    for u in order:
        for v, w in adj[u]:
            if bound[v] == np.inf:
                bound[v] = bound[u] + w; order.append(v)
    assert np.isfinite(bound).all()
    return bound

def build_lp(net, d, gmax, margin):
    """Variables z = (g[12], theta[50]). Rows: N balance equalities, then 2L inequalities as >=."""
    N, L = net['N'], net['L']
    A_eq = np.hstack([-net['G'], net['B']]); q_eq = -d
    Fm = net['F'] * (1 - margin)
    ng = len(net['cost'])
    A_in = np.vstack([np.hstack([np.zeros((L, ng)), -net['Bf']]), np.hstack([np.zeros((L, ng)), net['Bf']])])
    q_in = np.concatenate([-Fm, -Fm])  # -Bf th >= -F, Bf th >= -F
    A = np.vstack([A_eq, A_in]); q = np.concatenate([q_eq, q_in])
    c = np.concatenate([net['cost'], np.zeros(N)])
    tb = angle_bound(net)
    lo = np.concatenate([net['gmin'], -tb]); hi = np.concatenate([gmax, tb])
    lo[ng] = hi[ng] = 0.0  # reference angle
    return A, q, c, lo, hi, N  # first N rows are equalities

def build_lp_ptdf(net, d, gmax, margin):
    """Variables g[12]. Row 0: sum g = D (equality). Then 2L rows: F - H(Gg - d) >= 0 both signs."""
    H, G = net['H'], net['G']
    Fm = net['F'] * (1 - margin)
    HG, keep = gen_sensitivity(net)
    Hk = H[keep]; Fk = Fm[keep]
    A = np.vstack([np.ones((1, G.shape[1])), -HG, HG])
    q = np.concatenate([[d.sum()], -Fk - Hk @ d, -Fk + Hk @ d])
    return A, q, net['cost'].copy(), net['gmin'].copy(), gmax.copy(), 1

def gen_sensitivity(net):
    """H G with float noise (|entry| < 1e-9) zeroed, and the lines it leaves with no generator
    sensitivity dropped. Such a line's flow is fixed by the loads alone, so its limit is a check on
    public data, not a constraint on g; certify() still checks every line. Left in, the noise rows
    (entries ~1e-17) get scaled by ~1e8 under Ruiz and wreck PDHG's conditioning; PDLP reports
    NUMERICAL_ERROR on them."""
    HG = net['H'] @ net['G']
    HG = np.where(np.abs(HG) < 1e-9, 0.0, HG)
    keep = np.abs(HG).max(axis=1) > 0
    return HG[keep], keep

def ruiz(A, iters=10):
    m, n = A.shape
    dr = np.ones(m); dc = np.ones(n)
    As = A.copy()
    for _ in range(iters):
        r = np.sqrt(np.abs(As).max(axis=1)); r[r == 0] = 1
        s = np.sqrt(np.abs(As).max(axis=0)); s[s == 0] = 1
        As = As / r[:, None] / s[None, :]
        dr /= r; dc /= s
    return As, dr, dc  # As = diag(dr) A diag(dc)

def quant(v, bits, bound):
    if bits is None:
        return v
    step = bound / 2.0 ** (bits - 1)
    return np.clip(np.round(v / step) * step, -bound, bound - step)

def certify(net, d, gmax, g, y_eq, opt):
    """The lock's checks on (g, y): balance by slack, PTDF overload, dual bound from y (unscaled)."""
    g = g.copy()
    slack = 2  # first non-solar unit absorbs the imbalance
    g[slack] += d.sum() - g.sum()
    over = np.max(np.abs(net['H'] @ (net['G'] @ g - d)) - net['F'])
    box_ok = np.all(g >= net['gmin'] - 1e-12) and np.all(g <= gmax + 1e-12)
    return g, over, box_ok

def dual_bound(A, q, c, lo, hi, neq, y):
    y = y.copy(); y[neq:] = np.maximum(y[neq:], 0)
    r = c - A.T @ y
    return q @ y + np.sum(np.minimum(lo * r, hi * r))

def pdhg(A, q, c, lo, hi, neq, x0, y0, iters, bits, w, restart, monitor, ycap):
    """restart: 0 none; 'adaptive' restarts to the average when its KKT error falls below 0.2x the
    error at the last restart (cuPDLP's sufficient-decay rule; a handful of comparisons per check).
    Fixed point: coordinate i of x lives on the grid hi_i-lo_i over 2^bits steps, coordinate j of y on
    the grid 2*ycap/dr_j over 2^bits steps (public scales: box widths and a public price cap)."""
    As, dr, dc = ruiz(A)
    cs = c * dc; qs = q * dr; los = lo / dc; his = hi / dc
    eta = 0.95 / np.linalg.norm(As, 2)
    tau, sig = eta / w, eta * w
    xstep = (his - los) / 2.0 ** bits if bits else None
    ystep = 2 * ycap / dr / 2.0 ** bits if bits else None
    def qx(v):
        if bits is None:
            return v
        safe = np.where(xstep > 0, xstep, 1.0)  # a fixed variable (lo == hi) stays at lo
        return np.clip(los + np.round((v - los) / safe) * xstep, los, his)
    def qy(v):
        return v if bits is None else np.clip(np.round(v / ystep) * ystep, -ycap / dr, ycap / dr)
    def kkt(x, y):
        yp = y.copy(); yp[neq:] = np.maximum(yp[neq:], 0)
        rp = qs - As @ x; rp[neq:] = np.maximum(rp[neq:], 0)
        r = cs - As.T @ yp
        lb = qs @ yp + np.sum(np.minimum(los * r, his * r))
        # dual residual: the part of r the box cannot absorb is zero for boxed vars; use the gap
        return np.linalg.norm(rp) + abs(cs @ x - lb)
    x = qx(x0 / dc); y = qy(y0 / dr)
    xb = np.zeros_like(x); yb = np.zeros_like(y); k = 0
    last = kkt(x, y)
    for t in range(1, iters + 1):
        xn = qx(np.clip(x - tau * (cs - As.T @ y), los, his))
        yn = y + sig * (qs - As @ (2 * xn - x))
        yn[neq:] = np.maximum(yn[neq:], 0)
        x, y = xn, qy(yn)
        xb += x; yb += y; k += 1
        if restart and t % 16 == 0:
            xa, ya = qx(xb / k), qy(yb / k)
            ea, ec = kkt(xa, ya), kkt(x, y)
            cand, e = ((xa, ya), ea) if ea < ec else ((x, y), ec)
            if e < 0.2 * last:
                x, y = cand; last = e
                xb[:] = 0; yb[:] = 0; k = 0
        if monitor(t, x * dc, y * dr):
            return t
        if k > 1 and monitor(t, qx(xb / k) * dc, qy(yb / k) * dr):
            return t  # the ergodic average certifies (Chambolle-Pock's guarantee is on it)
    return None

ITERS = 5000

def run(seed, out):
    net = make_network(seed)
    base_d = net['d']; base_gmax = net['gmax'].copy()
    step_d = base_d * 1.10; step_gmax = base_gmax.copy(); step_gmax[:2] = 0.0
    gb, ob = ptdf_lp(net, base_d, base_gmax)
    gs, os_ = ptdf_lp(net, step_d, step_gmax)
    margin = 0.01
    # base-case warm start: exact optimum of the base LP in the B-theta form (HiGHS duals)
    A, q, c, lo, hi, neq = build_lp(net, base_d, base_gmax, margin)
    bounds = list(zip(lo, hi))
    r = linprog(c, A_eq=A[:neq], b_eq=q[:neq], A_ub=-A[neq:], b_ub=-q[neq:], bounds=bounds, method='highs')
    x_warm = r.x; y_warm = np.concatenate([r.eqlin.marginals, -r.ineqlin.marginals])
    assert dual_bound(A, q, c, lo, hi, neq, y_warm) <= r.fun + 1e-6
    A, q, c, lo, hi, neq = build_lp(net, step_d, step_gmax, margin)
    x_warm = np.clip(x_warm, lo, hi)
    binding = int(np.sum(np.abs(np.abs(net['H'] @ (net['G'] @ gs - step_d)) - net['F']) < 1e-6))
    res = dict(seed=seed, base_cost=ob, step_cost=os_, binding_lines_step=binding,
               cost_jump=(os_ - ob) / ob)
    ycap = 4 * net['cost'].max() * 50  # public price cap (bus prices are bounded by VOLL-like caps)
    forms = {'btheta': (build_lp(net, step_d, step_gmax, margin), x_warm, y_warm)}
    Ap, qp, cp, lop, hip, neqp = build_lp_ptdf(net, base_d, base_gmax, margin)
    rp = linprog(cp, A_eq=Ap[:1], b_eq=qp[:1], A_ub=-Ap[1:], b_ub=-qp[1:], bounds=list(zip(lop, hip)), method='highs')
    yp_warm = np.concatenate([rp.eqlin.marginals, -rp.ineqlin.marginals])
    forms['ptdf'] = (build_lp_ptdf(net, step_d, step_gmax, margin), rp.x, yp_warm)
    q_true = {'btheta': build_lp(net, step_d, step_gmax, 0.0)[1], 'ptdf': build_lp_ptdf(net, step_d, step_gmax, 0.0)[1]}
    for form, ((A, q, c, lo, hi, neq), xw, yw) in forms.items():
        for start in ('warm', 'cold'):
            x0 = np.clip(xw, lo, hi) if start == 'warm' else np.clip(np.zeros_like(c), lo, hi)
            y0 = yw if start == 'warm' else np.zeros_like(q)
            for bits in (16, 20, 24, 32, None):
                best = None
                for w in (0.01, 0.1, 1.0, 10.0, 100.0):
                    for restart in (0, 1):
                        first = {}
                        def monitor(t, x, y):
                            g = x[:len(net['cost'])]
                            g2, over, box_ok = certify(net, step_d, step_gmax, g, None, os_)
                            feas = over <= 0 and box_ok
                            lb = dual_bound(A, q_true[form], c, lo, hi, neq, y)  # bounds the true LP
                            gap = (net['cost'] @ g2 - lb) / abs(os_)
                            if feas and 'feas' not in first: first['feas'] = t
                            if gap <= 0.005 and 'gap' not in first: first['gap'] = t
                            return feas and gap <= 0.005
                        it = pdhg(A, q, c, lo, hi, neq, x0, y0, ITERS, bits, w, restart, monitor, ycap)
                        rec = dict(it=it, w=w, restart=restart, first_feas=first.get('feas'), first_gap=first.get('gap'))
                        if it is not None and (best is None or best['it'] is None or it < best['it']):
                            best = rec
                        elif best is None:
                            best = rec
                res[f'{form}/{start}/b{bits}'] = best
    out.write(json.dumps(res) + '\n'); out.flush()

if __name__ == '__main__':
    for s in range(int(sys.argv[1]), int(sys.argv[2])):
        run(s, sys.stdout)
