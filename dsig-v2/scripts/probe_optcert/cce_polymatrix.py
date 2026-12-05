# /// script
# dependencies = ["numpy", "scipy", "python-flint"]
# ///
"""Falsifier for idea (c): an exact coarse correlated equilibrium for 10 agents x 20 actions.

Game (satellite slot / conjunction avoidance, integer utilities): agent i picks slot a_i in 0..19.
  u_i(a) = pref_i[a_i] - sum_{j != i} P_ij[a_i, a_j]
with P_ij a collision penalty when slots coincide (large) or are adjacent (small), scaled by a
per-pair conjunction weight. The game is polymatrix (pairwise), which is what real conjunction
games look like and what makes anything here tractable.

The idea as written puts a distribution mu over all joint actions: 20^10 ~ 1.0e13 LP variables.
That LP cannot be written down. What can: mu supported on a pool S of pure profiles, with the
200 CCE rows  sum_s mu_s (u_i(s) - u_i(a', s_-i)) >= 0  for every i and a'.

Pipeline: Hedge (no-regret) for T rounds gives product strategies sigma^t; sample one pure profile
per round into S; solve the 200-row LP over S with HiGHS (max welfare); re-solve the basis exactly
over Q (python-flint); verify every row exactly. If infeasible over S, double T.

Measured: T, |S|, LP time, exact solve time, support size, the bit size of the common denominator
of mu and of the integer slack values (what the lock's range checks must cover), and whether the
exact check passes.

Kill criterion written before running: no exact CCE found with |S| <= 4096 within 60 s, or the
certificate's integers exceed 2^60 (no longer fits one field61 element with a range check).
"""
import sys, json, time
import numpy as np
from scipy.optimize import linprog
import flint

def make_game(seed, kind, n=10, m=20):
    """kind 'potential': P_ji = P_ij^T (symmetric conjunction cost; an exact potential game, so a
    pure Nash equilibrium exists). kind 'general': each side's penalty drawn independently and a
    random sign flip on some pairs (one side gains from the other's slot: a pursuit-evasion /
    jamming pair), which is not a potential game in general."""
    rng = np.random.default_rng(seed)
    pref = rng.integers(0, 50, size=(n, m))
    P = np.zeros((n, n, m, m), dtype=np.int64)
    for i in range(n):
        for j in range(i + 1, n):
            w = int(rng.integers(0, 4))  # conjunction weight of the pair; 0 = never close
            if w == 0:
                continue
            M = np.zeros((m, m), dtype=np.int64)
            for a in range(m):
                M[a, a] = 100 * w
                if a + 1 < m:
                    M[a, a + 1] = M[a + 1, a] = 20 * w
            if kind == 'potential':
                P[i, j] = M; P[j, i] = M.T
            else:
                wj = int(rng.integers(0, 4))
                sign = -1 if rng.random() < 0.3 else 1
                P[i, j] = M; P[j, i] = sign * (M.T // max(w, 1)) * wj
    return pref, P

def pure_ne(pref, P, rng, rounds=200):
    """Best-response dynamics from a random start; returns a pure NE or None."""
    n, m = pref.shape
    s = rng.integers(0, m, size=n)
    for _ in range(rounds):
        moved = False
        for i in range(n):
            D = utilities_dev(pref, P, s)[i]
            if D.min() < 0:
                s[i] = int(np.argmin(D)); moved = True
        if not moved:
            return s
    return None

def small_cce(pref, P, pool):
    """Max-min-slack CCE over the pool, then round mu to denominators 2^k; smallest k that passes
    the exact integer check. Returns (k, t_star, slack_bits) or (None, t_star, None)."""
    n, m = pref.shape
    S = len(pool)
    D = np.stack([utilities_dev(pref, P, s).ravel() for s in pool], axis=1)
    # variables (mu, t): max t  s.t.  D mu - t >= 0, sum mu = 1, mu >= 0, t <= 1000
    A_ub = np.hstack([-D.astype(float), np.ones((n * m, 1))])
    c = np.zeros(S + 1); c[-1] = -1
    r = linprog(c, A_ub=A_ub, b_ub=np.zeros(n * m), A_eq=np.hstack([np.ones((1, S)), [[0]]]), b_eq=[1.0],
                bounds=[(0, None)] * S + [(None, 1000)], method='highs')
    if r.status == 2:
        return None, None, None
    if r.status != 0:
        raise RuntimeError(f'small_cce LP: {r.message}')
    mu = r.x[:S]; t_star = -r.fun
    for k in range(1, 40):
        den = 1 << k
        mi = np.floor(mu * den).astype(np.int64)
        mi[np.argmax(mu)] += den - mi.sum()
        if (mi < 0).any():
            continue
        lhs = D.astype(object) @ mi.astype(object)
        if all(v >= 0 for v in lhs):
            return k, t_star, max(int(v).bit_length() for v in lhs)
    return None, t_star, None

def utilities_dev(pref, P, s):
    """D[i, a'] = u_i(s) - u_i(a', s_-i) for the pure profile s."""
    n, m = pref.shape
    D = np.zeros((n, m), dtype=np.int64)
    for i in range(n):
        dev = pref[i].copy()  # u_i(a', s_-i) for every a'
        for j in range(n):
            if j != i:
                dev = dev - P[i, j][:, s[j]]
        D[i] = dev[s[i]] - dev
    return D

def welfare(pref, P, s):
    n = len(s)
    return int(sum(pref[i, s[i]] - sum(P[i, j][s[i], s[j]] for j in range(n) if j != i) for i in range(n)))

def hedge_pool(pref, P, T, rng, lr):
    n, m = pref.shape
    L = np.zeros((n, m))
    pool = []
    for t in range(T):
        sig = np.exp(-lr * (L - L.min(axis=1, keepdims=True)))
        sig /= sig.sum(axis=1, keepdims=True)
        s = np.array([rng.choice(m, p=sig[i]) for i in range(n)])
        pool.append(s)
        # expected payoff of each action against the others' mixed strategies (polymatrix)
        for i in range(n):
            pay = pref[i].astype(float).copy()
            for j in range(n):
                if j != i:
                    pay -= P[i, j] @ sig[j]
            L[i] -= pay
    return pool

def exact_cce(pref, P, pool):
    n, m = pref.shape
    S = len(pool)
    D = np.stack([utilities_dev(pref, P, s).ravel() for s in pool], axis=1)  # (n*m) x S
    W = np.array([welfare(pref, P, s) for s in pool], dtype=float)
    t0 = time.time()
    r = linprog(-W, A_ub=-D.astype(float), b_ub=np.zeros(n * m), A_eq=np.ones((1, S)), b_eq=[1.0],
                bounds=[(0, None)] * S, method='highs-ds')
    t_lp = time.time() - t0
    if r.status == 2:
        return dict(feasible=False, t_lp=t_lp)
    if r.status != 0:
        raise RuntimeError(f'exact_cce LP: {r.message}')
    t0 = time.time()
    supp = np.where(r.x > 1e-9)[0]
    slack = -D.astype(float) @ r.x  # = -(D mu) <= 0 ; tight rows have D mu ~ 0
    tight = np.where(np.abs(D.astype(float) @ r.x) < 1e-9)[0]
    # basic solution: the support's columns, restricted to tight rows plus the simplex row
    rows = [D[k, supp].tolist() for k in tight] + [[1] * len(supp)]
    rhs = [0] * len(tight) + [1]
    A = flint.fmpq_mat(len(rows), len(supp), [flint.fmpq(int(v)) for row in rows for v in row])
    b = flint.fmpq_mat(len(rows), 1, [flint.fmpq(v) for v in rhs])
    # least-squares-free exact solve: pick a nonsingular square subsystem via rref
    aug = flint.fmpq_mat(len(rows), len(supp) + 1, [v for k in range(len(rows)) for v in
                          [A[k, j] for j in range(len(supp))] + [b[k, 0]]])
    R, rank = aug.rref()
    mu = [flint.fmpq(0)] * len(supp)
    piv = []
    r_i = 0
    for j in range(len(supp)):
        if r_i < rank and R[r_i, j] == 1 and all(R[r_i, k] == 0 for k in range(j)):
            piv.append(j); r_i += 1
    if len(piv) != len(supp) or any(R[k, len(supp)] != 0 for k in range(len(supp), len(rows)) if k < R.nrows()):
        return dict(feasible=True, exact=False, reason='basis not determined by tight rows', t_lp=t_lp,
                    support=len(supp), tight=len(tight))
    for k, j in enumerate(piv):
        mu[j] = R[k, len(supp)]
    t_exact = time.time() - t0
    den = 1
    for v in mu:
        den = den * v.q // flint.fmpz.gcd(den, v.q) if hasattr(flint.fmpz, 'gcd') else int(np.lcm(int(den), int(v.q)))
    den = int(den)
    mu_int = [int(v * den) for v in mu]
    ok = all(v >= 0 for v in mu_int) and sum(mu_int) == den
    Dz = D[:, supp]
    lhs = [sum(int(Dz[k, j]) * mu_int[j] for j in range(len(supp))) for k in range(n * m)]
    ok = ok and all(v >= 0 for v in lhs)
    return dict(feasible=True, exact=bool(ok), t_lp=t_lp, t_exact=t_exact, support=len(supp),
                tight=len(tight), den_bits=den.bit_length(), mu_bits=max(v.bit_length() for v in mu_int),
                slack_bits=max(v.bit_length() for v in lhs),
                welfare=float(-r.fun), coeff_bits=int(np.abs(Dz).max()).bit_length())

def main(seed, kind):
    pref, P = make_game(seed, kind)
    rng = np.random.default_rng(seed + 1000)
    ne = [pure_ne(pref, P, rng) for _ in range(20)]
    ne = [x for x in ne if x is not None]
    best_ne = max((welfare(pref, P, x) for x in ne), default=None)
    for T in (64, 128, 256, 512, 1024, 2048, 4096):
        t0 = time.time()
        pool = hedge_pool(pref, P, T, rng, lr=np.sqrt(8 * np.log(20) / T) / 400)
        t_pool = time.time() - t0
        res = exact_cce(pref, P, pool)
        t0 = time.time()
        k, t_star, sb = small_cce(pref, P, pool) if res.get('feasible') else (None, None, None)
        res.update(seed=seed, kind=kind, T=T, t_pool=t_pool, distinct=len({tuple(s) for s in pool}),
                   pure_ne_found=len(ne), best_pure_ne_welfare=best_ne,
                   dyadic_k=k, max_min_slack=t_star, dyadic_slack_bits=sb, t_small=time.time() - t0)
        print(json.dumps(res), flush=True)
        if res.get('exact'):
            break

if __name__ == '__main__':
    for kind in ('potential', 'general'):
        for s in range(int(sys.argv[1]), int(sys.argv[2])):
            main(s, kind)
