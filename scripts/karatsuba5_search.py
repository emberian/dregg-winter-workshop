#!/usr/bin/env python3
"""Search for 5-term polynomial product formulas with few symmetric products.

A symmetric product is P_u = (u . a)(u . b) with u in {0, +-1, (+-2)}^5. The outputs of
a * b are c_k = sum_{i+j=k} a_i b_j, k = 0..8, nine symmetric bilinear forms T_k in the
15-dimensional space S of symmetric 5x5 matrices. A set U of products computes every c_k as a
rational combination iff span{u u^T : u in U} contains every T_k.

The functionals on S that vanish on every T_k are the symmetric M whose anti-diagonal sums
are zero, a 6-dimensional space. Write phi_u(M) = u^T M u. If U has r independent u u^T and its
span contains every T_k, then span{phi_u} has dimension r - 9 (the r forms u u^T span T plus
r - 9 more dimensions, which is all phi sees). The search enumerates the subspaces V of the
6-dimensional phi-space spanned by r - 9 of the phi_u, collect every u with phi_u in V (the four
evaluation vectors at 0, infinity, 1 and -1 have phi_u = 0 and lie in every V), and keep V when
those u u^T have rank r. Then solve c_k = sum gamma_{k,u} P_u exactly and report the formulas
whose gamma are integers, sorted by the number of nonzero gamma (additions).

Usage: karatsuba5_search.py <rank> [--two]   (--two also allows entries +-2)
"""
import itertools
import math
import os
import sys
from fractions import Fraction

N = 5
PAIRS = [(i, j) for i in range(N) for j in range(i, N)]  # 15 coordinates of S


def sym(u):
    # u u^T as the vector of its entries (i <= j).
    return [u[i] * u[j] for (i, j) in PAIRS]


def target(k):
    # c_k as a symmetric form: entry (i, j), i <= j, is the coefficient of a_i b_j + a_j b_i
    # over 2 for i < j, so with the (i <= j) entry convention it is 1 for i + j = k.
    return [1 if i + j == k else 0 for (i, j) in PAIRS]


def dual_basis():
    # Symmetric M with anti-diagonal sums zero, as vectors over PAIRS with the pairing
    # <M, X> = sum_{i<=j} w_ij M_ij X_ij, w = 1 on the diagonal and 2 off it (u^T M u).
    # Solve sum_{i+j=k} w_ij M_ij = 0 for each k: a basis of the solution space.
    rows = [[(1 if i == j else 2) if i + j == k else 0 for (i, j) in PAIRS] for k in range(2 * N - 1)]
    return nullspace(rows, len(PAIRS))


def nullspace(rows, n):
    m = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        basis.append(v)
    return basis


def rank(vectors):
    m = [[Fraction(x) for x in v] for v in vectors]
    r = 0
    if not m:
        return 0
    for c in range(len(m[0])):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(r + 1, len(m)):
            if m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r


def solve(cols, rhs):
    # cols: list of r vectors (length 15), rhs: vector; exact solution x with sum x_i cols_i = rhs.
    n = len(cols)
    m = [[Fraction(cols[j][i]) for j in range(n)] + [Fraction(rhs[i])] for i in range(len(rhs))]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            return None
        m[r], m[p] = m[p], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    if any(m[i][n] != 0 for i in range(r, len(m))):
        return None
    return [m[i][n] for i in range(n)]


CAP = 20000
G = None


def set_globals(g):
    global G
    G = g


def phi_int_of(nz, phi):
    import numpy as np
    den = 1
    for u in nz:
        for x in phi[u]:
            den = den * x.denominator // math.gcd(den, x.denominator)
    return np.array([[int(x * den) for x in phi[u]] for u in nz], dtype=object)


def hnf_rows(vectors):
    """Row-style Hermite normal form (echelon, integer) of the lattice the vectors span."""
    rows = [list(v) for v in vectors if any(v)]
    out = []
    col = 0
    ncol = len(rows[0]) if rows else 0
    while rows and col < ncol:
        nz = [r for r in rows if r[col] != 0]
        if not nz:
            col += 1
            continue
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            piv = nz[0]
            for r in nz[1:]:
                q = r[col] // piv[col]
                for c in range(ncol):
                    r[c] -= q * piv[c]
            nz = [r for r in nz if r[col] != 0]
            rows = [r for r in rows if any(r)]
        piv = nz[0]
        out.append(piv)
        rows = [r for r in rows if r is not piv and any(r)]
        col += 1
    return out


def in_lattice(basis_hnf, target):
    """Whether the integer vector lies in the lattice of an echelon integer basis."""
    t = list(target)
    for row in basis_hnf:
        c = next(i for i, x in enumerate(row) if x != 0)
        if t[c] % row[c] != 0:
            return False
        q = t[c] // row[c]
        t = [a - q * b for a, b in zip(t, row)]
    return not any(t)


def best_basis(U):
    """The best basis of span{u u^T : u in U} among r-subsets of U: integral gamma first, then the
    smallest max |gamma|, then the fewest nonzero gamma. Returns (formula or None, capped)."""
    r, targets = G["r"], G["targets"]
    best = None
    for tried, sub in enumerate(itertools.combinations(U, r)):
        if tried >= CAP:
            return best, True
        cols = [sym(u) for u in sub]
        gam = [solve(cols, t) for t in targets]
        if any(g is None for g in gam):
            continue  # dependent, or the targets are not in this span
        integral = all(x.denominator == 1 for g in gam for x in g)
        nnz = sum(1 for g in gam for x in g if x != 0)
        maxc = max(abs(x) for g in gam for x in g)
        f = (not integral, maxc, nnz, sub, gam)
        if best is None or f[:3] < best[:3]:
            best = f
    return best, False


def search_from(first):
    import numpy as np
    nz, zero, phi, phi_int, k, r = G["nz"], G["zero"], G["phi"], G["phi_int"], G["k"], G["r"]
    found, capped, seen = [], 0, set()
    for rest in itertools.combinations(range(first + 1, len(nz)), k - 1):
        basis = (first,) + rest
        perp = nullspace([phi[nz[i]] for i in basis], 6)
        if len(perp) != 6 - k:
            continue  # the chosen phi are dependent
        pl = 1
        for q in perp:
            for x in q:
                pl = pl * x.denominator // math.gcd(pl, x.denominator)
        perp_int = np.array([[int(x * pl) for x in q] for q in perp], dtype=object).T
        hit = np.nonzero(np.all(phi_int.dot(perp_int) == 0, axis=1))[0]
        if hit[0] < first:
            continue  # each V is enumerated only from bases that start at its smallest member
        members = tuple(nz[i] for i in hit)
        if members in seen:
            continue
        seen.add(members)
        U = zero + list(members)
        if rank([sym(u) for u in U]) < r:
            continue
        # An integral formula needs every target in the integer lattice of the u u^T; when one is
        # not, no basis drawn from U is integral, so only the best fractional one is kept.
        lat = hnf_rows([sym(u) for u in U])
        if not all(in_lattice(lat, t) for t in G["targets"]):
            continue
        f, cap = best_basis(U)
        capped += cap
        if f is not None:
            found.append(f)
    return found, capped


def main():
    r_target = int(sys.argv[1])
    vals = [-2, -1, 0, 1, 2] if "--two" in sys.argv else [-1, 0, 1]
    cands = []
    for u in itertools.product(vals, repeat=N):
        if all(x == 0 for x in u):
            continue
        first = next(x for x in u if x != 0)
        if first < 0:
            continue  # u and -u give the same product
        cands.append(u)
    D = dual_basis()
    assert len(D) == 6
    w = [1 if i == j else 2 for (i, j) in PAIRS]
    phi = {u: [sum(wi * di * si for wi, di, si in zip(w, d, sym(u))) for d in D] for u in cands}
    zero = [u for u in cands if all(x == 0 for x in phi[u])]
    nz = [u for u in cands if u not in zero]
    k = r_target - 9
    print(f"candidates {len(cands)}, phi = 0: {zero}, subspace dimension {k}", flush=True)
    g = dict(nz=nz, zero=zero, phi=phi, phi_int=phi_int_of(nz, phi), k=k, r=r_target,
             targets=[target(c) for c in range(2 * N - 1)])
    import multiprocessing as mp
    set_globals(g)
    with mp.Pool(int(os.environ.get("K5_PROCS", "14")), initializer=set_globals, initargs=(g,)) as pool:
        parts = pool.map(search_from, range(len(nz) - k + 1))
    found = [f for part in parts for f in part[0]]
    capped = sum(part[1] for part in parts)
    print(f"{capped} subspaces hit the cap of {CAP} subsets", flush=True)
    found.sort(key=lambda f: (f[0], f[1], f[2]))
    print(f"{len(found)} formulas with {r_target} products")
    for nonint, maxc, nnz, sub, gam in found[:10]:
        print(f"integral={not nonint} max|gamma|={maxc} nonzero gamma={nnz}")
        for u in sub:
            print("  P", u)
        for c, g in enumerate(gam):
            print(f"  c{c} =", " + ".join(f"({x})P{j}" for j, x in enumerate(g) if x != 0))


if __name__ == "__main__":
    main()
