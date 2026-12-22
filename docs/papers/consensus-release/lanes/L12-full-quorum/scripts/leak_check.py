#!/usr/bin/env python3
"""Does publishing T_j = A*s_j + e_j for every validator j leak the key (s, e)?

Toy linear-algebra test over GF(3329): secret dimension m (stands for 768), n validators, degree d.
Unknowns: all coefficients of the sharing polynomials S(x), E(x) in F^m[x].
For a coalition C we build the linear system "everything the coalition sees" and ask:
does the view determine (s, e) = (S(0), E(0)) beyond the public relation t = A s + e?

  leak dimension = m - dim{ (s) values consistent with the view }   (e is then fixed by t = A s + e)
  0   -> the view is consistent with EVERY s (perfectly simulatable from t)
  m   -> s is determined by linear algebra alone

Variants:
  V1  s and e both shared with independent uniform polynomials of degree d
  V2  s shared with degree d, e shared with degree de < d   (e.g. e left at the generation degree f)
  V3  T_j = A*s_j with no error share at all
Also prints whether T_j is BINDING for the share s_j (it is not: A is square and invertible).
"""
import random, sys

Q = 3329


def rank(rows, ncols):
    rows = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % Q), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        iv = pow(rows[rk][c], -1, Q)
        rows[rk] = [x * iv % Q for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % Q:
                fct = rows[i][c]
                rows[i] = [(x - fct * y) % Q for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows):
            break
    return rk


def view_rows(m, n, d, de, coalition, A, with_e=True):
    """Rows of the linear map (unknown coefficients) -> (view). Unknown vector layout:
    S coefficients k=0..d (m each), then E coefficients k=0..de (m each)."""
    nS, nE = (d + 1) * m, ((de + 1) * m if with_e else 0)
    N = nS + nE
    rows = []
    for j in range(1, n + 1):                      # public T_j = A S(j) + E(j)
        for i in range(m):
            row = [0] * N
            for k in range(d + 1):
                pw = pow(j, k, Q)
                for l in range(m):
                    row[k * m + l] = A[i][l] * pw % Q
            if with_e:
                for k in range(de + 1):
                    row[nS + k * m + i] = pow(j, k, Q)
            rows.append(row)
    for j in coalition:                            # coalition's own shares S(j), E(j)
        for i in range(m):
            row = [0] * N
            for k in range(d + 1):
                row[k * m + i] = pow(j, k, Q)
            rows.append(row)
            if with_e:
                row = [0] * N
                for k in range(de + 1):
                    row[nS + k * m + i] = pow(j, k, Q)
                rows.append(row)
    return rows, N


def leak_dim(m, n, d, de, c, A, with_e=True):
    rows, N = view_rows(m, n, d, de, list(range(1, c + 1)), A, with_e)
    r_view = rank(rows, N)
    # add "s is known" (m unit rows on the constant coefficients of S)
    extra = []
    for i in range(m):
        row = [0] * N
        row[i] = 1
        extra.append(row)
    r_both = rank(rows + extra, N)
    free_s = r_both - r_view          # dimensions of s NOT determined by the view
    return m - free_s


if __name__ == "__main__":
    random.seed(7)
    m = 3
    A = [[random.randrange(Q) for _ in range(m)] for _ in range(m)]
    print("toy: m =", m, "(stands for 768); leak = number of dimensions of s fixed by the view (0 = nothing, m = all)")
    for n, f in ((7, 2), (10, 3), (13, 4)):
        d = 2 * f
        print(f"\nn={n} f={f} d=2f={d}")
        for c in range(0, d + 2):
            v1 = leak_dim(m, n, d, d, c, A)
            v2 = leak_dim(m, n, d, f, c, A)
            v3 = leak_dim(m, n, d, 0, c, A, with_e=False)
            print(f"  coalition {c:2d}:  V1 (e shared at degree d) leak {v1}   V2 (e shared at degree f) leak {v2}   V3 (no e) leak {v3}")
    # Binding: for square invertible A, T = A s_j + e_j opens to ANY s' with e' = T - A s'.
    # With short-e openings required: e' = e_j - w, s' = s_j + A^{-1} w for any short w also opens.
    print("\nbinding: T_j = A s_j + e_j has q^m openings (s', T_j - A s'); requiring a SHORT e' still leaves one opening per short w,")
    print("         s' = s_j + A^{-1} w, because A is square and invertible. So T_j does not bind the share in any variant.")
