#!/usr/bin/env python3
"""Passive correctness check of the 2f-private squaring step sketched in the report (route G2), toy size.

n dealers each hold a random x_i in GF(3329). One pairwise product x_i*x_j per pair is additively shared
between i and j (this is what one OLE gives). A (n-2f) x n Vandermonde matrix M extracts n-2f = f+1 outputs
x^(k) = sum_i M[k][i] x_i. Each party publishes ONE value per output,
    w_i^(k) = M[k][i]^2 x_i^2 + sum_{j != i} 2 M[k][i] M[k][j] a_ij      (+ a zero-sum mask),
and sum_i w_i^(k) = (x^(k))^2.  So every pair runs one OLE per batch of f+1 squarings: (n-1)/(f+1) OLEs
per squaring per party.  The script checks the algebra, that the derived values are bits, and that every
(f+1) x (f+1) minor of M on honest columns is invertible (outputs are uniform given any 2f dealers' inputs).
"""
import itertools, random
Q = 3329

def det_mod(Mx):
    Mx = [r[:] for r in Mx]; n = len(Mx); d = 1
    for c in range(n):
        p = next((i for i in range(c, n) if Mx[i][c] % Q), None)
        if p is None: return 0
        if p != c: Mx[c], Mx[p] = Mx[p], Mx[c]; d = -d
        d = d * Mx[c][c] % Q; iv = pow(Mx[c][c], -1, Q)
        for i in range(c + 1, n):
            fct = Mx[i][c] * iv % Q
            Mx[i] = [(a - fct * b) % Q for a, b in zip(Mx[i], Mx[c])]
    return d % Q

def sqrt_table():
    t = {}
    for c in range(1, (Q + 1) // 2): t[c * c % Q] = c
    return t

def main(f=3, seed=5):
    rng = random.Random(seed); n = 3 * f + 1; outs = n - 2 * f
    M = [[pow(i + 1, k, Q) for i in range(n)] for k in range(outs)]
    x = [rng.randrange(1, Q) for _ in range(n)]
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            a[i][j] = rng.randrange(Q); a[j][i] = (x[i] * x[j] - a[i][j]) % Q       # one OLE per pair
    roots = sqrt_table(); ok = True
    for k in range(outs):
        zero = [rng.randrange(Q) for _ in range(n - 1)]; zero.append(-sum(zero) % Q)   # pairwise-PRF zero sharing
        w = [(M[k][i] ** 2 * x[i] ** 2 + sum(2 * M[k][i] * M[k][j] * a[i][j] for j in range(n) if j != i) + zero[i]) % Q for i in range(n)]
        xk = sum(M[k][i] * x[i] for i in range(n)) % Q
        y = sum(w) % Q
        ok &= (y == xk * xk % Q)
        if y:
            b = (xk * pow(roots[y], -1, Q) + 1) * pow(2, -1, Q) % Q
            ok &= b in (0, 1)
    minors = all(det_mod([[M[k][c] for c in cols] for k in range(outs)]) for cols in itertools.combinations(range(n), outs))
    print(f"n={n} f={f}: {outs} squarings from {n*(n-1)//2} pairwise products ({(n-1)/outs:.2f} OLEs per squaring per party);"
          f" sums equal squares and bits are bits: {ok}; all {outs}x{outs} minors of M invertible: {minors}")

if __name__ == "__main__":
    for f in (1, 2, 3, 4): main(f)
