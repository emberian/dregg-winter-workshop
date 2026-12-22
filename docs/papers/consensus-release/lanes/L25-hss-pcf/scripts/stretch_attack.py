#!/usr/bin/env python3
"""Linear stretching of the square-root-bit inputs, and the linear-algebra attack on it.

Setting (toy sizes, real modulus q = 3329):
  seeds  s in F_q^k            (in the protocol: Shamir-shared, opened never)
  x = A s  in F_q^m            (local linear stretch, A public)
  y = x*x                      (opened, as in pqtr-mpc)
  sigma = x / sqrt(y)          (the sign bits, in {+1,-1})
  secret key coefficients  c_j = (sigma_{4j}+sigma_{4j+1}-sigma_{4j+2}-sigma_{4j+3})/2   (CBD_2)
  public key  t = M s_kem + e_kem   with (s_kem, e_kem) the two halves of c, M public.

Everything the adversary sees is (A, y, M, t).  Because CBD and t are LINEAR in sigma,
t = G sigma with G public, and sigma = D A s with D = diag(1/sqrt(y)) public.
So t = (G D A) s is `nk` linear equations in k unknowns.  If k <= nk the seed falls out.

Run: python3 stretch_attack.py
"""
import random

Q = 3329
random.seed(7)


def inv(a):
    return pow(a, Q - 2, Q)


def sqrt_canon(y):
    # canonical root: the one in [1, (Q-1)/2]
    for r in range(1, (Q + 1) // 2):
        if r * r % Q == y:
            return r
    raise ValueError


SQ = {}
for r in range(1, (Q + 1) // 2):
    SQ[r * r % Q] = r


def solve(Mx, b):
    """Solve Mx z = b over F_Q. Return (rank, one solution or None, n_free)."""
    rows, cols = len(Mx), len(Mx[0])
    A = [Mx[i][:] + [b[i]] for i in range(rows)]
    piv = []
    r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = inv(A[r][c])
        A[r] = [v * iv % Q for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(v - f * w) % Q for v, w in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == rows:
            break
    for i in range(r, rows):
        if A[i][cols]:
            return r, None, cols - r
    z = [0] * cols
    for i, c in enumerate(piv):
        z[c] = A[i][cols]
    return r, z, cols - r


def experiment(nk, k):
    """nk = number of public-key coefficients (768 in ML-KEM-768); m = 8*nk sign bits."""
    m = 8 * nk
    while True:
        s = [random.randrange(Q) for _ in range(k)]
        A = [[random.randrange(Q) for _ in range(k)] for _ in range(m)]
        x = [sum(a * b for a, b in zip(row, s)) % Q for row in A]
        if all(x):
            break
    y = [v * v % Q for v in x]
    r = [SQ[v] for v in y]
    sigma = [xv * inv(rv) % Q for xv, rv in zip(x, r)]
    assert all(v in (1, Q - 1) for v in sigma)
    half = inv(2)
    c = [(sigma[4 * j] + sigma[4 * j + 1] - sigma[4 * j + 2] - sigma[4 * j + 3]) * half % Q for j in range(2 * nk)]
    small = [v if v <= 2 else v - Q for v in c]
    assert all(-2 <= v <= 2 for v in small)
    M = [[random.randrange(Q) for _ in range(nk)] for _ in range(nk)]
    skem, ekem = c[:nk], c[nk:]
    t = [(sum(a * b for a, b in zip(M[i], skem)) + ekem[i]) % Q for i in range(nk)]

    # adversary: build G D A  (nk x k) from public data only
    # c_j as a row vector over the seed: (row_{4j}/r + row_{4j+1}/r - row_{4j+2}/r - row_{4j+3}/r)/2
    DA = [[a * inv(r[i]) % Q for a in A[i]] for i in range(m)]
    crow = []
    for j in range(2 * nk):
        crow.append([(DA[4 * j][l] + DA[4 * j + 1][l] - DA[4 * j + 2][l] - DA[4 * j + 3][l]) * half % Q for l in range(k)])
    GDA = []
    for i in range(nk):
        row = [(sum(M[i][u] * crow[u][l] for u in range(nk)) + crow[nk + i][l]) % Q for l in range(k)]
        GDA.append(row)
    rank, z, free = solve(GDA, t)
    recovered = z == s
    return rank, free, recovered


print("nk = public-key coefficients, k = seed dimension, m = 8 nk sign bits")
for nk, k in [(12, 6), (12, 12), (12, 13), (12, 24), (16, 16), (16, 32)]:
    rank, free, rec = experiment(nk, k)
    print(f"nk={nk:>3} k={k:>3} m={8*nk:>4}: rank={rank:>3} free dims={free:>3}  seed recovered by linear algebra: {rec}")
print("With k <= nk the public key alone determines the seed, hence every sign bit and the secret key.")
print("With k > nk, k - nk dimensions stay free; what is left is a binary-error LWE instance of that dimension.")
