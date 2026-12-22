#!/usr/bin/env python3
"""Release decoding at degree D = 2f with f wrong shares and NO per-share verification.

Model: n = 3f+1 validators, each holds a Shamir share (degree D) of every one of the 768
coefficients of an ML-KEM-768-shaped secret s (CBD_2).  Public key t = A s + e mod q with a
uniform 768 x 768 matrix A (a proxy for the NTT-domain module matrix; the decoder uses only
linearity).  f validators send wrong shares.

Decoder ("syndrome space + LWE hints"):
  1. S = H * Y  (H = parity check of the RS code).  rowspace(S) = rowspace(E) =: V, rank r <= f.
  2. Any interpolation of the received shares gives s~ = s + v with v in V.
  3. So s is known modulo V: 768 - r exact linear hints.  The residue is an LWE instance of
     dimension r with 1536 - r samples; solve by LLL (PARI/GP qflll) and check KeyValid.

Usage: decode_hints.py n pattern [seed]   pattern in {full, rank1, frame, half, coords}
"""
import subprocess, sys, time, os, tempfile
import numpy as np

Q = 3329
M = 768


def inv(a):
    return pow(int(a) % Q, -1, Q)


def cbd(rng, size):
    b = rng.integers(0, 2, size=(4,) + tuple(size))
    return (b[0] + b[1] - b[2] - b[3]).astype(np.int64)


def vander(xs, k):
    V = np.ones((len(xs), k), dtype=np.int64)
    for j in range(1, k):
        V[:, j] = V[:, j - 1] * xs % Q
    return V


def lagrange_at(xs, x0):
    """weights w with sum_j w_j p(xs_j) = p(x0) for deg p < len(xs)."""
    w = []
    for j, xj in enumerate(xs):
        num, den = 1, 1
        for i, xi in enumerate(xs):
            if i != j:
                num = num * (x0 - xi) % Q
                den = den * (xj - xi) % Q
        w.append(num * inv(den) % Q)
    return np.array(w, dtype=np.int64)


def rref(Mx):
    """Reduced row echelon form mod Q. Returns (basis rows, pivot columns)."""
    A = Mx.copy() % Q
    rows, cols = A.shape
    piv = []
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        A[r] = A[r] * inv(A[r, c]) % Q
        others = np.nonzero(A[:, c])[0]
        for o in others:
            if o != r:
                A[o] = (A[o] - A[o, c] * A[r]) % Q
        piv.append(c)
        r += 1
    return A[:r], piv


def center(x):
    x = np.asarray(x) % Q
    return np.where(x > Q // 2, x - Q, x)


def gp_lll(B):
    """LLL-reduce the rows of integer matrix B with PARI/GP; return reduced rows."""
    d = B.shape[0]
    with tempfile.TemporaryDirectory() as td:
        mf = os.path.join(td, "m.gp")
        # PARI matrices are column-based: write B^T so that columns are our basis vectors.
        with open(mf, "w") as fh:
            fh.write("M=[" + ";".join(",".join(str(int(B[r, c])) for r in range(d)) for c in range(B.shape[1])) + "];\n")
            fh.write("R=M*qflll(M);\n")
            fh.write("for(j=1,matsize(R)[2],print(Vec(R[,j])));\nquit;\n")
        out = subprocess.run(["gp", "-q", "-s", "2000000000", mf], capture_output=True, text=True, timeout=3600, stdin=subprocess.DEVNULL)
    rows = []
    for line in out.stdout.strip().splitlines():
        line = line.strip()
        if line.startswith("["):
            rows.append([int(v) for v in line.strip("[]").split(",")])
    if not rows:
        raise RuntimeError("gp failed: " + out.stderr[:500])
    return np.array(rows, dtype=np.int64)


def run(n, pattern, seed=1, samples_per_dim=3.0, verbose=True, m_fixed=None):
    rng = np.random.default_rng(seed)
    f = (n - 1) // 3
    D = 2 * f
    rho = n - D - 1
    xs = np.arange(1, n + 1, dtype=np.int64)
    # --- key
    s = cbd(rng, (M,))
    e = cbd(rng, (M,))
    A = rng.integers(0, Q, size=(M, M), dtype=np.int64)
    t = (A @ (s % Q) + e) % Q
    # --- sharing
    coef = rng.integers(0, Q, size=(D + 1, M), dtype=np.int64)
    coef[0] = s % Q
    V = vander(xs, D + 1)
    C = V @ coef % Q                      # n x 768 codeword matrix
    # --- parity check
    u = np.array([inv(np.prod([(int(xj) - int(xi)) % Q for xi in xs if xi != xj] or [1], dtype=object) % Q) for xj in xs], dtype=np.int64)
    H = (vander(xs, rho).T * u) % Q       # rho x n
    assert not (H @ V % Q).any()
    # --- adversary: the last f validators are corrupt
    bad = np.arange(n - f, n)
    E = np.zeros((n, M), dtype=np.int64)
    if pattern == "full":                 # independent uniform garbage: rank f
        E[bad] = rng.integers(0, Q, size=(f, M))
    elif pattern == "rank1":              # everyone shifts along one direction
        v = rng.integers(0, Q, size=M)
        E[bad] = np.outer(rng.integers(1, Q, size=f), v) % Q
    elif pattern == "half":               # f/2 share one direction, the rest are independent
        v = rng.integers(0, Q, size=M)
        h = f // 2
        E[bad[:h]] = np.outer(rng.integers(1, Q, size=h), v) % Q
        E[bad[h:]] = rng.integers(0, Q, size=(f - h, M))
    elif pattern == "coords":             # errors confined to f coordinates of s (sparse V)
        cols = rng.choice(M, size=f, replace=False)
        E[np.ix_(bad, cols)] = rng.integers(0, Q, size=(f, f))
    elif pattern == "frame":
        # Delta(x) = x * Z_H1(x) * g(x), deg <= 2f, vanishing at 0 and on f+1 honest points H1.
        # Corrupt parties send S + Delta * W for a random (f-1) x 768 matrix of directions:
        # S + Delta*W is a second degree-2f codeword family with the SAME secret agreeing with 2f+1 shares.
        H1 = xs[: f + 1]
        zh = np.array([np.prod([(int(x) - int(h)) % Q for h in H1], dtype=object) % Q for x in xs], dtype=np.int64)
        k = f - 1                         # deg(x * Z_H1 * g) <= 2f  =>  deg g <= f-2  => f-1 coefficients
        G = vander(xs, k)                 # monomials x^0..x^{k-1}
        W = rng.integers(0, Q, size=(k, M))
        Delta = (xs[:, None] * zh[:, None] % Q) * G % Q   # n x k
        Efull = Delta @ W % Q
        assert not Efull[: f + 1].any()
        E[bad] = Efull[bad]
        alt = (C + Efull) % Q             # alternative codeword, same constant term
        Y_ = (C + E) % Q
        agree_true = int(((Y_ == C).all(axis=1)).sum())
        agree_alt = int(((Y_ == alt).all(axis=1)).sum())
        assert not (H @ alt % Q).any()
        if verbose:
            print(f"  frame: true polynomial agrees with {agree_true} shares, alternative polynomial agrees with {agree_alt} shares,"
                  f" alternative constant term == s: {bool(((lagrange_at([int(x) for x in xs[:D+1]], 0) @ alt[:D+1] - s) % Q == 0).all())}")
    else:
        raise SystemExit("unknown pattern")
    Y = (C + E) % Q
    t0 = time.time()
    # --- 0. naive interpolation from the first D+1 received shares fails KeyValid?
    lam = lagrange_at([int(x) for x in xs[: D + 1]], 0)
    # use a window that contains corrupt rows: last D+1 rows
    lam_last = lagrange_at([int(x) for x in xs[n - D - 1:]], 0)
    s_tilde = lam_last @ Y[n - D - 1:] % Q
    naive_ok = np.abs(center(s_tilde)).max() <= 2
    # --- 1. syndrome row space
    S = H @ Y % Q
    B, piv = rref(S)
    r = len(piv)
    # --- 2. s = c + x B with x = s[piv] small
    c = (s_tilde - (s_tilde[piv] @ B)) % Q
    assert not c[piv].any()
    nonpiv = np.array([i for i in range(M) if i not in set(piv)])
    # LWE samples (columns): s_np = c_np + x B_np ; e = (t - A c) - x (B A^T)
    G = np.concatenate([B[:, nonpiv], (-(B @ A.T)) % Q], axis=1) % Q     # r x (1536 - r)
    target = np.concatenate([c[nonpiv], (t - A @ c) % Q]) % Q
    if r == 0:
        s_rec = center(c)
    else:
        m2 = min(G.shape[1], int(samples_per_dim * r) + 40) if m_fixed is None else m_fixed
        sel = rng.choice(G.shape[1], size=m2, replace=False)
        d = r + m2 + 1
        Bas = np.zeros((d, d), dtype=np.int64)
        Bas[:r, :r] = np.eye(r, dtype=np.int64)
        Bas[:r, r:r + m2] = G[:, sel]
        Bas[r:r + m2, r:r + m2] = Q * np.eye(m2, dtype=np.int64)
        Bas[d - 1, r:r + m2] = center(target[sel])
        Bas[d - 1, d - 1] = 1
        Bas[:r, r:r + m2] = center(Bas[:r, r:r + m2])
        t1 = time.time()
        R = gp_lll(Bas)
        t_lll = time.time() - t1
        x = None
        for row in R:
            if abs(row[-1]) == 1 and np.abs(row).max() <= 2:
                x = row[:r] * row[-1]
                break
        if x is None:
            if verbose:
                print(f"  n={n} pattern={pattern}: rank r={r}, lattice dim {d}: LLL did NOT expose the key (min row norm^2 {min(int((row*row).sum()) for row in R)})")
            return False, r, d, time.time() - t0
        s_rec = center(c + (x % Q) @ B)
    e_rec = center(t - A @ (s_rec % Q))
    valid = np.abs(s_rec).max() <= 2 and np.abs(e_rec).max() <= 2
    ok = valid and (s_rec == s).all()
    if verbose:
        dd = 0 if r == 0 else d
        print(f"  n={n} f={f} D={D} pattern={pattern}: {f} wrong shares, error rank r={r}, naive interpolation valid: {bool(naive_ok)}, LLL {0.0 if r == 0 else t_lll:.1f}s,"
              f" lattice dim {dd}, KeyValid: {bool(valid)}, recovered s == s: {bool(ok)}, total {time.time()-t0:.1f}s")
    return ok, r, (0 if r == 0 else d), time.time() - t0


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    pats = sys.argv[2].split(",") if len(sys.argv) > 2 else ["full", "rank1", "half", "coords", "frame"]
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    m_fixed = int(sys.argv[4]) if len(sys.argv) > 4 else None     # number of LWE samples put in the lattice
    for p in pats:
        run(n, p, seed, m_fixed=m_fixed)
