"""Rogue keys against shared-randomness encryption WITH mmCipher-128 flooding
(q = 2^25 - 2^12 + 1, r ~ D_{15.9}, y ~ D_{368459}, d = 256, m = 4), and no
key-well-formedness proof. Each rogue key is an arbitrary b_i in R_q^4 with
coefficients in [-Bc, Bc]; the attacker receives v_i = <b_i, r> + y_i + floor(q/2)*mu_i
(mu_i the sender's random key bits) and solves least squares for r after
removing the floor(q/2)*mu_i term by reducing into (-q/4, q/4].
Run: python3 -I rogue_vs_flooding.py N_KEYS BC [SEED]"""
import sys
import numpy as np

D, M = 256, 4
Q = 2**25 - 2**12 + 1
HALF = Q // 2


def negacyclic(a):
    m = np.empty((D, D), dtype=np.float64)
    for i in range(D):
        col = np.roll(a, i).astype(np.float64)
        col[:i] *= -1
        m[:, i] = col
    return m


def main():
    n_keys, bc = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    s0, s1 = 15.9 / np.sqrt(2 * np.pi), 368459 / np.sqrt(2 * np.pi)
    r = np.rint(rng.normal(0, s0, M * D)).astype(np.int64)
    rows, rhs, wraps = [], [], 0
    for _ in range(n_keys):
        b = rng.integers(-bc, bc + 1, (M, D))
        X = np.hstack([negacyclic(b[i]) for i in range(M)])
        mu = rng.integers(0, 2, D)
        y = np.rint(rng.normal(0, s1, D)).astype(np.int64)
        v = np.mod(X.astype(np.int64) @ r + y + HALF * mu, Q)
        # attacker: strip the HALF*mu ambiguity by centring v mod HALF into (-HALF/2, HALF/2]
        w = np.mod(v, HALF)
        w = np.where(w > HALF // 2, w - HALF, w)
        sig = X.astype(np.int64) @ r + y
        wraps += int((np.abs(sig) > HALF // 2).sum())
        rows.append(X)
        rhs.append(w.astype(np.float64))
    X = np.vstack(rows)
    h = np.concatenate(rhs)
    sol, *_ = np.linalg.lstsq(X, h, rcond=None)
    ok = int((np.rint(sol) == r).sum())
    print(f"rogue keys={n_keys} coeff_bound={bc} eqs={len(h)} unknowns={M * D} "
          f"wrapped_eqs={wraps} r_coeffs_exact={ok}/{M * D} err_std={np.std(sol - r):.4f}")


if __name__ == "__main__":
    main()
