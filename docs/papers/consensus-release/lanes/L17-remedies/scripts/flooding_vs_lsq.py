"""Attack 2 (least squares over opened members' decryption errors) against
shared-randomness multi-recipient encryption, with and without per-recipient
flooding noise.

Opened member j (secret known) learns, as an exact integer, the hint
    h_j = <e_j, r> - <s_j, e_u> + y_j          (one equation per ring coefficient)
where (r, e_u) is the sender's shared randomness and y_j the per-recipient noise.
We hand the attacker the exact hint (generous: real schemes add compression
error, which only helps the defender), then solve least squares for (r, e_u).

Profiles:
  mlkem768      k=3, d=256, CBD eta=2 secrets/noise, y ~ CBD(2)  (our broken scheme)
  mlkem768-max  same, but y Gaussian with the largest std that keeps
                6*std_total < q/4 = 832 (q = 3329)
  mmcipher128   m=n=4, d=256, ternary keys, r,e_u ~ D_{sigma0=15.9},
                y ~ D_{sigma1=368459} (Table 3 of eprint 2025/1000; width
                sigma -> std sigma/sqrt(2 pi))

Run: python3 -I flooding_vs_lsq.py PROFILE N_OPEN [SEED]
"""
import sys
import numpy as np

D = 256


def negacyclic(a):
    m = np.empty((D, D), dtype=np.float64)
    for i in range(D):
        col = np.roll(a, i).astype(np.float64)
        col[:i] *= -1
        m[:, i] = col
    return m


def cbd(rng, shape, eta=2):
    b = rng.integers(0, 2, size=shape + (2 * eta,))
    return b[..., :eta].sum(-1) - b[..., eta:].sum(-1)


def profile(name, rng):
    if name.startswith("mlkem768"):
        k = 3
        key = lambda: (cbd(rng, (k, D)), cbd(rng, (k, D)))
        sender = lambda: (cbd(rng, (k, D)), cbd(rng, (k, D)))
        if name == "mlkem768":
            noise = lambda: cbd(rng, (D,)).astype(np.float64)
            noise_std = 1.0
        else:
            # std of <e,r> - <s,e_u> with CBD(2) everywhere: sqrt(2*k*D)*1*1 = 39.2
            sig_sig = np.sqrt(2 * k * D)
            noise_std = float(np.sqrt((832 / 6) ** 2 - sig_sig ** 2))
            noise = lambda: rng.normal(0, noise_std, D)
        return k, k, key, sender, noise, noise_std, 1.0
    if name == "mmcipher128":
        m = n = 4
        s0 = 15.9 / np.sqrt(2 * np.pi)
        s1 = 368459 / np.sqrt(2 * np.pi)
        key = lambda: (rng.integers(-1, 2, (m, D)), rng.integers(-1, 2, (n, D)))  # (e, s)
        sender = lambda: (np.rint(rng.normal(0, s0, (m, D))).astype(np.int64),
                          np.rint(rng.normal(0, s0, (n, D))).astype(np.int64))
        noise = lambda: rng.normal(0, s1, D)
        return m, n, key, sender, noise, s1, s0
    raise SystemExit("unknown profile")


def main():
    name, n_open = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = np.random.default_rng(seed)
    m, n, key, sender, noise, noise_std, sec_std = profile(name, rng)
    r, eu = sender()
    truth = np.concatenate([r.reshape(-1), eu.reshape(-1)]).astype(np.float64)
    dim = (m + n) * D
    xtx = np.zeros((dim, dim))
    xty = np.zeros(dim)
    for _ in range(n_open):
        e, s = key()
        X = np.hstack([negacyclic(e[i]) for i in range(m)] + [-negacyclic(s[i]) for i in range(n)])
        h = X @ truth + noise()
        xtx += X.T @ X
        xty += X.T @ h
    w = np.linalg.solve(xtx, xty)
    err = w - truth
    ok = int((np.rint(w[: m * D]) == truth[: m * D]).sum())
    print(f"{name}: opened={n_open} unknowns={dim} eqs={n_open * D} "
          f"noise_std={noise_std:.1f} secret_std={sec_std:.2f} "
          f"lsq_err_std={err.std():.2f} r_coeffs_exact={ok}/{m * D}")


if __name__ == "__main__":
    main()
