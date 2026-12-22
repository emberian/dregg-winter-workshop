#!/usr/bin/env python3 -I
"""L22: numerics for the 'public-coin Gaussian extraction' idea.

n dealers each deal one short Gaussian x_j (width sigma). A public matrix M in Z^{L x n} with small
entries, fixed AFTER the dealers' commitments are final, defines L outputs y = M x.
For the honest column set H (|H| >= n - f), y = M_H x_H + (known adversarial offset).
M_H x_H is Gaussian with covariance sigma^2 M_H M_H^T, which dominates (s_min(M_H) sigma)^2 I.
So each output carries a fresh spherical honest Gaussian of width s_min(M_H)*sigma, jointly
independent across the L outputs, plus an independent remainder.  This script measures
  (a) s_min(M_H) for a FIXED honest set (static corruption, M public-coin after commitment);
  (b) a greedy adversarial choice of the corrupt set AFTER seeing M (adaptive / grinding proxy);
  (c) the total/honest norm ratio that enters the modulus;
for entries uniform in {-1,+1} and in {-2..2}.
Run: python3 -I extraction_smin.py
"""
import numpy as np

rng = np.random.default_rng(20261221)

def smin(A):
    return np.linalg.svd(A, compute_uv=False)[-1]

def greedy_worst(M, f, rounds=3):
    """Greedy adversary: repeatedly remove the column with largest weight on the current
    smallest left-singular direction; a few restarts. Returns the smallest s_min found."""
    n = M.shape[1]
    best = np.inf
    for r in range(rounds):
        keep = np.ones(n, dtype=bool)
        removed = 0
        while removed < f:
            U, S, _ = np.linalg.svd(M[:, keep], full_matrices=False)
            u = U[:, -1]
            w = (u @ M) ** 2
            w[~keep] = -1
            if r > 0:
                w = w * (1 + 0.3 * rng.random(n))
            step = max(1, (f - removed) // 8)
            idx = np.argsort(w)[-step:]
            keep[idx] = False
            removed += step
        best = min(best, smin(M[:, keep]))
    return best

def run(n, f, Ls, alphabet, trials):
    H = n - f
    print("n=%d f=%d |H|=%d entries in %s" % (n, f, H, alphabet))
    lo, hi = alphabet
    for L in Ls:
        fixed, adv = [], []
        for _ in range(trials):
            M = rng.integers(lo, hi + 1, size=(L, n)).astype(float)
            if (lo, hi) == (-1, 1):
                M[M == 0] = 1.0  # +-1
            fixed.append(smin(M[:, :H]))
            adv.append(greedy_worst(M, f, rounds=2))
        ent = np.sqrt(np.mean(M ** 2))
        fixed = np.array(fixed) / ent; adv = np.array(adv) / ent
        # total norm of an output row (per unit sigma): honest sqrt(H), adversarial slack gamma=8 in quadrature
        tot_h = np.sqrt(n); tot_a = np.sqrt(H + f * 64.0)
        print("  L=%4d (n/L=%5.2f dealings/output) s_min/entry-rms: fixed-H min %.2f mean %.2f | greedy-adaptive min %.2f"
              " | ratio total/honest: all-honest %.2f, active(gamma=8) %.2f [fixed-H mean]" %
              (L, n / L, fixed.min(), fixed.mean(), adv.min(), tot_h / fixed.mean(), tot_a / fixed.mean()))

if __name__ == "__main__":
    run(100, 33, (4, 8, 16, 24, 33), (-1, 1), 40)
    run(100, 33, (8, 16, 33), (-2, 2), 40)
    run(2000, 666, (128, 333, 500, 667), (-1, 1), 3)
    print("reference: as built, one honest dealer out of f+1 -> honest width 1*sigma; total/honest all-honest sqrt(f+1) = %.1f (n=100), %.1f (n=2000); active collinear 1+f*8 = %d, %d"
          % (np.sqrt(34), np.sqrt(667), 1 + 33 * 8, 1 + 666 * 8))
