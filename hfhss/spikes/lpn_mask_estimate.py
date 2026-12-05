#!/usr/bin/env python3
"""Parameters of the LPN-masked delegation (`crates/dark-pouw/src/lpn_mask.rs`) over F_p, p = 2^31 - 1.

Per row, the miner sees one LPN sample h L^T + s (dimension n1, K coordinates, exactly t errors at uniform
positions with uniform non-zero values), under a public L shared by all rows.

1. Dual distinguisher (the binding constraint). For v != 0 with L^T v = 0, v . (h L^T + s) = v . s vanishes with
   probability q(m) + (1 - q(m))/p, q(m) = C(K - m, t) / C(K, t) for m = |supp(v)|, against 1/p for a uniform row.
   Words of weight n1 + 1 are free (one elimination); a random [K, K - n1] code over F_p also has lighter ones. The
   floor m* is the least weight with sum_{w < m*} C(K, w) (p - 1)^(w - 1) / p^n1 <= 2^-40 (first moment over a
   uniform L), and t is the least weight with q(m*) <= 2^-130, computed exactly with integers.
2. Information-set decoding of the [K, n1] code with t errors: CryptographicEstimators' SDFqEstimator (min over its
   algorithms, bit complexity), when the package is installed (--estimator). Recorded below as ISD_BITS.

Run: python3 spikes/lpn_mask_estimate.py [--estimator]
"""
import math
import sys

P = 2**31 - 1
N1 = 1024
DUAL_BITS = 130
FLOOR_SLACK = 40
KS = [5120, 6144, 17408]

DEPLOYED = [(5120, 1024, 913, 437), (6144, 1024, 905, 539), (17408, 1024, 864, 1681)]
# SDFqEstimator(K, n1, t, P) best bit complexity at DEPLOYED (LeeBrickell in every row), CryptographicEstimators 2.x.
ISD_BITS = {5120: 178.2, 6144: 179.7, 17408: 187.0}


def lg_choose(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def dual_floor(k, n1=N1, slack=FLOOR_SLACK):
    """Least m with log2 sum_{w < m} E_w <= -slack, E_w = C(K, w) (p - 1)^(w - 1) / p^n1, i.e. the first w whose
    running sum through w exceeds 2^-slack."""
    acc = -math.inf
    for w in range(1, k + 1):
        e = lg_choose(k, w) + (w - 1) * math.log2(P - 1) - n1 * math.log2(P)
        nxt = e if acc == -math.inf else max(acc, e) + math.log2(1 + 2 ** (-abs(acc - e)))
        if nxt > -slack:
            return w
        acc = nxt
    return k


def miss_ok(k, m, t, bits=DUAL_BITS):
    """C(K - m, t) * 2^bits <= C(K, t), i.e. prod_{i < m} (K - t - i) * 2^bits <= prod_{i < m} (K - i)."""
    return math.prod(k - t - i for i in range(m)) * 2**bits <= math.prod(k - i for i in range(m))


def least_t(k, m):
    t = 1
    while not miss_ok(k, m, t):
        t += 1
    return t


def main():
    got = []
    for k in KS:
        m = dual_floor(k)
        t = least_t(k, m)
        got.append((k, N1, m, t))
        lg = sum(math.log2((k - t - i) / (k - i)) for i in range(m))
        lg_free = sum(math.log2((k - t - i) / (k - i)) for i in range(N1 + 1))
        print(f"K={k} n1={N1} floor m*={m} t={t} log2 q(m*)={lg:.2f} log2 q(n1+1)={lg_free:.2f} (n1+t)/K={(N1 + t) / k:.3f}")
    assert got == DEPLOYED, f"recomputed {got} != DEPLOYED {DEPLOYED}"
    if "--estimator" in sys.argv:
        from cryptographic_estimators.SDFqEstimator import SDFqEstimator
        for k, n1, _, t in DEPLOYED:
            r = SDFqEstimator(k, n1, t, P, bit_complexities=True).estimate()
            best = min((v["estimate"]["time"], a) for a, v in r.items() if v["estimate"].get("time") is not None)
            print(f"K={k} n1={n1} t={t} ISD {best[0]:.1f} bits ({best[1]}); recorded {ISD_BITS[k]}")
            assert abs(best[0] - ISD_BITS[k]) < 0.05


if __name__ == "__main__":
    main()
