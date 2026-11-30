#!/usr/bin/env python3
"""Parameters of the LPN-masked delegation (`crates/dark-pouw/src/lpn_mask.rs`) over F_p, p = 2^31 - 1.

Per row, the miner sees one LPN sample h L^T + s (dimension n1, K coordinates, exactly t errors at uniform
positions with uniform non-zero values), under a public L shared by all rows.

1. Dual distinguisher (the binding constraint). Any n1 + 1 columns of L^T carry a v != 0 with L^T v = 0; then
   v . (h L^T + s) = 0 iff s misses supp(v), probability C(K - n1 - 1, t) / C(K, t), against 1/p for a uniform
   row. t is the least weight with that probability <= 2^-130, computed here exactly with integers.
2. Information-set decoding of the [K, n1] code with t errors: CryptographicEstimators' SDFqEstimator
   (min over its algorithms, bit complexity), if the package is installed. Recorded below as ISD_BITS.

Run: python3 spikes/lpn_mask_estimate.py [--estimator]
"""
import math
import sys

P = 2**31 - 1
N1 = 1024
DUAL_BITS = 130
KS = [5120, 6144, 17408]

DEPLOYED = [(5120, 1024, 387), (6144, 1024, 473), (17408, 1024, 1422)]
# SDFqEstimator(K, n1, t, P) best bit complexity at DEPLOYED (LeeBrickell in every row), CryptographicEstimators 2.x.
ISD_BITS = {5120: 160.7, 6144: 160.8, 17408: 162.4}


def dual_ok(k, n1, t, bits):
    """C(K - n1 - 1, t) * 2^bits <= C(K, t), i.e. prod_{i <= n1} (K - t - i) * 2^bits <= prod_{i <= n1} (K - i)."""
    num = math.prod(k - t - i for i in range(n1 + 1))
    den = math.prod(k - i for i in range(n1 + 1))
    return num * 2**bits <= den


def least_t(k, n1=N1, bits=DUAL_BITS):
    t = 1
    while not dual_ok(k, n1, t, bits):
        t += 1
    return t


def main():
    got = [(k, N1, least_t(k)) for k in KS]
    for k, n1, t in got:
        ratio = (n1 + t) / k
        lg = sum(math.log2((k - t - i) / (k - i)) for i in range(n1 + 1))
        print(f"K={k} n1={n1} t={t} dual_log2={lg:.2f} correction (n1+t)/K={ratio:.3f}")
    assert got == DEPLOYED, f"recomputed {got} != DEPLOYED {DEPLOYED}"
    if "--estimator" in sys.argv:
        from cryptographic_estimators.SDFqEstimator import SDFqEstimator
        for k, n1, t in DEPLOYED:
            r = SDFqEstimator(k, n1, t, P, bit_complexities=True).estimate()
            best = min((v["estimate"]["time"], a) for a, v in r.items() if v["estimate"].get("time") is not None)
            print(f"K={k} n1={n1} t={t} ISD {best[0]:.1f} bits ({best[1]})")


if __name__ == "__main__":
    main()
