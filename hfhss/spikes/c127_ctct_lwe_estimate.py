#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Core-SVP estimate for the C_127^(7) ct x ct scheme (`crates/dark-pouw/src/c127_ctct_lora.rs`).

RLWE in Z[X, W] / (X^n + 1, O_W), O_W = C_127^(7), dimension N = 18 n, with the distributions the Rust
code samples: secret uniform ternary (sigma_s^2 = 2/3), noise CBD(1) (sigma_e^2 = 1/2). The largest modulus
any key or ciphertext uses is Q P = q_0 q_1 P (the key-switching keys). Each `a` ring element yields N
samples; the attacker may use any number up to `--cap` (default 4 N). Primal uSVP and dual attacks are the
ones in `compact_mlwe_lwe_estimate.py`, with the sigmas replaced.

Usage: python3 spikes/c127_ctct_lwe_estimate.py [--n 512 256]
"""

import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compact_mlwe_lwe_estimate as est  # noqa: E402

RNS_PRIMES = [18_014_398_506_876_929, 18_014_398_492_311_553, 18_014_398_489_710_593]  # q_0, q_1, P
N_SECURE = 512  # must equal `c127_ctct_lora::N_SECURE`


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="*", default=[N_SECURE, N_SECURE // 2])
    ap.add_argument("--cap", type=int, default=0, help="samples (default 4 N)")
    args = ap.parse_args()
    est.SIGMA_S = math.sqrt(2 / 3)
    est.SIGMA_E = math.sqrt(1 / 2)
    q = math.prod(RNS_PRIMES)
    print(f"Q P = {q} (log2 = {math.log2(q):.2f}), sigma_s = {est.SIGMA_S:.4f}, sigma_e = {est.SIGMA_E:.4f}")
    for n in args.n:
        dim = 18 * n
        cap = args.cap or 4 * dim
        p = est.primal_usvp(dim, q, cap)
        d = est.dual(dim, q, cap)
        cl = min(p["classical"], d["classical"])
        qu = min(p["quantum"], d["quantum"])
        verdict = "PASS" if cl >= 128 else "FAIL"
        print(f"n = {n} (N = {dim}): primal beta = {p['beta']} ({p['classical']:.1f} b), dual beta = {d['beta']} "
              f"({d['classical']:.1f} b) -> classical {cl:.1f} b, quantum {qu:.1f} b: {verdict}")
        if n == N_SECURE:
            assert cl >= 128, f"N_SECURE = {n} is below 128-bit classical core-SVP ({cl:.1f} b)"


if __name__ == "__main__":
    main()
