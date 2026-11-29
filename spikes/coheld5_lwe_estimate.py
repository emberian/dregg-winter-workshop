#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Core-SVP estimate for the pair-derived Q5 keys of `dark_pouw::coheld5` (Mode B of the 3-process Bonsai layer).

The sampler (`coheld5::fp`): custodian p's key share is S_p = T(p,next) + T(p,prev), every T a ternary matrix with
the per-share law of `keygen_3custodian` (+-1 w.p. 1/6 each), and the noise of p's body share is
e(p,next) + e(p,prev), every component with the law of `sample_noise` (+-1 w.p. 1/8 each). So the key S is a sum
of six key components and the ciphertext noise a sum of six noise components. Views:

  * outsider (the miner, or anyone with the ciphertext only): 6 key and 6 noise components,
    sigma_s^2 = 2, sigma_e^2 = 3/2;
  * one corrupt custodian: it knows four of the six of each, and faces T(i,j) + T(j,i) and e(i,j) + e(j,i):
    2 and 2 components, the same law as the semi-honest one-corrupt view;
  * two corrupt custodians: they know every component (key secrecy is honest-majority).

Body shares are masked by zero-sum pair pads (`coheld5::fp::body_mask`), so no custodian sees a per-owner sample
with fewer noise components than the ciphertext. The distributions and every attack are those of
`compact_mlwe_lwe_estimate.py`; this script only picks the component counts.

The outsider view's probability-ordered hybrid is not enumerated (a 13-point secret law); its bound comes from a
reduction to the one-corrupt view, stated in `main`.

Usage: python3 spikes/coheld5_lwe_estimate.py [--cap M]
"""

import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compact_mlwe_lwe_estimate as est  # noqa: E402

D_LWE5 = 2048


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, default=est.SAMPLE_CAP_DEFAULT, help="sample cap m (rows per key)")
    args = ap.parse_args()
    n, q, cap = D_LWE5, est.Q5, args.cap
    print(f"q = Q5 = {q} (log2 q = {math.log2(q):.3f}), d_LWE = {n}, sample cap m = {cap}")

    # One corrupt custodian: 2 key and 2 noise components, every attack including the probability-ordered hybrid.
    one = est.estimate(n, q, cap, 2)
    print(f"one-corrupt  comps 2  s_s^2 {one['sigma_s'] ** 2:.3f}  s_e^2 {one['sigma_e'] ** 2:.3f}  P(0) {one['pmf'][0]:.3f} | "
          f"primal {one['primal']['classical']:.1f}  dual {one['dual']['classical']:.1f}  hybrid {one['hybrid']['bits']:.1f} | "
          f"min {one['classical']:.1f} b classical, {one['quantum']:.1f} b quantum")

    # Outsider: 6 key and 6 noise components. Primal and dual run directly. The probability-ordered hybrid enumerates
    # composition classes of the 13-point secret law, which is infeasible at this support, so it is not run. Its bound
    # comes from a reduction instead: adding A S_k + E_k for fresh samples of the four components a corrupt custodian
    # knows maps a one-corrupt instance to an outsider instance with exactly the outsider distribution, so any outsider
    # attack is a one-corrupt attack and the outsider view is at least as hard as the one-corrupt view.
    pmf, ss, se = est.view(6)
    assert abs(ss ** 2 - 2.0) < 1e-12 and abs(se ** 2 - 1.5) < 1e-12
    p = est.primal_usvp(n, q, cap, ss, se)
    d = est.dual(n, q, cap, ss, se)
    cl = min(p["classical"], d["classical"])
    qu = min(p["quantum"], d["quantum"])
    print(f"outsider     comps 6  s_s^2 {ss ** 2:.3f}  s_e^2 {se ** 2:.3f}  P(0) {pmf[0]:.3f} | "
          f"primal {p['classical']:.1f}  dual {d['classical']:.1f}  hybrid not run | "
          f"primal/dual min {cl:.1f} b classical, {qu:.1f} b quantum; by reduction >= {one['classical']:.1f} / {one['quantum']:.1f}")
    print(f"\nsecurity of the Q5 path: min over views = one-corrupt, {one['classical']:.1f} b classical, {one['quantum']:.1f} b quantum")
    assert round(one["classical"], 1) == 139.7 and round(one["quantum"], 1) == 125.9, "one-corrupt view moved"


if __name__ == "__main__":
    main()
