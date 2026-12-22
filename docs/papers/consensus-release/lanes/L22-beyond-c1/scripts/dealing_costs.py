#!/usr/bin/env python3 -I
"""L22: per-validator per-slot Prep (perturbation dealing) traffic for C1 and variants.

Formula for the as-built accounting is transcribed from crates/pqtr-c1/src/dkg.rs ll. 716-724:
  per dealer: 2*(32 + l*16 + z_poly) + n*(bytes_01 + bytes_3)
  bytes_01 = ((2*kd + l)*q_bits)/8 + merkle_path,  bytes_3 = ((kd + l)*q_bits)/8 + merkle_path
  z_poly   = l * shamir_degree * q_bits / 8          (l = v3s_projections = 64)
The bench reports total/n as "per validator". A broadcast is READ by every validator, so the
received-bytes figure must count the two broadcast proofs once per validator per dealer.
Run: python3 -I dealing_costs.py
"""
from math import ceil, log2, comb, sqrt

L_PROJ = 64

def per_dealing(n, t, kd, q_bits, blocks01=2, blocks3=1, compress_bcast=False, seeds=False):
    """returns (p2p bytes received by one validator from one dealer [average], broadcast bytes of one dealer)."""
    path = 32 * ceil(log2(n))
    nproofs = (1 if blocks01 else 0) + (1 if blocks3 else 0)
    b01 = ((blocks01 * kd + L_PROJ) * q_bits + 7) // 8 + path if blocks01 else 0
    b3 = ((blocks3 * kd + L_PROJ) * q_bits + 7) // 8 + path if blocks3 else 0
    p2p = b01 + b3
    if seeds:  # t-1 recipients derive their share from a pairwise seed; only n-t+1 get explicit shares
        p2p = p2p * (n - t + 1) / n
    if compress_bcast:
        # one random-linear-combination polynomial over a ~128-bit extension (2 field elements per coefficient)
        zpoly = (t - 1) * 2 * ((q_bits + 7) // 8)
    else:
        zpoly = (L_PROJ * (t - 1) * q_bits + 7) // 8
    bcast = nproofs * (32 + L_PROJ * 16 + zpoly)
    return p2p, bcast

def show(label, n, t, kd, q_bits, dealers_per_slot, **kw):
    p2p, bc = per_dealing(n, t, kd, q_bits, **kw)
    rec_p2p = dealers_per_slot * p2p
    rec_bc = dealers_per_slot * bc
    bench_style = dealers_per_slot * (p2p + bc / n)
    print("%-58s dealings/slot %7.2f | p2p %9.1f KiB + bcast %9.1f KiB = %9.1f KiB/validator/slot  (bench-style total/n: %9.1f KiB)" %
          (label, dealers_per_slot, rec_p2p / 1024, rec_bc / 1024, (rec_p2p + rec_bc) / 1024, bench_style / 1024))
    return rec_p2p + rec_bc

def anytrust(n, f, c):
    """log2 Pr[all c sampled dealers are corrupt], sampling without replacement."""
    if c > f:
        return float("-inf")
    return log2(comb(f, c)) - log2(comb(n, c))

if __name__ == "__main__":
    print("== any-trust dealer sampling: log2 Pr[no honest dealer among c] ==")
    for n, f in ((100, 33), (2000, 666)):
        for c in (16, 24, 32, 34, 48, 64, 81, 96, 128):
            print("  n=%d f=%d c=%3d : 2^%.1f" % (n, f, c, anytrust(n, f, c)))
    for (n, t, f, kd, qb, name) in ((100, 67, 33, 2048, 53, "K8"), (100, 67, 33, 2560, 61, "K10"), (2000, 1334, 666, 2560, 62, "K10N")):
        print("== n=%d t=%d %s (kd=%d, q=%d bits) ==" % (n, t, name, kd, qb))
        base = show("A  as built: f+1 dealers, full P_z broadcast", n, t, kd, qb, f + 1)
        show("B  + compressed broadcast (1 combined polynomial)", n, t, kd, qb, f + 1, compress_bcast=True)
        show("C  + seed-derived shares for t-1 recipients", n, t, kd, qb, f + 1, compress_bcast=True, seeds=True)
        if n >= 1000:
            show("D  any-trust sample of 64 dealers (B+C)", n, t, kd, qb, 64, compress_bcast=True, seeds=True)
            show("D' any-trust sample of 96 dealers (B+C)", n, t, kd, qb, 96, compress_bcast=True, seeds=True)
        # extraction: all n deal once per batch, L outputs
        for frac, lab in ((1 / 6.0, "L=n/6"), (1 / 3.0, "L=n/3")):
            Lout = max(1, int(n * frac))
            show("E  batched extraction, all n deal, %s (B+C)" % lab, n, t, kd, qb, n / Lout, compress_bcast=True, seeds=True)
        show("F  E(L=n/3) + C1' shares (only p1 shared)", n, t, kd, qb, n / max(1, n // 3), compress_bcast=True, seeds=True, blocks01=1, blocks3=0)
        print("   C1-Fork2 (K=2) doubles every row above.")
    print("== improved-parameter variants (kd=2048, q=49 bits: Q=2^30) ==")
    for (n, t, f) in ((100, 67, 33), (2000, 1334, 666)):
        show("n=%d E (L=n/3), q=49b kd=2048" % n, n, t, 2048, 49, n / (n // 3), compress_bcast=True, seeds=True)
        show("n=%d F (C1', L=n/3), q=49b kd=2048" % n, n, t, 2048, 49, n / (n // 3), compress_bcast=True, seeds=True, blocks01=1, blocks3=0)
    print("== DKG (one-off per master key): per-validator received, shares only ==")
    for (n, t, f, k, d, qb, name) in ((100, 67, 33, 8, 256, 53, "K8 module"), (100, 67, 33, 1, 2048, 53, "rank-1 d=2048"),
                                      (2000, 1334, 666, 10, 256, 62, "K10N module"), (2000, 1334, 666, 1, 2048, 62, "rank-1 d=2048")):
        share = 2 * k * k * d * qb / 8
        for dealers, lab in ((n, "all n dealers"), (f + 1, "f+1 dealers"), (min(n, 96), "96 any-trust dealers")):
            print("  %-14s n=%4d %-22s: %9.1f MiB/validator" % (name, n, lab, dealers * share / 2 ** 20))
