# Proof bytes of the LaBRADOR part (X^64+1 over p61, arity 4, 3 lanes, notes/compress.md) when the
# last R folds skip the gadget decomposition. Norm of the tail: worst-case l_inf ('linf', what the
# crate's verifier can enforce today) or exact l2 ('l2', Gram / JL). Every commitment folded into the
# final check A z = T_z must be at the rank that binds the final norm; decomposed rounds stay rank 12.
# Root-Hermite criterion of params.rs / notes/compress/ring_params.py. The shipped row must
# reproduce the 166.8 KiB of notes/compress/size_model.py.
from math import ceil, log2, sqrt, log
import sys
Q, D, A, LANES, D128 = 61.0, 64, 4, 3, 1.0045
RING = D * 61 / 8
def min_rank(b2):
    k = 1
    while 2 ** (b2 ** 2 / (4 * k * D * Q)) > D128: k += 1
    return k
G_INF, G_L2 = log2(4369), 7.15          # per fold, log2 (honest l2 growth measured by fold_growth.py)
JL_BYTES = 256 * 48 / 8                 # one 256-coordinate projection at 48 bits, per tail round but the last
def run(n0, R, mode, slack=0.0):
    best = None
    for T in range(max(R, 1), 12):
        nn, w = n0, []
        inf_b, rms_b = 12.0, 12.0 - log2(sqrt(3))
        for r in range(T):
            bw = ceil(nn / A); w.append(bw)
            inf_b += G_INF if (mode == 'linf' or r < T - R) else 0
            rms_b += G_L2
            if r == T - 1: break
            if r >= T - R: nn = bw
            else: nn, inf_b, rms_b = 2 * bw, 12.0, 12.0 - log2(sqrt(3))
        if mode == 'l2' and R:
            bits = ceil(rms_b + log2(sqrt(2 * log(D * bw))) + 1)
            beta = rms_b + 0.5 * log2(D * bw)
        else:
            bits = 26 if R == 0 else ceil(inf_b + 1.0)
            beta = inf_b + 0.5 * log2(D * bw)
        k = max(12, min_rank(beta + slack))
        tail_commits = A * min(R, T)          # blocks committed before each tail fold
        head_commits = A * T - tail_commits   # the 4 initial ones are blocks of round 0
        sent = (head_commits * 12 + tail_commits * k) * RING + LANES * (2 * A - 2) * T * RING
        if mode == 'l2': sent += JL_BYTES * max(R - 1, 0)
        tot = sent + bw * D * bits / 8
        if best is None or tot < best[0]: best = (tot, T, k, bw, bits, beta)
    return best
for n0 in [6444, 2425]:
    print(f"== LaBRADOR witness {n0} rings ==")
    for R, mode in [(0, 'shipped'), (2, 'linf'), (3, 'linf'), (2, 'l2'), (3, 'l2'), (4, 'l2')]:
        for s in ([0.0] if R == 0 else [0.0, 8.0]):
            t, T, k, bw, bits, beta = run(n0, R, mode, s)
            print(f"R={R} {mode:7s} extraction slack 2^{s:<3.0f} rounds {T} tail rank {k:2d} final {bw:4d} rings x {bits} bits, log2 beta2 {beta:4.1f} -> {t/1024:6.1f} KiB")
