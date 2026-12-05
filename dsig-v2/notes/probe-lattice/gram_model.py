# Proof bytes of the LaBRADOR part of an opening (notes/compress.md) when the last R folds skip the
# gadget decomposition. Norm of the tail: worst-case l_inf ('linf', the only bound the verifiers of
# labrador.rs / lab.rs check today) or exact l2 ('l2': the final z is sent and its l2 norm computed
# over the integers; each intermediate tail round adds a 256-coordinate JL projection).
#
# The commitments sent for round r's input blocks are checked against round r's fold output z_r, so
# their rank is the one that binds ||z_r|| (at least 12, the decomposed rounds' rank). `slack`
# multiplies the norm Module-SIS must bind in the tail rounds, standing in for the knowledge
# extractor's loss there, which nobody has computed. Root-Hermite criterion of params.rs / ../compress/ring_params.py.
# The shipped rows must reproduce ../compress/size_model.py (166.8 and 144.9 KiB).
from math import ceil, log2, sqrt, log
Q, D128 = 61.0, 1.0045
RINGS = {
    # D: degree; arity a; lanes; in_inf: log2 of the digit bound; growth: log2 of the worst-case
    # l_inf fold factor; l2g: measured honest l2 growth (fold_growth.py); n0: LaBRADOR witness
    # (rings) of a 2^20-bit opening in each design (size_model.py); bits: shipped final width.
    "X^64+1": dict(D=64, bytes=488, a=4, lanes=3, in_inf=12, growth=log2(4369), l2g=7.15, n0=6444, bits=26),
    "Phi_71": dict(D=70, bytes=534, a=3, lanes=1, in_inf=14, growth=log2(18633), l2g=7.34, n0=2425, bits=30),
}
JL_BYTES = 256 * 48 / 8

def min_rank(b2, D):
    k = 1
    while 2 ** (b2 ** 2 / (4 * k * D * Q)) > D128: k += 1
    return k

def run(ring, R, mode, slack=0.0, n0=None):
    g = RINGS[ring]; D, a = g["D"], g["a"]; n0 = n0 or g["n0"]
    best = None
    for T in range(max(R, 1), 14):
        nn = n0; inf_b = g["in_inf"]; rms_b = g["in_inf"] - log2(sqrt(3))
        ranks, sent = [], 0.0
        for r in range(T):
            bw = ceil(nn / a)
            tail = r >= T - R
            inf_b += g["growth"] if (mode != 'l2' or not tail) else 0
            rms_b += g["l2g"]
            if mode == 'l2' and tail:
                beta = rms_b + 0.5 * log2(D * bw) + 0.1   # margin over the honest mean norm
            else:
                beta = inf_b + 0.5 * log2(D * bw)
            k = max(12, min_rank(beta + (slack if tail else 0.0), D)); ranks.append(k)
            sent += (a * k + g["lanes"] * (2 * a - 2)) * g["bytes"]
            if r == T - 1: break
            if tail:
                nn = bw
                if mode == 'l2': sent += JL_BYTES
            else:
                nn, inf_b, rms_b = 2 * bw, g["in_inf"], g["in_inf"] - log2(sqrt(3))
        if R == 0: bits = g["bits"]
        elif mode == 'l2': bits = ceil(rms_b + log2(sqrt(2 * log(D * bw))) + 1)
        else: bits = ceil(inf_b + 1.0)
        tot = sent + bw * D * bits / 8
        if best is None or tot < best[0]:
            delta = 2 ** (beta ** 2 / (4 * ranks[-1] * D * Q))
            best = (tot, T, ranks, bw, bits, beta, delta)
    return best

def fixed_rounds(ring, T, n0=None):
    """The shipped protocol (decompose every round, rank 12) at exactly T rounds, final z packed at
    its honest width: the shape bench_lab_rings measures (lab.rs stops at STOP_WIDTH 128)."""
    g = RINGS[ring]; D, a = g["D"], g["a"]; nn = n0 or g["n0"]; sent = 0.0
    rms_b = g["in_inf"] - log2(sqrt(3))
    for r in range(T):
        bw = ceil(nn / a); sent += (a * 12 + g["lanes"] * (2 * a - 2)) * g["bytes"]
        if r == T - 1: break
        nn = 2 * bw
    bits = ceil(rms_b + g["l2g"] + log2(sqrt(2 * log(D * bw))) + 1)
    return sent + bw * D * bits / 8

if __name__ == "__main__":
    # Against bench_lab_rings (measured KiB): X^64+1 6444 rings 4 rounds 160.5, 2425 rings 2 rounds
    # 115.2; Phi_71 2425 rings 6 rounds 146.2, 6444 rings 8 rounds 192.9.
    for ring, n0, T, meas in [("X^64+1", 6444, 4, 160.5), ("X^64+1", 2425, 2, 115.2),
                              ("Phi_71", 2425, 6, 146.2), ("Phi_71", 6444, 8, 192.9)]:
        print(f"check {ring} {n0} rings, {T} rounds: model {fixed_rounds(ring, T, n0)/1024:.1f} KiB, measured {meas}")
    for ring in RINGS:
        print(f"== {ring}, LaBRADOR witness {RINGS[ring]['n0']} rings ==")
        # R = 0: final words priced at the widest bound (size_model.py). R = 1: the shipped protocol
        # with the final z packed at its actual width, which is what the code sends
        # (labrador.rs final_width; bench_lab_rings measures 160.5 KiB for X^64+1): the baseline.
        for R, mode in [(0, 'shipped'), (1, 'l2'), (2, 'linf'), (2, 'l2'), (3, 'l2'), (4, 'l2')]:
            for s in ([0.0] if R <= 1 else [0.0, 4.0, 8.0]):
                t, T, ks, bw, bits, beta, dl = run(ring, R, mode, s)
                print(f"R={R} {mode:7s} slack 2^{s:<2.0f} rounds {T} ranks {ks} final {bw:4d} x {bits} bits, "
                      f"log2 beta2 {beta:4.1f}, delta {dl:.4f} -> {t/1024:6.1f} KiB")
