#!/usr/bin/env python3
"""Arithmetic for the L12 report: decoding radii at degree 2f, packing thresholds, hint-decoder lattice
sizes, and per-validator per-key costs of each route at n = 100 and n = 2000.
Every constant taken from a paper is marked with its source; everything else is my own accounting."""
from math import ceil, floor, sqrt, log, log2, pi, e, comb

Q = 3329
EL = 1.5                 # bytes per GF(3329) element (12 bits)
S_COEF, Z_BYTES = 768, 32


def radii(n, D, f):
    uniq = (n - D - 1) // 2
    # Guruswami-Sudan: list-decodes while agreement a satisfies a^2 > n*D (code dimension D+1)
    a = floor(sqrt(n * D)) + 1
    gs = n - a
    return uniq, gs


def max_degree_gs(n, f):
    # largest D with (n - f)^2 > n*D
    return ((n - f) ** 2 - 1) // n


def bkz_delta(b):
    if b < 50:   # small block sizes: Gama-Nguyen experimental constants [from memory, CLAIMED]
        table = {2: 1.0219, 20: 1.0128, 28: 1.0109, 40: 1.0100, 50: 1.0096}
        ks = sorted(table)
        lo = max(k for k in ks if k <= b); hi = min(k for k in ks if k >= b)
        if lo == hi:
            return table[lo]
        w = (b - lo) / (hi - lo)
        return table[lo] ** (1 - w) * table[hi] ** w
    return ((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * (b - 1)))


def beta_for_rank(r, sigma=1.0):
    """Primal uSVP estimate (2016 'NewHope' condition) for LWE with r-dim small secret, up to 1536 - r samples,
    q = 3329, error and secret of standard deviation 1 (CBD_2). Returns (beta, samples)."""
    best = None
    for b in list(range(2, 50, 2)) + list(range(50, 800, 5)):
        d_ = bkz_delta(b)
        ok = None
        for m in range(max(10, r // 2), 1536 - r + 1, max(1, r // 8)):
            d = r + m + 1
            lhs = sigma * sqrt(b)
            rhs = d_ ** (2 * b - d - 1) * Q ** (m / d)
            if lhs <= rhs:
                ok = m
                break
        if ok is not None:
            best = (b, ok)
            break
    return best


def him(n, t):
    return n * (n - 1) / (n - t)        # elements network-wide per random sharing (L9 model)


def gen_elements(n, t, act):
    """L9's unpacked cost model with privacy/degree t: 6400 bits (x, mask, king opening) + masked opening of t-hat."""
    rnd, opn = him(n, t), 2 * (n - 1)
    bits = 6400 * (2 * rnd + opn)
    tail = S_COEF * (rnd + opn)
    return act * (bits + tail)


if __name__ == "__main__":
    print("=== 1. release decoding at D = 2f, f wrong shares (n = 3f+1)")
    for n in (16, 100, 400, 1000, 2000):
        f = (n - 1) // 3
        D = 2 * f
        uq, gs = radii(n, D, f)
        Dgs = max_degree_gs(n, f)
        print(f"n={n:5d} f={f:4d} D=2f={D:5d}: honest shares {n-f} = D+1+{n-f-D-1}; unique radius {uq:4d}; Guruswami-Sudan radius {gs:4d}"
              f" ({gs/f:.2f} f); need f={f}.  Largest degree where GS corrects f errors: D={Dgs} ({Dgs/f:.2f} f)")

    print("\n=== 2. hint decoder: LWE dimension r <= f (rank of the error matrix); block size needed (estimate)")
    for r in (1, 5, 16, 33, 50, 66, 83, 100, 133, 166, 200, 333, 666):
        b = beta_for_rank(r)
        tag = "LLL" if b and b[0] <= 2 else ""
        print(f"rank r={r:4d} (worst case at n={3*r+1:5d}): BKZ block size ~{b[0] if b else '>800':>4} with {b[1] if b else '-'} samples {tag}"
              + (f"  quantum Core-SVP 0.265*beta = {0.265*b[0]:.0f} bits" if b and b[0] >= 50 else ""))

    print("\n=== 3. packing at release degree D = 2f (release must be live with 2f+1 honest shares)")
    for n, ells in ((100, (1, 4, 12, 17)), (2000, (1, 100, 223, 333))):
        f = (n - 1) // 3
        for ell in ells:
            D = 2 * f
            print(f"n={n:5d} ell={ell:4d}: learn-nothing <= {D-ell+1:5d}; partial leak from {D-ell+2:5d}; full key at {D+1}; "
                  f"safety breaks at {f+1}; honest majority bound {n//2 + 1}; release share {(ceil(S_COEF/ell)+ceil(Z_BYTES/ell))*EL:7.1f} B")

    print("\n=== 4. release-side cost per validator per key (bytes); 'recv' = what each validator receives when all n release")
    Kbig, Ksmall = 11 * EL, 4 * EL      # GF(3329^11) ~ 2^128.7, GF(3329^4) ~ 2^46.8
    print(f"fingerprint field: GF(3329^11) = {11*log2(Q):.1f} bits = {Kbig} B; GF(3329^4) = {4*log2(Q):.1f} bits = {Ksmall} B")
    for n in (100, 2000):
        f = (n - 1) // 3
        share = (S_COEF + Z_BYTES) * EL
        keys_day = 7200
        path_full = 32 * ceil(log2(keys_day))
        path_amort = 2 * 32
        print(f"\n n={n} f={f} (unpacked share {share:.0f} B)")
        print(f"  baseline, unverified shares:        gen +0 B          release {share:7.0f} B sent, {n*share/1e3:8.1f} kB recv")
        print(f"  route D (decode with hints):        gen +0 B          release {share:7.0f} B sent, {n*share/1e3:8.1f} kB recv; lattice rank <= {f}")
        # Route F. Generation: post psi (K) and a commitment leaf; deal one random degree-2f mask over K
        # (m sharings, HIM with n-2f outputs per n dealings ~ 3 elements per validator each, x2 for dealer checks).
        # Release: the share plus a Merkle path (amortised 2 nodes for consecutive leaves); mu and salt are not sent.
        for tag, K, hb, onchain in (("128-bit psi, 32 B hashes, Merkle root per epoch", Kbig, 32, False),
                                    ("46-bit psi, 16 B leaves posted per key", Ksmall, 16, True)):
            mask = (K / EL) * 3 * EL * 2
            for ell in ((1,) if n == 100 else (1,)) + ((12,) if n == 100 else (223,)):
                sh = (ceil(S_COEF / ell) + ceil(Z_BYTES / ell)) * EL
                gen = K + mask + (hb if onchain else 0)
                rel = sh + (0 if onchain else 2 * hb)
                print(f"  route F ({tag}), ell={ell:3d}: gen +{gen:6.1f} B sent, {n*(K + (hb if onchain else 0))/1e3:7.2f} kB recv;"
                      f" release {rel:7.1f} B sent, {n*rel/1e3:8.1f} kB recv (unverified: {n*sh/1e3:8.1f} kB)")
        for tag, K in (("46-bit", Ksmall), ("128-bit", Kbig)):
            rel = share + n * K
            print(f"  route M (pairwise MAC tags, {tag}):   gen: n-1 VOLE tags per share       release {rel:7.0f} B sent, {n*rel/1e6:8.2f} MB recv")
        # hashing inside MPC: SHAKE256 over a 1200-byte share, 136-byte rate; 38,400 AND per Keccak-f [2026/2220 Table 2 via L9]
        blocks = ceil((share + 1) / 136)
        ands = blocks * 38400
        print(f"  hash commitments computed in MPC:   {blocks} Keccak-f per share = {ands:,} AND gates per share, {n*ands:,} per key"
              f" = {n*ands/6400:,.0f} x the 6,400 squarings of key generation")
        # lattice commitment + proof of short opening per share per key
        print(f"  lattice commitment + opening proof: >= 14 kB per proof [LNP22 sec 1.1], one per share: >= {n*14/1e3:6.2f} MB recv per key")
        # per-key PQ PVSS as the dealing layer: 4432 kB per dealing at 1024 receivers [2026/813 Table], f+1 dealers, one field element each
        per_recv = 4432 / 1024
        print(f"  PQ PVSS (2026/813) as dealing layer: {per_recv:.2f} kB per receiver per dealing; one dealing = {per_recv*n/1e3:6.2f} MB;"
              f" f+1 = {f+1} dealers per shared value -> {per_recv*n*(f+1)/1e3:9.1f} MB per shared field element")

    print("\n=== 5. generation cost per validator per key (kB), L9's unpacked model with privacy degree t")
    print("    active factor: 2 = L9's estimate; 5 = CGH+18 small-field rule delta+1 with (|F|/3)^delta >= 2^40 -> delta = 4")
    delta = ceil(40 / log2(Q / 3))
    print(f"    delta for sigma=40: {delta}; for sigma=128: {ceil(128 / log2(Q / 3))}")
    for n in (100, 2000):
        f = (n - 1) // 3
        for name, t in (("G0 t=f (guaranteed output vs f)", f), ("G1 t=4f/3", 4 * f // 3), ("G1 t=(n-1)/2 (abort + elimination)", (n - 1) // 2)):
            live = n - 2 * t - 1
            for act in (2, 5):
                print(f"  n={n:5d} {name:36s} t={t:4d}: live against {max(live,0):4d} silent; x{act}: {gen_elements(n, t, act)*EL/n/1e3:7.1f} kB")
        # G2 (a): SuperPack Theorem 1: 6n + 45/eps elements per gate network-wide, |F| >= 2^kappa (16-byte elements), eps = 1/3
        eps = 1 / 3
        per_gate_total = 6 * n + 45 / eps
        print(f"  n={n:5d} G2 t=2f, SuperPack accounting (abort only): {per_gate_total/n:5.2f} elements of 16 B per gate per validator"
              f" -> {6400*per_gate_total/n*16/1e3:7.1f} kB per key (+ OLE/VOLE correlations; pairwise setup with {n-1} peers per epoch)")
        # G2 (b): this report's sketch. Per bit and validator: degree-2f dealing n(n-1)/(n-2f) / n elements, one element to the king
        # and one back, and (n-1)/(n-2f) pairwise OLEs (one per pair per batch of n-2f outputs).
        outs = n - 2 * f
        deal = (n - 1) / outs
        oles = (n - 1) / outs
        gilboa = 12 * EL          # 12 correlated OTs per OLE over GF(3329), one 12-bit correction each (silent correlated OT)
        for act in (1, 5):
            b_ = act * (deal * EL + 2 * EL + oles * gilboa)
            print(f"  n={n:5d} G2 t=2f, pairwise-OLE squaring, x{act}: {deal:4.2f} dealt elements + {oles:4.2f} OLEs per bit per validator"
                  f" -> {6400*b_/1e3:7.1f} kB per key; {6400*oles*12*act:,.0f} correlated OTs per key per validator")
    print("\n=== 6. construction A (per-validator ML-KEM keys): threshold chosen by the sender")
    for n in (100, 2000):
        f = (n - 1) // 3
        print(f"  n={n}: ciphertext {n*1088/1e3:7.1f} kB + AEAD; release 64 B seed, verified against the committed ek; t = 2f+1 = {2*f+1} with no MPC")
