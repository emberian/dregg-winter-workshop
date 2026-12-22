#!/usr/bin/env python3 -I
"""L22: a coarse parameter model for C1 and variants.

NOT the lattice estimator. Two parts:
 (1) a noise/flooding model transcribed from docs/c1/parameters.md + 2026/021 Eq. 32-35,
     calibrated against the four C1 presets (reported decryption-noise figures);
 (2) a primal-uSVP core-SVP estimate (0.292*b, GSA), used ONLY relatively:
     a variant is called "iso-secure" when its core-SVP figures are >= those this same
     script gives for the C1 preset it is compared with.
Run: python3 -I params_model.py
"""
from math import log2, sqrt, log, pi, e, ceil, floor

# ---------- core-SVP primal uSVP (GSA) ----------
def delta_bkz(b):
    return ((pi * b) ** (1.0 / b) * b / (2 * pi * e)) ** (1.0 / (2 * (b - 1)))

def primal_ok(logq, n, m, s, b):
    d = n + m + 1
    ld = log2(delta_bkz(b))
    # log2 of last-block projected length under GSA: delta^(2b-d-1) * Vol^(1/d), Vol = q^m
    lhs = log2(s) + 0.5 * log2(b)
    rhs = (2 * b - d - 1) * ld + (m * logq) / d
    return lhs <= rhs

def core_svp(logq, n, mmax, s):
    """min over m<=mmax, b of 0.292*b such that uSVP succeeds."""
    best = None
    lo, hi = 60, n + mmax
    # monotone in b for the best m; binary search on b with scan over m
    def feasible(b):
        step = max(1, mmax // 64)
        for m in range(max(1, b - n), mmax + 1, step):
            if primal_ok(logq, n, m, s, b):
                return True
        return primal_ok(logq, n, mmax, s, b)
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid + 1
    return 0.292 * lo, lo

# ---------- smoothing ----------
def eta(n, eps=2.0 ** -128):
    """eta_eps(Z^n) in 'sigma' units (rho = exp(-x^2/2sigma^2))."""
    return sqrt(log(2 * n * (1 + 1 / eps)) / pi) / sqrt(2 * pi)

def tau(kappa):
    return sqrt(2 * kappa * log(2))

# ---------- noise model ----------
def noise_log2(P):
    """log2 of tail-bounded decryption noise. P: dict with
    kd, q_bits, beta_bits, sigma_r, SP (total std of p0/p1 as it appears in z, incl. all dealers),
    SPp (total std of p3), nu_b, nu_u1, nu_u2, nu_v, kappa, c1p (True: no p3 / u2 block)."""
    kd = P["kd"]; q = 2.0 ** P["q_bits"]; beta = 2.0 ** P["beta_bits"]
    M = q / (2 * beta); sr = P["sigma_r"]; SP = P["SP"]; SPp = P.get("SPp", 0.0)
    v = 0.0
    v += kd * sr ** 2 * (SP ** 2 + beta ** 2 / 12)          # r * (z0 + c1)
    v += kd * sr ** 2 * SP ** 2                             # e0 * z1
    v += kd * (sr ** 2 + 4.0 ** P["nu_u1"] / 12) * M ** 2 / 3   # (e1 + du1) * c0
    if not P.get("c1p"):
        v += kd * (sr ** 2 + 4.0 ** P["nu_u2"] / 12) * SPp ** 2  # (e2 + du2) * p3
    v += kd * sr ** 2 * kd * (M ** 2 / 3) * 4.0 ** P["nu_b"] / 12  # r * c0 * db
    v += 4.0 ** P["nu_v"] / 12
    return 0.5 * log2(v) + log2(tau(P["kappa"]))

PRESETS = {
 # name: k, q_bits, beta_bits, s_deal, p_deal, pp_deal, sigma_r, nus, kappa, Q, dealers, active, reported noise
 "K8":   dict(k=8,  q_bits=53, beta_bits=42, s=8.0, p=2.0**37,        pp=2.0**29,      sr=1.5,  nu=(23,28,10,42), kappa=40,  Q=46, nd=34,  active=False, rep=50.64, n=100),
 "K9":   dict(k=9,  q_bits=56, beta_bits=44, s=4.0, p=1.35*2.0**39,   pp=2.0**31,      sr=1.25, nu=(24,30,10,44), kappa=128, Q=46, nd=34,  active=False, rep=53.74, n=100),
 "K10":  dict(k=10, q_bits=61, beta_bits=49, s=4.0, p=1.1*2.0**40,    pp=2.0**34,      sr=0.85, nu=(24,31,6,45),  kappa=128, Q=46, nd=34,  active=True,  rep=58.68, n=100),
 "K10N": dict(k=10, q_bits=62, beta_bits=50, s=2.0, p=1.1*2.0**36,    pp=1.25*2.0**34, sr=1.0,  nu=(24,31,3,45),  kappa=128, Q=38, nd=667, active=True,  rep=59.67, n=2000),
}
GAMMA = 8.0

def preset_noise(name):
    p = PRESETS[name]
    f = p["nd"] - 1
    if p["active"]:
        mult = 1 + f * GAMMA        # worst-case collinear: 1 honest dealer + f slack dealers (docs/c1/parameters.md 2(e))
    else:
        mult = sqrt(p["nd"])        # all-honest sum of nd dealers
    P = dict(kd=p["k"] * 256, q_bits=p["q_bits"], beta_bits=p["beta_bits"], sigma_r=p["sr"],
             SP=mult * p["p"], SPp=mult * p["pp"], nu_b=p["nu"][0], nu_u1=p["nu"][1], nu_u2=p["nu"][2],
             nu_v=p["nu"][3], kappa=p["kappa"])
    return noise_log2(P)

def sigma0(q_bits, beta_bits, d_hint, Q, s_hon, p_min, factor2=True):
    M = ceil((2.0 ** q_bits - 1) / (2 * 2.0 ** beta_bits))
    B = 2.0 ** Q * d_hint * (2 * M + 1) ** 2 / 12
    inv = (2 if factor2 else 1) * (1 / s_hon ** 2 + B / p_min ** 2)
    return 1 / sqrt(inv), M

def sizes(kd, k, q_bits, nu, c1p=False, vcoeff=256):
    nu_b, nu_u1, nu_u2, nu_v = nu
    d = kd // k
    mpk = 64 + (k * k * d * (q_bits - nu_b) + 7) // 8
    ct_bits = kd * q_bits + kd * (q_bits - nu_u1) + vcoeff * (q_bits - nu_v)
    if not c1p:
        ct_bits += kd * (q_bits - nu_u2)
    blk = (kd * q_bits + 7) // 8
    return dict(mpk=mpk, ct=(ct_bits + 7) // 8, pre=0 if c1p else blk,
                rel_full=(1 if c1p else 3) * blk if c1p else 3 * blk,
                rel_compact=(1 if c1p else 2) * blk, share_dealt=(1 if c1p else 3) * blk)

def design(label, kd, k, d_hint, Q, kappa, sigma_r, ratio_total_over_honest, s0_target=3.10,
           v3s=sqrt(2.5), c1p=False, fudge_bits=1.15, margin_bits=0.3, verbose=True):
    """Find the least q_bits s.t. the calibrated noise fits q/4.
    ratio_total_over_honest: (std of the total perturbation as it appears in z) / (std of the
    usable honest spherical part that floods). C1 as built, passive: sqrt(34)*v3s;
    C1 active worst case: (1+33*8)*v3s."""
    for q_bits in range(30, 70):
        best = None
        for beta_bits in range(q_bits - 16, q_bits - 4):
            q = 2.0 ** q_bits; beta = 2.0 ** beta_bits
            M = ceil((q - 1) / (2 * beta))
            B = 2.0 ** Q * d_hint * (2 * M + 1) ** 2 / 12
            # honest flooding width needed: 1/s0^2 = 2 (1/ss^2 + B/pm^2); take ss large enough (ss=12)
            ss = 12.0
            rem = 1 / (2 * s0_target ** 2) - 1 / ss ** 2
            if rem <= 0:
                continue
            pm = sqrt(B / rem)                      # honest spherical width of (p0~, p1)
            # p3 width: ModNTRU/NTRU smoothing 1.17 sqrt(q) eta(Z^{2kd}) (not needed in C1')
            ppm = 0.0 if c1p else 1.17 * sqrt(q) * eta(2 * kd)
            p_h = sqrt(pm ** 2 + ppm ** 2)          # honest p0 width (tilde p0 + x)
            SP = ratio_total_over_honest * p_h
            SPp = ratio_total_over_honest * ppm
            # bit drops: keep each bit-drop term a fixed fraction below the main term (same offsets as K8)
            main = sqrt(kd) * sigma_r * sqrt(2 * SP ** 2 + beta ** 2 / 12)
            nu_u1 = max(0, floor(log2(main * 2 ** -5.8 * sqrt(12) * sqrt(3) / (sqrt(kd) * M))))
            nu_u2 = 0 if c1p else max(0, floor(log2(main * 2 ** -1.45 * sqrt(12) / (sqrt(kd) * SPp))))
            nu_v = max(0, floor(log2(main * 2 ** -6.5 * sqrt(12))))
            nu_b = max(0, floor(log2(main * 2 ** -4.7 * sqrt(12) * sqrt(3) / (sigma_r * kd * M))))
            P = dict(kd=kd, q_bits=q_bits, beta_bits=beta_bits, sigma_r=sigma_r, SP=SP, SPp=SPp,
                     nu_b=nu_b, nu_u1=nu_u1, nu_u2=nu_u2, nu_v=nu_v, kappa=kappa, c1p=c1p)
            nl = noise_log2(P) + fudge_bits
            if nl <= q_bits - 2 - margin_bits:
                sz = sizes(kd, k, q_bits, (nu_b, nu_u1, nu_u2, nu_v), c1p)
                cand = (sz["ct"], beta_bits, M, pm, ppm, (nu_b, nu_u1, nu_u2, nu_v), nl, sz)
                if best is None or cand[0] < best[0]:
                    best = cand
        if best:
            ct, beta_bits, M, pm, ppm, nu, nl, sz = best
            ek_sec, _ = core_svp(q_bits, kd, kd, s0_target)
            m_ct = (2 if c1p else 3) * kd + 256
            ct_sec, _ = core_svp(q_bits, kd, m_ct, sigma_r)
            out = dict(label=label, kd=kd, k=k, q_bits=q_bits, beta_bits=beta_bits, M=M, log2_p_hon=log2(pm),
                       log2_pp=log2(ppm) if ppm else None, nu=nu, noise=nl, ek_core=ek_sec, ct_core=ct_sec, **sz)
            if verbose:
                print("%-34s kd=%4d k=%2d q=%2db beta=2^%d M=%5d p_hon=2^%.1f nu=%s | coreSVP ek %.0f ct %.0f | "
                      "mpk %6.1f KiB ct %5.1f KiB pre %5.1f rel %5.1f/%5.1f KiB" %
                      (label, kd, k, q_bits, beta_bits, M, log2(pm), nu, ek_sec, ct_sec,
                       sz["mpk"] / 1024, sz["ct"] / 1024, sz["pre"] / 1024, sz["rel_full"] / 1024, sz["rel_compact"] / 1024))
            return out
    return None

if __name__ == "__main__":
    print("== (1) calibration: model noise vs reported (bits), presets as built ==")
    for nme in PRESETS:
        p = PRESETS[nme]
        m = preset_noise(nme)
        print("  %-5s model 2^%.2f  reported 2^%.2f  diff %.2f" % (nme, m, p["rep"], p["rep"] - m))
    print("== (2) core-SVP of the presets under THIS script (relative baseline) ==")
    for nme, s0 in (("K8", 1.73), ("K9", 3.28), ("K10", 3.32), ("K10N", 3.25)):
        p = PRESETS[nme]; kd = p["k"] * 256
        ek, _ = core_svp(p["q_bits"], kd, kd, s0)
        ct, _ = core_svp(p["q_bits"], kd, 3 * kd + 256, p["sr"])
        print("  %-5s ek core-SVP %.0f   ct core-SVP %.0f" % (nme, ek, ct))
    v = sqrt(2.5)
    print("== (3) re-derivation of the as-built profiles by the model (sanity: should land near 56 / 61 / 62 bits) ==")
    design("K9-like  (passive, 34 dealers)", 2304, 9, 256, 46, 128, 1.25, sqrt(34) * v)
    design("K10-like (active collinear)", 2560, 10, 256, 46, 128, 0.85, (1 + 33 * 8) * v)
    design("K10N-like (active, 667 dealers,Q38)", 2560, 10, 256, 38, 128, 1.0, (1 + 666 * 8) * v)
    print("== (4) lever: release budget Q (strict conventions, passive dealing, module d=256) ==")
    for Q in (46, 38, 30, 24, 20):
        for kd in (2304, 2048, 1792):
            design("Q=2^%d kd=%d" % (Q, kd), kd, kd // 256, 256, Q, 128, 1.25, sqrt(34) * v)
    print("== (5) lever: extraction (total/honest ratio) under ACTIVE dealing, n=100 ==")
    # as built: (1+33*8); random-sign extraction: sqrt(67 + 33*64)/s_min with s_min in {1, 2, 4}
    for smin in (1.0, 2.0, 4.0):
        r = sqrt(67 + 33 * 64) / smin * v
        for Q in (46, 30):
            for kd in (2560, 2304, 2048):
                design("extract s_min=%.0f Q=2^%d kd=%d" % (smin, Q, kd), kd, kd // 256, 256, Q, 128, 1.0, r)
    print("== (6) lever: rank-1 ring d=2048 (hint degree 2048; mpk = one ring element) ==")
    for Q in (46, 30, 20):
        design("rank-1 d=2048 passive Q=2^%d" % Q, 2048, 1, 2048, Q, 128, 1.25, sqrt(34) * v)
        design("rank-1 d=2048 extract(s=2) Q=2^%d" % Q, 2048, 1, 2048, Q, 128, 1.0, sqrt(67 + 33 * 64) / 2 * v)
    for Q in (46, 30, 20):
        design("rank-2 d=1024 extract(s=2) Q=2^%d" % Q, 2048, 2, 1024, Q, 128, 1.0, sqrt(67 + 33 * 64) / 2 * v)
    print("== (7) C1' / GPV form (no u2 block, no p3), same flooding, strict conventions ==")
    for Q in (46, 30, 20):
        design("C1' module passive Q=2^%d" % Q, 2048, 8, 256, Q, 128, 1.25, sqrt(34) * v, c1p=True)
        design("C1' rank-1 extract(s=2) Q=2^%d" % Q, 2048, 1, 2048, Q, 128, 1.0, sqrt(67 + 33 * 64) / 2 * v, c1p=True)
    print("== (8) n=2000 active: as built vs any-trust 64 dealers vs extraction ==")
    design("n2000 as built (667 dealers) Q38", 2560, 10, 256, 38, 128, 1.0, (1 + 666 * 8) * v)
    design("n2000 any-trust 64 dealers  Q38", 2560, 10, 256, 38, 128, 1.0, (1 + 63 * 8) * v)
    design("n2000 any-trust 64 dealers  Q46", 2560, 10, 256, 46, 128, 1.0, (1 + 63 * 8) * v)
    for kd in (2560, 2304, 2048):
        design("n2000 extract s_min=6 Q46 kd=%d" % kd, kd, kd // 256, 256, 46, 128, 1.0, sqrt(1334 + 666 * 64) / 6 * v)
        design("n2000 extract s_min=6 Q30 kd=%d" % kd, kd, kd // 256, 256, 30, 128, 1.0, sqrt(1334 + 666 * 64) / 6 * v)
