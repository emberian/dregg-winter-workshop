#!/usr/bin/env python3
"""Per-key cost arithmetic for L14 candidate designs (model, not measurement).

Units: "elements" are field elements; GF(3329) = 12 bits, GF(3329^2) = 24 bits (needed once
n + l > 3328). All counts are network-wide unless labelled per validator. Every constant below
is an assumption of this model; see the report for where each comes from.

Run: python3 -I cost_beyond_n2.py
"""
import math

Q = 3329
BITS_PER_KEY = 6400          # 4 CBD bits x 1536 coeffs + 256 z bits
IN_PER_KEY = 1536 + 32       # s,e coefficients + 32 z bytes after local CBD / byte packing
STORE_PER_KEY = 768 + 32     # s-hat + z
TPUB_PER_KEY = 768           # t-hat
ACTIVE = 2.0                 # active-with-abort overhead factor (TurboPack/GSZ20-type claim, not measured)
ROUNDS = 12                  # rounds per batch (L9 estimate)
HDR = 32                     # bytes of per-link per-round overhead (AEAD tag + framing), assumption
DK_BYTES = 2400

def field_bits(n, l):
    return 12 if n + l <= Q - 1 else 24

def him_cost(n, t, count):
    """HIM extraction: each run, every party deals one sharing to n-1 others, yields n-t outputs."""
    runs = math.ceil(count / (n - t))
    return runs * n * (n - 1)

def design_A(n, K, regime="abort", eps=None):
    """All-validator packed honest-majority MPC, king returns one evaluation per party (H1)."""
    if regime == "abort":           # chain threshold f, security with abort + player elimination
        t = (n - 1) // 3
        l = (n - 2 * t + 1) // 2     # 2D+1 <= n with D = t + l - 1
    else:                            # guaranteed output: honest-only reconstruct of degree 2D
        t = math.floor((1 / 3 - eps) * n)
        l = (n - 3 * t + 1) // 2     # 2D+1 <= n - t
    l = max(l, 1)
    bits = field_bits(n, l)
    ls = min(l, STORE_PER_KEY)       # per-key storage packing (one key per stored sharing)
    Nx = math.ceil(BITS_PER_KEY * K / l)
    Nin = math.ceil(IN_PER_KEY * K / l)
    Nst = K * math.ceil(STORE_PER_KEY / ls)
    Nt = math.ceil(TPUB_PER_KEY * K / l)
    el = 0
    el += him_cost(n, t, Nx)                 # random x
    el += him_cost(n, t, Nx)                 # zero-slot degree-2D masks
    el += Nx * (n - 1) * (1 + 2)             # gather squares at king, return (U,C) evals (pqtr active.rs style)
    el += him_cost(n, t, Nin)                # transform input masks
    el += him_cost(n, t, Nst + Nt)           # transform output masks
    el += Nin * (n - 1) + (Nst + Nt) * (n - 1)   # open masked inputs at king, return output evals
    el += Nt * (n - 1)                       # gather t-hat at kings
    el += 2 * 11 * n * (n - 1)               # per-batch all-to-all extension-field ek check (GF(q^11))
    el *= ACTIVE
    payload_B = el * bits / 8
    links_B = ROUNDS * n * (n - 1) * HDR     # per-batch per-link overhead
    per_val_gen = (payload_B + links_B) / n / K
    rel_sent = math.ceil(STORE_PER_KEY / ls) * bits / 8
    rel_leader_recv = n * rel_sent
    return dict(design="A", n=n, K=K, regime=regime, t=t, l=l, bits=bits,
                gen_total_per_key=(payload_B + links_B) / K, gen_per_val=per_val_gen,
                gen_payload_per_val=payload_B / n / K, link_overhead_per_val=links_B / n / K,
                rel_sent=rel_sent, rel_leader_recv=rel_leader_recv, rel_recv_all=DK_BYTES)

def binom_tail(c, p, k):
    """P[Bin(c,p) >= k]"""
    lp, lq = math.log(p), math.log1p(-p)
    s = 0.0
    for i in range(k, c + 1):
        s += math.exp(math.lgamma(c + 1) - math.lgamma(i + 1) - math.lgamma(c - i + 1) + i * lp + (c - i) * lq)
    return s

def committee_size(rho, tau, sec=40):
    c = 10
    while binom_tail(c, rho, math.floor(tau * c) + 1) > 2.0 ** -sec:
        c += 1
    return c

def design_B(n, K, rho=1/3, tau=0.45, sec=40):
    """Committee of c (sampled by stake) generates with design-A machinery at threshold tau*c
    (abort regime: 2D+1 <= c), then reshares s-hat||z to all n at privacy f by double sharings."""
    c = committee_size(rho, tau, sec)
    tc = math.floor(tau * c)
    lc = max((c - 2 * tc + 1) // 2, 1)
    bitsc = field_bits(c, lc)
    Nx = math.ceil(BITS_PER_KEY * K / lc)
    Nin = math.ceil(IN_PER_KEY * K / lc)
    Nst = K * math.ceil(STORE_PER_KEY / min(lc, STORE_PER_KEY))
    Nt = math.ceil(TPUB_PER_KEY * K / lc)
    el = 2 * him_cost(c, tc, Nx) + Nx * (c - 1) * 3 + him_cost(c, tc, Nin) + him_cost(c, tc, Nst + Nt) \
        + (Nin + Nst + Nt) * (c - 1) + Nt * (c - 1) + 22 * c * (c - 1)
    el *= ACTIVE
    comm_B = el * bitsc / 8 + ROUNDS * c * (c - 1) * HDR
    # reshare: all n deal double sharings ([r] to n at degree f+ln-1, [r] to committee); HIM over n dealers
    f = (n - 1) // 3
    ln = max(min((n - 2 * f + 1) // 2, STORE_PER_KEY), 1)
    bitsn = field_bits(n, ln)
    Nr = K * math.ceil(STORE_PER_KEY / ln)
    # each double sharing: dealer sends n-1 + c elements; HIM over n dealers yields n-f outputs per run
    runs = math.ceil(Nr / (n - f))
    rs_el = runs * n * ((n - 1) + c) + Nr * (c - 1)        # + committee opens s - r at a king
    rs_el *= ACTIVE
    rs_B = rs_el * bitsn / 8 + 3 * n * (n - 1) * HDR
    per_member = comm_B / c / K          # while serving on a committee
    per_val_avg = (comm_B + rs_B) / n / K
    return dict(design="B", n=n, K=K, c=c, tau=tau, lc=lc, ln=ln, committee_per_member=per_member,
                reshare_per_val=rs_B / n / K, gen_per_val_avg=per_val_avg,
                gen_total_per_key=(comm_B + rs_B) / K,
                p_committee_fail=binom_tail(c, rho, tc + 1))

def design_L9_unpacked(n, K):
    t = (n - 1) // 3
    bits = field_bits(n, 1)
    el = 2 * him_cost(n, t, BITS_PER_KEY * K) + BITS_PER_KEY * K * 2 * (n - 1) + 768 * K * 2 * (n - 1)
    el *= ACTIVE
    B = el * bits / 8 + ROUNDS * n * (n - 1) * HDR
    return dict(design="L9-unpacked", n=n, K=K, gen_per_val=B / n / K, gen_total_per_key=B / K,
                rel_sent=STORE_PER_KEY * bits / 8, rel_recv_allvotes=n * STORE_PER_KEY * bits / 8)

def fmt(x):
    if x >= 1e9: return f"{x/1e9:.2f} GB"
    if x >= 1e6: return f"{x/1e6:.2f} MB"
    if x >= 1e3: return f"{x/1e3:.2f} kB"
    return f"{x:.1f} B"

if __name__ == "__main__":
    print("== Design A: all-validator packed MPC (H1 king evaluations), per key ==")
    print("regime  n      K     t     l     bits | per-val gen (payload + link hdr) | total/key | release sent | leader recv")
    for regime, eps in (("abort", None), ("god", 1/12)):
        for n in (100, 2000, 10000):
            for K in (1, 100, 7200):
                r = design_A(n, K, regime, eps)
                print(f"{regime:5s} {n:6d} {K:5d} {r['t']:5d} {r['l']:5d} {r['bits']:3d}  | {fmt(r['gen_per_val']):>10s} "
                      f"({fmt(r['gen_payload_per_val'])} + {fmt(r['link_overhead_per_val'])}) | {fmt(r['gen_total_per_key']):>9s} | "
                      f"{fmt(r['rel_sent']):>8s} | {fmt(r['rel_leader_recv'])}")
    print()
    print("== Design B: sampled committee generates, reshares to all n (static/anonymous committee) ==")
    for tau in (0.45, 0.40):
        c = committee_size(1/3, tau)
        print(f"tau={tau}: committee size for 2^-40 failure at rho=1/3: c={c}")
    for n in (100, 2000, 10000):
        for K in (100, 7200):
            r = design_B(n, K)
            if r["c"] >= n:
                print(f"n={n:6d} K={K:5d}: committee c={r['c']} >= n, design B degenerates to A")
                continue
            print(f"n={n:6d} K={K:5d} c={r['c']} lc={r['lc']} ln={r['ln']} | per member while serving {fmt(r['committee_per_member'])}"
                  f" | reshare per val {fmt(r['reshare_per_val'])} | avg per val {fmt(r['gen_per_val_avg'])} | total/key {fmt(r['gen_total_per_key'])}")
    print()
    print("== L9 unpacked baseline (same model) ==")
    for n in (100, 2000, 10000):
        for K in (1, 7200):
            r = design_L9_unpacked(n, K)
            print(f"n={n:6d} K={K:5d} per val gen {fmt(r['gen_per_val'])} | total/key {fmt(r['gen_total_per_key'])} | release recv if all votes to all {fmt(r['rel_recv_allvotes'])}")

def storage_and_release():
    print()
    print("== Storage / release per key (privacy f = floor((n-1)/3), one key per stored sharing) ==")
    print("n      l_s  bits | stored per val | vote payload | leader recv (n votes) | every val recv if all votes to all | dk to all")
    for n in (100, 2000, 10000):
        f = (n - 1) // 3
        l = max((n - 2 * f + 1) // 2, 1)
        ls = min(l, STORE_PER_KEY)
        bits = field_bits(n, l)
        per = math.ceil(STORE_PER_KEY / ls) * bits / 8
        print(f"{n:6d} {ls:4d} {bits:3d}  | {fmt(per):>12s} | {fmt(per):>10s} | {fmt(n*per):>10s} | {fmt(n*per):>10s} | {fmt(DK_BYTES)}")
    print("ramp bound: per-validator share >= 800/(r - t) elements per key; with one key per sharing r - t <= 800,")
    print("so >= 1 element per validator per key and >= n elements per key in total (storage floor).")

storage_and_release()
