#!/usr/bin/env python3
"""Arithmetic for negatives-revisited (model, not measurement). Run: python3 -I model.py
Constants marked GUESS are not from any source."""
import math

def lbinom_tail_ge(c, p, k):
    """log2 P[Bin(c,p) >= k]"""
    if k <= 0: return 0.0
    lp, lq = math.log(p), math.log1p(-p)
    terms = [math.lgamma(c+1)-math.lgamma(i+1)-math.lgamma(c-i+1)+i*lp+(c-i)*lq for i in range(k, c+1)]
    m = max(terms)
    return (m + math.log(sum(math.exp(t-m) for t in terms)))/math.log(2)

def fmt(x):
    for u, s in ((1e12,"TB"),(1e9,"GB"),(1e6,"MB"),(1e3,"kB")):
        if x >= u: return f"{x/u:.2f} {s}"
    return f"{x:.0f} B"

print("== 1. Any-trust committee size: all c sampled members corrupt, static corrupt fraction phi ==")
for phi in (1/3, 1/2, 2/3):
    row = []
    for sec in (40, 64, 128):
        c = math.ceil(sec / -math.log2(phi))
        row.append(f"2^-{sec}: c={c}")
    print(f"phi={phi:.3f}: " + ", ".join(row))

print()
print("== 2. Holder committee (linear ops only: store + release), sampled, static ==")
print("privacy bound p: P[#corrupt > p] <= 2^-sec at phi_priv; reconstruction r: P[#honest < r] <= 2^-sec at phi_live;")
print("ramp width ell = r - p; stored elements per holder per key = ceil(800/ell)")
def holder(c, phi_priv, phi_live, sec=40):
    p = next(k for k in range(c+1) if lbinom_tail_ge(c, phi_priv, k+1) <= -sec)
    # honest >= r  <=> corrupt <= c - r ; need P[corrupt >= c-r+1] <= 2^-sec at phi_live
    cmax = next(k for k in range(c+1) if lbinom_tail_ge(c, phi_live, k+1) <= -sec)
    r = c - cmax
    return p, r
for phi_priv, phi_live in ((1/3,1/3),(0.45,1/3),(0.5,1/3),(0.5,0.25)):
    for c in (200, 400, 600, 800, 1200, 2000):
        p, r = holder(c, phi_priv, phi_live)
        ell = r - p
        if ell >= 1:
            print(f"phi_priv={phi_priv:.2f} phi_live={phi_live:.2f} c={c:5d}: p={p} r={r} ell={ell} elems/holder={math.ceil(800/ell)}")
        else:
            print(f"phi_priv={phi_priv:.2f} phi_live={phi_live:.2f} c={c:5d}: p={p} r={r} -> no ramp (r<=p)")

print()
print("== 3. X5 crossover: flat design A (L14 model, abort regime) vs sparse variants ==")
Q=3329; BITS=6400; INK=1568; STORE=800; TPUB=768; ACTIVE=2.0; ROUNDS=12; HDR=32
def fbits(n,l): return 12 if n+l <= Q-1 else 24
def him(n,t,count): return math.ceil(count/(n-t))*n*(n-1)
def design_A(n,K):
    t=(n-1)//3; l=max((n-2*t+1)//2,1); bits=fbits(n,l); ls=min(l,STORE)
    Nx=math.ceil(BITS*K/l); Nin=math.ceil(INK*K/l); Nst=K*math.ceil(STORE/ls); Nt=math.ceil(TPUB*K/l)
    deal = 2*him(n,t,Nx)+him(n,t,Nin)+him(n,t,Nst+Nt)
    king = Nx*(n-1)*3 + (Nin+Nst+Nt)*(n-1) + Nt*(n-1)
    chk = 22*n*(n-1)
    payload=(deal+king+chk)*ACTIVE*bits/8
    links=ROUNDS*n*(n-1)*HDR
    return dict(total=(payload+links)/K, per_val=(payload+links)/n/K, link_per_val=links/n/K,
                deal_per_val=deal*ACTIVE*bits/8/n/K, king_per_val=king*ACTIVE*bits/8/n/K, l=l)
def design_A_sparse(n,K,g=None,sec=40,phi=1/3,deal_rounds=2):
    """Same MPC, but each HIM run is dealt by g self-selected one-shot dealers (speak once, erase),
    extraction keeps g - tD outputs where P[#corrupt dealers > tD] <= 2^-sec. All-to-all rounds are
    replaced by dealer->all (deal_rounds of them) plus party<->king rounds (star)."""
    t=(n-1)//3; l=max((n-2*t+1)//2,1); bits=fbits(n,l); ls=min(l,STORE)
    if g is None: g=min(n, 400)
    tD = next(k for k in range(g+1) if lbinom_tail_ge(g, phi, k+1) <= -sec)
    out = g - tD
    Nx=math.ceil(BITS*K/l); Nin=math.ceil(INK*K/l); Nst=K*math.ceil(STORE/ls); Nt=math.ceil(TPUB*K/l)
    need = 2*Nx+Nin+Nst+Nt
    runs = math.ceil(need/out)
    deal = runs*g*(n-1)
    king = Nx*(n-1)*3 + (Nin+Nst+Nt)*(n-1) + Nt*(n-1)
    chk = 22*g*(n-1)
    payload=(deal+king+chk)*ACTIVE*bits/8
    # links: every party hears from g dealers per dealing round (same g for the batch), and talks to kings (star)
    links = deal_rounds*g*(n-1)*HDR + (ROUNDS-deal_rounds)*2*(n-1)*HDR
    return dict(total=(payload+links)/K, per_val=(payload+links)/n/K, link_per_val=links/n/K, g=g, tD=tD, out=out)
print("n        K     | flat A per-val (links) total/key | sparse-dealer A per-val (links) total/key [g, outputs/run]")
for n in (100, 2000, 10**4, 10**5, 10**6):
    for K in (7200,):
        a=design_A(n,K)
        g = min(n, 400)
        s=design_A_sparse(n,K,g)
        print(f"{n:8d} {K:5d} | {fmt(a['per_val']):>9s} ({fmt(a['link_per_val'])}) {fmt(a['total']):>9s} | "
              f"{fmt(s['per_val']):>9s} ({fmt(s['link_per_val'])}) {fmt(s['total']):>9s} [g={s['g']}, out={s['out']}]")
print("note: GF(3329^2) Shamir stops at n ~ 1.1e7; n=1e6 rows are for the trend only.")

print()
print("== 4. Sampled design S: any-trust generation committee + sampled holder committee (static) ==")
EL=1.5  # bytes per GF(3329) element
def design_S(g, c, ell, seed_MB=2.0, keys_per_seed=1700):
    online = g * BITS * 4 * EL            # 4 elements per bit per member (two openings via a king, up+down)
    tpub   = g * TPUB * 2 * EL
    setup  = g*(g-1)/2 * seed_MB*1e6 / keys_per_seed   # GUESS: 2 MB per pairwise PCG seed setup, 1,700 keys per seed
    deal   = g * c * math.ceil(800/ell) * EL
    return online+tpub, setup, deal
for (phi, g) in ((1/3,26),(2/3,69)):
    for (c, ell) in ((800, None),(1200,None)):
        p, r = holder(c, 1/3, 1/3)
        ell = r-p
        on, su, de = design_S(g, c, ell)
        print(f"gen any-trust g={g} (static phi={phi:.2f}); holders c={c} ell={ell}: MPC online {fmt(on)} + PCG setup {fmt(su)} (GUESS) + dealing {fmt(de)} = {fmt(on+su+de)} per key, independent of n")
print("flat A total/key for comparison:", ", ".join(f"n={n}: {fmt(design_A(n,7200)['total'])}" for n in (100,2000,10**4,10**5)))

print()
print("== 5. Full-quorum (2f-private) generation rungs, per validator per key (bytes) ==")
for n in (100, 2000):
    f=(n-1)//3; N=2*f+1
    online = BITS*4*EL + TPUB*2*EL
    print(f"n={n}: additive committee N=2f+1={N}: online {fmt(online)} per member per key; pairwise seeds per member {N-1}; "
          f"L12 G2 (OT-based) for comparison 0.38-1.9 MB; L9 f-private as built 38.5 kB")

print()
print("== 6. Anonymous writes: what M^2*L is, per server per round ==")
AES=3.9e9  # bytes/s per core, Riposte's OpenSSL figure as used by L24
XOR=2.0e10 # GUESS: bytes/s per core for conditional XOR at memory bandwidth
for M in (4096, 16384, 65536):
    for L,label in ((1500,"B-sealed cell 1.5 kB"),(300,"secret-shared body 300 B (GUESS)"),(32,"32 B key")):
        w=M*M*L
        print(f"M={M:6d} L={L:5d} ({label}): {fmt(w)} = {w/AES:8.1f} core-s AES, {w/XOR:7.1f} core-s XOR (GUESS rate)")
print("bucketed (anonymity set B per round): work M*B*L")
for B in (64,256,1024):
    print(f"  M=4096 B={B}: {fmt(4096*B*1500)}; M=65536 B={B}: {fmt(65536*B*1500)}")
print("RPM-V3-style square lattice: M^1.5*L*q, q=15 layers:")
for M in (4096,65536):
    print(f"  M={M}: {fmt(M**1.5*1500*15)} of share arithmetic per server per batch")
print("any-trust chain: k hops, each one linear pass of M*L:")
for k in (26,34,67,69):
    print(f"  k={k}: M=4096: {fmt(k*4096*1500)} total hop traffic; M=65536: {fmt(k*65536*1500)}; latency >= k * hop time (k*50 ms = {k*0.05:.1f} s, k*328 ms = {k*0.328:.1f} s)")
print("layered ML-KEM header per cell for a k-hop decryption mixnet: " + ", ".join(f"k={k}: {fmt(k*1120)}" for k in (3,5,26,69)))

print()
print("== 7. Ciphertext sizes: dealer-sampled slot keys (k stock ML-KEM-768 encapsulations) vs A vs hybrid ==")
for k in (13, 26, 40, 69):
    print(f"k={k:3d}: {fmt(166 + 1088*k)}   all-k-makers-corrupt (static): phi=1/3: 2^{k*math.log2(1/3):.0f}, phi=1/2: 2^-{k}, phi=2/3: 2^{k*math.log2(2/3):.0f}")
for n in (100, 2000, 10**4):
    print(f"n={n}: A = {fmt(166+1120*n)}; mmCipher-compact A (L17) = {fmt(166+1280+64*n)}; B-outer + mmCipher-inner hybrid = {fmt(166+1088+1280+64*n)}")
print("per-slot dealing for H makers, hash-VSS of a 64 B seed over p2p (GUESS 100 B per share incl. path):")
for n,H in ((100,64),(2000,128),(10**4,128)):
    print(f"  n={n} H={H}: network {fmt(H*n*100)} per slot, per validator {fmt(H*100)} in + release {fmt(H*64)} per slot")

print()
print("== 8. Barrier B escape: nonce-matrix widths (Ringtail Table 2, 128-bit row: d_bar=48, sigma_E=6.1, log sigma_u=27.2) ==")
for (d, k) in ((256, 8), (256,10)):
    w = 6.1 * 2**27.2 * math.sqrt(48*d)
    print(f"ring degree {d}: ||R u|| per-coefficient std ~ sigma_E*sigma_u*sqrt(d_bar*d) = 2^{math.log2(w):.1f}  (C1 sigma_p,deal = 2^37..2^40)")
print("dealings per pool: 1 + d_bar = 49 perturbation vectors (narrow ones at sigma 6.1) instead of 1")
