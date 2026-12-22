# Back-of-envelope size estimates for report.md. Every input marked READ is from a paper;
# everything else is an assumption stated inline.  Output in bytes.
KB = 1000
n, t = 100, 67

# Construction A (outline): one ML-KEM-768 ciphertext (1088 B, FIPS 203) per validator; 64 B seed release.
A_ct = n * 1088
A_release_per_val = 64

# 2026/021 Table 1, kappa=128 non-robust row (READ): d=2048, q~2^50, |ek|=6688, |ct|=28544.
d, logq = 2048, 50
B_ct, B_ek = 28544, 6688
# Per-validator traffic (INFERRED from Alg. 10-12): cmt (2*kappa bits) + w in R_q + z in R^4 with
# z[2]=0; z[0],z[1] ~ width sigma_p=2^35 (+c0*s), z[3] ~ sigma_p'=2^27. Assume 40/40/30 bits per coeff.
B_share = 32 + d * logq // 8 + d * (40 + 40 + 30) // 8

# ALLW (2025/367) Fig. 8 (READ structure): ct = (c0 in R_q^{2mt}, c1 in R_q), m = n_mod*(ceil(log q)+1),
# mpk A in R_q^{nt x 2mt}. ASSUMED: ring degree 1024, module rank 1.
def allw(logq, phi=1024, nmod=1):
    m = nmod * (logq + 1)
    ct = (2 * m * t + 1) * phi * logq // 8
    mpk = (nmod * t) * (2 * m * t) * phi * logq // 8
    xj = 2 * m * t * phi * 20 // 8   # ASSUMED ~20 bits per short coefficient
    return ct, mpk, xj

# BLT (2025/1254) with batch size 1 and the A_r block dropped (INFERRED variant):
# ct = (1 + 2m) log q, plain LWE, m >= 3 n_lwe ceil(log q) (Thm 2). ASSUMED n_lwe=4096, log q=150.
def blt(n_lwe=4096, logq=150):
    m = 3 * n_lwe * logq
    return (1 + 2 * m) * logq // 8, (n_lwe + 2 * m) * logq // 8  # ct, per-validator (e_i,m_i,sbk_i)

print(f"A    ct={A_ct/KB:.1f} KB  release/val={A_release_per_val} B  release/slot(t)={t*A_release_per_val/KB:.1f} KB")
print(f"021  ct={B_ct/KB:.1f} KB  ek={B_ek/KB:.1f} KB  share/val~{B_share/KB:.1f} KB  release/slot(t)~{t*B_share/KB/1000:.2f} MB")
print(f"ct crossover n* = {B_ct/1088:.1f}; per-slot ciphertext count k where B total < A total at n=100: k > {(t*B_share - t*64)/(A_ct - B_ct):.1f}")
for lq in (150, 40):
    c, p, x = allw(lq)
    print(f"ALLW log q={lq}: ct~{c/1e6:.1f} MB  mpk~{p/1e9:.1f} GB  partial key/val~{x/1e6:.1f} MB")
c, s = blt()
print(f"BLT(l=1, plain LWE) ct~{c/1e6:.1f} MB  per-validator 2-round traffic~{s/1e6:.1f} MB")
