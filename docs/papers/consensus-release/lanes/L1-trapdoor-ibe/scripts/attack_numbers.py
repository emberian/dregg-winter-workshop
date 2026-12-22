# Numbers for attack.md. Inputs marked READ come from papers; the rest are stated assumptions.
import math
from functools import lru_cache

n, t = 100, 67

# (1) Monomial Shamir clearing bound, 2026/1585 Lemma 5 (READ formula):
#   B_lambda <= 2^(-t+ceil(log t)+1) * sqrt(N) * prod_{k=1}^{floor(t/2)} sin^-2(pi k / 2N), N = ring degree.
def log2_Blambda(t, N):
    s = -t + math.ceil(math.log2(t)) + 1 + 0.5 * math.log2(N)
    for k in range(1, t // 2 + 1):
        s += -2 * math.log2(math.sin(math.pi * k / (2 * N)))
    return s
for (tt, N) in [(16, 256), (32, 256), (67, 256), (67, 1024)]:
    print(f"monomial Shamir: t={tt}, ring degree {N}: log2 B_lambda <= {log2_Blambda(tt, N):.0f}")

# (2) Vandermonde (Hermine Alg. 2 recursion, READ 2026/021 Alg. 2 / Hermine §4.1): max shares per party.
@lru_cache(None)
def vshares(N, T):
    # returns max number of shares any single user holds
    if T == 1:
        return 1
    b = N // 2
    NL, NR = b, N - b
    tot_L = tot_R = 0
    for k in range(max(0, T - NR), min(NL, T) + 1):
        if k == 0:
            tot_R += vshares(NR, T)
        elif k == T:
            tot_L += vshares(NL, T)
        else:
            tot_L += vshares(NL, k)
            tot_R += vshares(NR, T - k)
    return max(tot_L, tot_R)
for (N, T) in [(64, 43), (100, 67), (100, 34)]:
    print(f"Vandermonde sharing N={N}, T={T}: max shares per party = {vshares(N, T)}")

# (3) Construction C1 sizes, ring Z_q[X]/(X^256+1), module rank k=8 (total dim 2048 as in 2026/021
#     Table 1 kappa=128 non-robust: d=2048, q~2^50 READ). Aggregate perturbation is a sum over |Valid|
#     dealers, each of full width, so q grows by log2(sqrt(|Valid|)) bits. ASSUMED |Valid| = 34 = f+1.
d, k = 256, 8
logq = 50 + math.ceil(0.5 * math.log2(34))
coeffs_block = k * d                      # coefficients in one R_q^k block
B = 1 / 8 / 1000                          # bits -> KB
ct_bits = coeffs_block * logq + coeffs_block * (logq - 24) + 256 * (logq - 40)   # u1 full, u2 and v bit-dropped (ASSUMED as 2026/021 nu values)
mpk_bits = 2 * coeffs_block * k * logq    # A-hat and B-hat in R_q^{k x k}; A-hat seed-expanded in practice
share_bits = 2 * coeffs_block * logq      # Shamir share of (z0, z1) in R_q^{2k}
w_bits = coeffs_block * logq              # w_t in R_q^k
print(f"C1: log q ~ {logq}")
print(f"C1: ciphertext ~ {ct_bits*B:.1f} KB; mpk (B-hat only, A-hat from seed) ~ {mpk_bits/2*B:.0f} KB")
print(f"C1: release message per validator ~ {share_bits*B:.1f} KB (+ signature); per round with t shares ~ {t*share_bits*B/1000:.2f} MB")
expl = n - t + 1                          # shares sent explicitly; t-1 derived from seeds
deal_out = expl * share_bits * B + (t - 1) * 0.032 + w_bits * B
print(f"C1: pool dealing per dealer per round (seed-compressed) ~ {deal_out/1000:.2f} MB out; per validator inbound from 34 dealers ~ {34*share_bits*B/1000:.2f} MB")
print(f"C1: share storage per validator per pooled round ~ {share_bits*B:.1f} KB (x K perturbations); 1 day of 1 s rounds ~ {86400*share_bits*B/1e6:.2f} GB at K=1")
# (4) Max number of releases per round an f-coalition can force with t-of-n, honest release once per round.
for f in (33, 34, 40, 50, 55, 60, 66):
    print(f"f={f}: releases per round <= {max(1, (n - f) // (t - f)) if f < t else 'n/a'}")

# (5) C1 final layout (with the per-identity column H2(tau,mu), as in 2026/021's F_id):
#   ciphertext u over blocks (A-hat, B-hat, H2) after dropping the identity block, plus v (kappa coeffs).
#   ASSUMED bit drops as 2026/021 Table 1 non-robust row: nu_u1=29 on B-hat block, nu_u2=10 on H2 block, nu_v=42.
ct2 = (coeffs_block * logq + coeffs_block * (logq - 29) + coeffs_block * (logq - 10) + 128 * (logq - 42)) / 8 / 1000
mpk2 = (k * k * d * logq + k * d * logq) / 8 / 1000   # B-hat (k x k) and target t (k); A-hat from a seed
print(f"C1 final: ciphertext ~ {ct2:.1f} KB; public parameters ~ {mpk2:.0f} KB; release share (z0,z1) ~ {share_bits*B:.1f} KB")
# (6) RS robust reconstruction with Shamir degree t-1 from n shares: corrects floor((n - t)/2) errors (ENP24 Alg. 4, READ).
print(f"RS errors correctable at n=100, t=67: {(n - t)//2}; at t=34: {(n - 34)//2}")
