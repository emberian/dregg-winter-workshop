#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Concrete lattice security estimator for every hfhss / dark-pouw RLWE parameter set.

Self-contained (stdlib only). Writes `validation/results/concrete_lattice_security.json`.

Attacks
-------
* primal uSVP   - Kannan embedding of the scaled q-ary lattice, BKZ profile from the
                  Chen-Nguyen (CN11) simulator (45-dim HKZ tail table) and, for
                  comparison, the GSA closed form; success when
                  sigma_e * sqrt(beta) <= ||b*_{d-beta}|| (ADPS16 / AGVW17 criterion).
* dual          - scaled dual lattice, short-vector length delta_0(beta)^d vol^(1/d),
                  distinguishing advantage eps = exp(-2 pi^2 (sigma_e l / q)^2),
                  2^(0.2075 beta) vectors per sieve call, repeat until 1/eps^2 samples.
* hybrid        - (a) "drop": guess k coordinates of a sparse/ternary secret are zero,
                      attack the remaining n-k dims, repeat 1/P[guess] times;
                  (b) guess-and-reduce over k coordinates with Hamming weight <= w,
                      meet-in-the-middle sqrt speed-up on the guessing table;
                  (c) probability-ordered dual hybrid (ePrint 2026/2117): enumerate g coordinates
                      in decreasing probability under the exact share-sum pmf, one dual
                      reduction on the remaining n-g dims distinguishes every candidate.
* views         - secrets and errors are sums of three custodian shares; every dark-pouw set is
                  evaluated jointly, with one corrupt custodian (the threat model: two honest shares
                  remain) and with two corrupt (one share remains).
* Arora-Ge      - linearisation over the error support: D = |supp(e)| gives a degree-D
                  system with M = C(n+D, D) monomials; needs M samples, costs M^omega.
* HEnbane       - (ePrint 2026/1460, Dumezy) automorphism-orbit-reduced search: the
                  orbit of a key under Aut(R) is a single equivalence class, so every
                  exhaustive/guessing component is credited log2|Aut(R)| bits; plus the
                  Galois-fixed-subring check that the secret is not concentrated in a
                  proper fixed subring of R (which would shrink the lattice rank).
* CKS26         - (ePrint 2026/2546, Choe-Kang-Stehle) IND-CPA-D imperfect-scaling
                  bias: residue r_t(q) = q mod t (resp. q mod Delta); zero iff t | q.

Cost model: Core-SVP, 2^(0.292 beta) classical / 2^(0.257 beta) quantum sieving.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time

# Exact probability-ordered candidate-list sizes over a share-sum pmf (one implementation, shared with
# the Compact-MLWE spike so both estimators charge the same guessing term).
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spikes"))
from compact_mlwe_lwe_estimate import ordered_guess_curve  # noqa: E402

LN2 = math.log(2.0)
P61 = (1 << 61) - (1 << 54) + 1
Q_STREAM58 = (1 << 58) - 9 * (1 << 28) + 1
Q_PT6 = 251 * 241 * 239 * 233 * 229 * 227
Q_BONSAI4 = 257 * 251 * 241 * 239
Q_TMHSS = (1 << 27) * P61
Q5 = 251 * 241 * 239 * 233 * 229
P_AUX_STREAM = 1 + 8192 * 333 * Q5
CMLWE_SAMPLE_CAP = 1 << 16
PT6_SINGLE_KEY_ROW_CAP = 1 << 24  # crates/dark-pouw/src/subring_ct_pt.rs: entries SeededPt6ActCt::encrypt may produce per key
PT6_JOINT_KEY_ROW_CAP = 1 << 24  # same file: entries the 3-custodian encryption may produce per joint key
TM_SECRET_ROW_CAP = 1 << 24  # validation/src/custody.rs: rows one connector secret may encrypt
STREAM_SECRET_CBD_ETA = 8  # crates/dark-pouw/src/stream_reinspire.rs: StreamReinsPIRe session secret CBD(8)

# Per-custodian share distributions (exact pmfs) and what each view leaves the attacker.
UNIFORM_TERNARY_PMF = {-1: 1.0 / 3.0, 0: 1.0 / 3.0, 1: 1.0 / 3.0}
TIER1_SHARE_PMF = UNIFORM_TERNARY_PMF                            # subring_ct_pt: pt6_ternary, next_mod(3) - 1
CMLWE_SHARE_PMF = {-1: 1.0 / 6.0, 0: 2.0 / 3.0, 1: 1.0 / 6.0}   # compact_mlwe: next_mod(6) in {0, 1}
VIEW_NOTES = {
    "joint": "outsider view: all three custodian shares unknown",
    "one_corrupt": "threat model: one corrupt custodian strips its own (s_p, e_p) and faces two honest shares",
    "two_corrupt": "two colluding custodians strip their own (s_p, e_p) and face the honest custodian's share alone",
}

CLASSICAL = 0.292
QUANTUM = 0.257
SIEVE_VECTORS = 0.2075  # log2 #short vectors returned by one sieve in dim beta, per beta

# Chen-Nguyen log-norm profile of an HKZ-reduced 45-dimensional unit-volume lattice
# (natural log of ||b*_i||), as used by the fpylll/lattice-estimator CN11 simulator.
RK = (
    0.789527997160000, 0.780003183804613, 0.750872218594458, 0.706520454592593,
    0.696345241018901, 0.660533841808400, 0.626274718790505, 0.581480717333169,
    0.553171463433503, 0.520811087419712, 0.487994338534253, 0.459541470573431,
    0.414638319529319, 0.392811729940846, 0.339090376264829, 0.306561491936042,
    0.276041187709516, 0.236698863270441, 0.196186341673080, 0.161214212092249,
    0.110895134828114, 0.0678261623920553, 0.0272807162335610, -0.0234609979600137,
    -0.0320527224746912, -0.0940331032784437, -0.129109087817554, -0.176965384290173,
    -0.209405754915959, -0.265867993276493, -0.299031324494802, -0.349338597048432,
    -0.380428160303508, -0.427399405474537, -0.474944677694975, -0.530140672818150,
    -0.561625221138784, -0.612008793872032, -0.669011014635905, -0.713766731570930,
    -0.754041787011810, -0.808609696192079, -0.859933249032210, -0.884479963601658,
    -0.886666930030433,
)


# ---------------------------------------------------------------------------------------
# BKZ models
# ---------------------------------------------------------------------------------------

_SMALL_DELTA = {2: 1.02190, 5: 1.01862, 10: 1.01616, 15: 1.01485, 20: 1.01420,
                25: 1.01342, 28: 1.01331, 40: 1.01295}


def delta_0(beta: float) -> float:
    """Root-Hermite factor of BKZ-beta (Chen 2013 asymptotic for beta > 40, table below)."""
    if beta <= 40:
        ks = sorted(_SMALL_DELTA)
        b = max(2.0, beta)
        for lo, hi in zip(ks, ks[1:]):
            if lo <= b <= hi:
                t = (b - lo) / (hi - lo)
                return _SMALL_DELTA[lo] * (1 - t) + _SMALL_DELTA[hi] * t
        return _SMALL_DELTA[40]
    return ((beta / (2 * math.pi * math.e)) * (math.pi * beta) ** (1.0 / beta)) ** (1.0 / (2.0 * (beta - 1)))


def _cn11_constants(beta: int) -> list[float]:
    c = [RK[-j] - sum(RK[-j:]) / j for j in range(1, 46)]
    c += [math.lgamma(b / 2.0 + 1) / b - math.log(math.sqrt(math.pi)) for b in range(46, beta + 1)]
    return c


def cn11_simulate(logr: list[float], beta: int, tours: int = 1500) -> list[float]:
    """Chen-Nguyen BKZ-beta simulator (fpylll `_simulate_cn11` recurrence) on natural-log norms."""
    d = len(logr)
    beta = min(beta, d)
    c = _cn11_constants(max(beta, 45))
    r1 = list(logr)
    for _ in range(tours):
        r2 = [0.0] * d
        pre1 = [0.0] * (d + 1)
        for i in range(d):
            pre1[i + 1] = pre1[i] + r1[i]
        phi = True
        sum_r2 = 0.0
        for k in range(d - min(45, beta)):
            bk = min(beta, d - k)
            lma = (pre1[k + bk] - sum_r2) / bk + c[bk - 1]
            if phi:
                if lma < r1[k]:
                    r2[k] = lma
                    phi = False
                else:
                    r2[k] = r1[k]
            else:
                r2[k] = lma
            sum_r2 += r2[k]
        if phi:
            break
        bk = min(45, beta)
        logv = pre1[d] - sum_r2
        if beta < 45:
            tail = RK[-beta:]
            mean = sum(tail) / beta
            rk1 = [x - mean for x in tail]
        else:
            rk1 = list(RK)
        for idx, k in enumerate(range(d - bk, d)):
            r2[k] = logv / bk + rk1[idx]
        moved = max(abs(x - y) for x, y in zip(r1, r2))
        r1 = r2
        if moved < 1e-4:
            break
    return r1


# ---------------------------------------------------------------------------------------
# Parameter sets
# ---------------------------------------------------------------------------------------

def ternary_hw_var(p_nonzero: float) -> float:
    return p_nonzero  # values in {-1, 0, 1} with P(+-1) = p_nonzero / 2 each


def cbd_pmf(eta: int) -> dict:
    """Exact pmf of the centred binomial `CBD(eta)` on `[-eta, eta]`."""
    return {k - eta: math.comb(2 * eta, k) / 4.0 ** eta for k in range(2 * eta + 1)}


def share_sum_pmf(share: dict, honest: int) -> dict:
    """Exact pmf of the sum of `honest` independent custodian shares."""
    out = {0: 1.0}
    for _ in range(honest):
        nxt: dict = {}
        for x, px in out.items():
            for y, py in share.items():
                nxt[x + y] = nxt.get(x + y, 0.0) + px * py
        out = nxt
    return out


def param_sets() -> list[dict]:
    sets = []
    # TM-HSS (benches / validation custody): s uniform ternary over the Gaussian-period basis,
    # e = bit - bit (P(+-1) = 1/4, var 1/2), q = 2^27 * p61.
    for ny in (128, 256):
        n = 18 * ny
        sets.append(dict(
            name=f"hfhss_tmhss_c127_n{n}_q2^27p61",
            source="benches/src/lib.rs (TM_N_SEC, DELTA27, Q27P61), validation/src/custody.rs (sample_subring_secret, connector)",
            ring="C_127^(7)[Y]/(Y^%d+1)" % ny, ny=ny, n=n, q=Q_TMHSS,
            secret=dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF),
            error=dict(kind="bit_minus_bit", var=0.5, support=3),
            plaintext=dict(t=P61, delta=1 << 27), threshold_decryption=True, sample_cap=TM_SECRET_ROW_CAP,
            note="N = 2304 is the half-size C_127^(7) ring at the same 88-bit modulus" if n == 2304 else "deployed TM-HSS ring",
        ))
    # dark-pouw Tier-1: s = s_0 + s_1 + s_2 and e = e_0 + e_1 + e_2, every s_p coefficient and e_p uniform
    # ternary (`pt6_ternary`). Threat model: one corrupt custodian.
    for honest, view in ((3, "joint"), (2, "one_corrupt"), (1, "two_corrupt")):
        sec_pmf = share_sum_pmf(TIER1_SHARE_PMF, honest)
        sets.append(dict(
            name=f"darkpouw_tier1_pt6_n2304_{view}",
            source="crates/dark-pouw/src/subring_ct_pt.rs (keygen_pt6_3custodian, encrypt_3custodian_shares)",
            ring="C_127^(7)[Y]/(Y^128+1)", ny=128, n=2304, q=Q_PT6,
            secret=dict(kind=f"sum_of_{honest}_uniform_ternary", var=honest * 2.0 / 3.0,
                        p_nonzero=1 - sec_pmf[0], pmf=sec_pmf),
            error=dict(kind=f"sum_of_{honest}_uniform_ternary", var=honest * 2.0 / 3.0, support=2 * honest + 1),
            plaintext=dict(t=None, delta=1 << 20), threshold_decryption=True, sample_cap=PT6_JOINT_KEY_ROW_CAP,
            note=VIEW_NOTES[view],
        ))
    # Single-key Tier-1 (`keygen_pt6`, `SeededPt6ActCt::encrypt`): s uniform ternary (L1 <= 1720, +8 sigma, no
    # effect), e uniform ternary; whoever receives the ciphertexts faces the whole key.
    sets.append(dict(
        name="darkpouw_tier1_pt6_n2304_single_key",
        source="crates/dark-pouw/src/subring_ct_pt.rs (keygen_pt6, SeededPt6ActCt::encrypt, PT6_SINGLE_KEY_ROW_CAP)",
        ring="C_127^(7)[Y]/(Y^128+1)", ny=128, n=2304, q=Q_PT6,
        secret=dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF),
        error=dict(kind="uniform_ternary", var=2.0 / 3.0, support=3),
        plaintext=dict(t=None, delta=1 << 20), threshold_decryption=False, sample_cap=PT6_SINGLE_KEY_ROW_CAP,
        note="single key: the ciphertext holder's view",
    ))
    sets.append(dict(
        name="darkpouw_tier2_ringfhe_n4608_p61",
        source="crates/dark-pouw/src/ring_fhe.rs (RING_N, Q = P61, keygen_filtered, cbd21)",
        ring="C_127^(7)[Y]/(Y^256+1)", ny=256, n=4608, q=P61,
        secret=dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF),
        error=dict(kind="cbd21", var=10.5, support=43),
        plaintext=dict(t=None, delta=None), threshold_decryption=True,
        note="Delta is a runtime argument; q = p61 is prime",
    ))
    sets.append(dict(
        name="ternary_bonsai_4plane_n2304",
        source="4-prime RNS plane variant of the Tier-1 subring ring: Q = 257*251*241*239 (2^31.79); no repo constant defines it",
        ring="C_127^(7)[Y]/(Y^128+1)", ny=128, n=2304, q=Q_BONSAI4,
        secret=dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF),
        error=dict(kind="sum_of_3_quarter_ternary", var=0.75, support=7),
        plaintext=dict(t=None, delta=None), threshold_decryption=True,
        note="planes chosen as the four largest primes <= 257 whose product reaches 2^31.8",
    ))
    # SingleServerProfile (`single_server_fhe.rs`, 30-bit NTT RNS chains over C_127^(7)[Y]/(Y^ring_n + 1))
    # and C127CtCt LoRA (`c127_ctct_lora.rs`, `private_finetune.rs`).
    def _rns30(ring_n: int, count: int) -> int:
        step = 254 * ring_n
        cand = ((1 << 30) - 1) // step * step + 1
        ps = []
        while len(ps) < count:
            if all(cand % i for i in range(3, math.isqrt(cand) + 1, 2)):
                ps.append(cand)
            cand -= step
        return math.prod(ps)

    for label, ring_n, q_val, src, note in (
        ("single_server_n1024_p11", 1024, _rns30(1024, 11),
         "crates/dark-pouw/src/single_server_fhe.rs (SingleServerProfile::is_production_secure, ring_n = 1024, 11 primes)",
         "ring_n = 1024, 11 x 30-bit NTT primes (production cap)"),
        ("single_server_n1024_p13", 1024, _rns30(1024, 13),
         "crates/dark-pouw/src/single_server_fhe.rs (standard128_4layer_ffn / standard128_2layer_attn_ffn / standard128_2layer_flooded60)",
         "ring_n = 1024, 13 x 30-bit NTT primes"),
        ("single_server_n2048_p21", 2048, _rns30(2048, 21),
         "crates/dark-pouw/src/single_server_fhe.rs (standard128_4layer_flooded60, ring_n = 2048, 21 primes)",
         "ring_n = 2048, 21 x 30-bit NTT primes"),
        ("c127_lora54_n512", 512, 18_014_398_506_876_929 * 18_014_398_492_311_553 * 18_014_398_489_710_593,
         "crates/dark-pouw/src/c127_ctct_lora.rs (RNS_PRIMES, fhe54_lora_params)",
         "Standard128 54-bit RNS C127 LoRA"),
        ("c127_lora30_n512", 512, _rns30(512, 4),
         "crates/dark-pouw/src/private_finetune.rs (fhe30_lora_params Standard128)",
         "Standard128 30-bit RNS C127 LoRA"),
        ("c127_lora30_n256_ev80", 256, _rns30(256, 4),
         "crates/dark-pouw/src/private_finetune.rs (fhe30_lora_params Everyday80)",
         "Everyday80 30-bit RNS C127 LoRA (>= 80b opt-in)"),
    ):
        sets.append(dict(
            name=f"darkpouw_{label}",
            source=src,
            ring=f"C_127^(7)[Y]/(Y^{ring_n}+1)", ny=ring_n, n=18 * ring_n, q=q_val,
            secret=dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF),
            error=dict(kind="cbd1", var=0.5, support=3),
            plaintext=dict(t=None, delta=None), threshold_decryption=False, sample_cap=1 << 24,
            note=note,
        ))
    # Compact Matrix-LWE (`compact_mlwe.rs`, D_LWE = 2560), 5-plane Bonsai (`bonsai_ternary_pouw.rs`,
    # Q5, D_LWE5 = 2560), 4-plane Standard128 (`private_finetune.rs`, Q4, D_LWE = 2560), and Everyday80
    # (`D = 1216, 1536, 1792`): share P(+-1) = 1/6 each, noise P(+-1) = 1/8 per party, <= 2^16 samples/key.
    q4 = 251 * 241 * 239 * 233
    for label, q, n, src in (
        ("compact_mlwe_pt6_n2560", Q_PT6, 2560, "crates/dark-pouw/src/compact_mlwe.rs (D_LWE = 2560, keygen_3custodian, sample_noise)"),
        ("bonsai_q5_n2560", Q5, 2560, "crates/dark-pouw/src/bonsai_ternary_pouw.rs (Q5, D_LWE5 = 2560)"),
        ("finetune_q4_n2560", q4, 2560, "crates/dark-pouw/src/private_finetune.rs (Standard128, Q4, d_lwe = 2560)"),
    ):
        for honest, view in ((3, "joint"), (2, "one_corrupt"), (1, "two_corrupt")):
            sec_pmf = share_sum_pmf(CMLWE_SHARE_PMF, honest)
            sets.append(dict(
                name=f"darkpouw_{label}_{view}",
                source=src,
                ring="Z (plain LWE, A uniform)", ny=None, n=n, q=q, sample_cap=CMLWE_SAMPLE_CAP,
                secret=dict(kind=f"sum_of_{honest}_ternary_p1/3", var=honest / 3.0,
                            p_nonzero=1 - sec_pmf[0], pmf=sec_pmf),
                error=dict(kind=f"sum_of_{honest}_quarter_ternary", var=honest * 0.25, support=2 * honest + 1),
                plaintext=dict(t=None, delta=1 << 20), threshold_decryption=True,
                note=VIEW_NOTES[view],
            ))
    for label, q, n in (
        ("ev80_q4_n1216", q4, 1216),
        ("ev80_q5_n1536", Q5, 1536),
        ("ev80_q6_n1792", Q_PT6, 1792),
    ):
        sec_pmf = share_sum_pmf(CMLWE_SHARE_PMF, 2)
        sets.append(dict(
            name=f"darkpouw_{label}_one_corrupt",
            source="crates/dark-pouw/src/private_finetune.rs (Everyday80)",
            ring="Z (plain LWE, A uniform)", ny=None, n=n, q=q, sample_cap=CMLWE_SAMPLE_CAP,
            secret=dict(kind="sum_of_2_ternary_p1/3", var=2.0 / 3.0,
                        p_nonzero=1 - sec_pmf[0], pmf=sec_pmf),
            error=dict(kind="sum_of_2_quarter_ternary", var=0.5, support=5),
            plaintext=dict(t=None, delta=1 << 16), threshold_decryption=True,
            note="Everyday80 one-corrupt threat model (>= 80b opt-in)",
        ))
    # StreamReinsPIRe-PTQ1 over Z[X]/(X^n + 1) (`|Aut| = 2n` via Z_{2n}^* Galois group):
    # 58-bit canonical prime Q_STREAM58 = 2^58 - 9*2^28 + 1 (`Ev80` n=2048 & `Std128` n=4096). Shipped:
    # session secret `CBD(STREAM_SECRET_CBD_ETA = 8)` (`Var = 4`), error `CBD(512)` on `Everyday80` and
    # `CBD(256)` on `Standard128` / `Std128L127` (`q = P_AUX`). Historical uniform-ternary-secret baselines
    # (`CBD(256)`, `CBD(20)` error at n = 2048) and the `(N - 1)`-corrupt split-key view (`1` honest ternary
    # share + `CBD(1)` remaining) keep the ternary secret they describe.
    stream_secret = cbd_pmf(STREAM_SECRET_CBD_ETA)
    for label, n, q_val, sec, eta, delta_bits, thresh, note in (
        ("stream_reinspire_ev80_58b", 2048, Q_STREAM58, None, 256, 27, False,
         "StreamReinsPIRe Everyday80 58b historical baseline (n = 2048, q = 2^58 - 9*2^28 + 1, uniform ternary secret, CBD(256), |Aut| = 4096)"),
        ("stream_reinspire_ev80_58b_eta512", 2048, Q_STREAM58, stream_secret, 512, 28, False,
         "StreamReinsPIRe Everyday80 58b shipped (CBD(8) secret, CBD(512) error; >= 83b quantum after the ring-isometry shave)"),
        ("stream_reinspire_ev80_58b_eta20", 2048, Q_STREAM58, None, 20, 25, False,
         "StreamReinsPIRe Everyday80 58b historical baseline (uniform ternary secret, CBD(20); 76.6b quantum hybrid < 80b)"),
        ("stream_reinspire_std128_58b", 4096, Q_STREAM58, stream_secret, 256, 28, False,
         "StreamReinsPIRe Standard128 58b shipped (n = 4096, q = 2^58 - 9*2^28 + 1, CBD(8) secret, CBD(256), |Aut| = 8192)"),
        ("stream_reinspire_std128_l127", 4096, P_AUX_STREAM, stream_secret, 256, 28, False,
         "StreamReinsPIRe Std128L127 sizing row (n = 4096, q = P_AUX ~ 2^60.87, CBD(8) secret, CBD(256), |Aut| = 8192)"),
        ("stream_reinspire_std128_58b_split_one_honest", 4096, Q_STREAM58, None, 1, 24, True,
         "StreamReinsPIRe Standard128 58b (N - 1)-corrupt split-key view (1 honest ternary share + CBD(1) remaining)"),
    ):
        if sec is None:
            secret = dict(kind="uniform_ternary", var=2.0 / 3.0, p_nonzero=2.0 / 3.0, pmf=UNIFORM_TERNARY_PMF)
        else:
            secret = dict(kind=f"cbd{STREAM_SECRET_CBD_ETA}", var=STREAM_SECRET_CBD_ETA / 2.0, p_nonzero=1 - sec[0], pmf=sec)
        sets.append(dict(
            name=f"darkpouw_{label}",
            source="crates/dark-pouw/src/stream_reinspire.rs (StreamParams, Q_STREAM = 2^58 - 9*2^28 + 1, "
                   "STREAM_SECRET_CBD_ETA = 8, STREAM_CBD_ETA = 512, STREAM_CBD_ETA_STD128 = 256)",
            ring=f"Z[X]/(X^{n}+1)", ny=None, aut_order=2 * n, n=n, q=q_val, sample_cap=1 << 24,
            secret=secret,
            error=dict(kind=f"cbd{eta}", var=eta / 2.0, support=2 * eta + 1),
            plaintext=dict(t=None, delta=1 << delta_bits), threshold_decryption=thresh,
            note=note,
        ))
    return sets


# ---------------------------------------------------------------------------------------
# Attacks
# ---------------------------------------------------------------------------------------

def _usvp_profile(n: int, m: int, logq: float, sigma_s: float, sigma_e: float) -> list[float]:
    """LLL-reduced Z-shape of the scaled q-ary Kannan embedding: flat log q, LLL slope
    (2 ln 1.0219 per index), flat log nu, with the volume of the original basis."""
    nu = sigma_e / sigma_s
    d = n + m + 1
    lo, hi = math.log(nu), logq
    slope = 2 * math.log(1.0219)
    log_vol = m * logq + n * lo + math.log(sigma_e)
    # find the start index s of the slope such that the clipped line preserves the volume
    def vol_for(start: float) -> float:
        return sum(min(hi, max(lo, hi - slope * (i - start))) for i in range(d))
    a, b = -d * 1.0, d * 1.0
    for _ in range(60):
        mid = (a + b) / 2
        if vol_for(mid) < log_vol:
            a = mid
        else:
            b = mid
    start = (a + b) / 2
    return [min(hi, max(lo, hi - slope * (i - start))) for i in range(d)]


def usvp_ok_gsa(n: int, m: int, logq: float, sigma_s: float, sigma_e: float, beta: int) -> bool:
    d = n + m + 1
    if beta > d:
        return False
    nu = sigma_e / sigma_s
    log_vol = m * logq + n * math.log(nu) + math.log(sigma_e)
    lhs = math.log(sigma_e) + 0.5 * math.log(beta)
    rhs = (2 * beta - d) * math.log(delta_0(beta)) + log_vol / d
    return lhs <= rhs


def usvp_ok_cn11(n: int, m: int, logq: float, sigma_s: float, sigma_e: float, beta: int) -> bool:
    d = n + m + 1
    if beta > d:
        return False
    prof = cn11_simulate(_usvp_profile(n, m, logq, sigma_s, sigma_e), beta)
    return math.log(sigma_e) + 0.5 * math.log(beta) <= prof[d - beta]


def _min_beta(ok, lo: int = 40, hi: int = 4000) -> int | None:
    if hi < lo or not ok(hi):
        return None
    if ok(lo):
        return lo
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def primal_usvp(n: int, logq: float, sigma_s: float, sigma_e: float, use_cn11: bool) -> dict:
    best = None
    ms = sorted(set(int(n * f) for f in (0.35, 0.5, 0.65, 0.8, 0.9, 1.0, 1.1, 1.25, 1.5)))
    # GSA pass locates the optimum; CN11 refines on a narrow m window around it.
    gsa_rows = []
    for m in ms:
        b = _min_beta(lambda bb: usvp_ok_gsa(n, m, logq, sigma_s, sigma_e, bb), hi=min(4000, n + m + 1))
        if b is not None:
            gsa_rows.append((b, m))
    gsa_rows.sort()
    if not gsa_rows:
        return dict(beta=None)
    beta_gsa, m_gsa = gsa_rows[0]
    out = dict(beta_gsa=beta_gsa, m_gsa=m_gsa, d_gsa=n + m_gsa + 1)
    if use_cn11:
        for m in (m_gsa,):
            b = _min_beta(lambda bb: usvp_ok_cn11(n, m, logq, sigma_s, sigma_e, bb),
                          lo=max(40, beta_gsa - 40), hi=min(n + m + 1, int(beta_gsa * 1.35) + 20))
            if b is not None and (best is None or b < best[0]):
                best = (b, m)
    beta, m = best if best else (beta_gsa, m_gsa)
    out.update(beta=beta, m=m, d=n + m + 1, model="cn11" if best else "gsa")
    out.update(classical_bits=CLASSICAL * beta, quantum_bits=QUANTUM * beta)
    return out


def dual_attack(n: int, logq: float, sigma_s: float, sigma_e: float, coeff: float) -> dict:
    nu = sigma_s / sigma_e
    best = None
    for beta in range(40, 3000, 2):
        ld = math.log(delta_0(beta))
        a = n * (logq + math.log(nu))
        if a <= 0:
            continue
        d_opt = max(n + 1, int(math.sqrt(a / ld)))
        for d in (d_opt, max(n + 1, int(d_opt * 0.9)), int(d_opt * 1.1)):
            log_l = d * ld + a / d
            log_x = math.log(sigma_e) + (log_l - logq)
            if log_x > 300.0:
                continue
            x = math.exp(log_x)
            log2_inv_eps2 = (4 * math.pi ** 2 * x * x) / LN2  # -2 log2 eps
            reps = max(0.0, log2_inv_eps2 - SIEVE_VECTORS * beta)
            cost = coeff * beta + reps
            if best is None or cost < best[0]:
                best = (cost, beta, d, log2_inv_eps2)
        if best and coeff * beta > best[0]:
            break
    cost, beta, d, adv = best
    return dict(bits=cost, beta=beta, d=d, m=d - n, log2_inv_eps2=adv)


def _log2_binom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return -math.inf
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / LN2


def _log2_sum(xs: list[float]) -> float:
    m = max(xs)
    return m + math.log2(sum(2.0 ** (x - m) for x in xs))


def hybrid_attacks(n: int, logq: float, sec: dict, sigma_e: float, coeff: float, aut_bits: float) -> dict:
    pnz = sec["p_nonzero"]
    h = int(round(sec.get("hw", pnz * n)))
    sigma_s_full = math.sqrt(sec["var"])
    best_drop = None
    step = max(8, n // 96)
    for k in range(step, n - 64, step):
        lp = _log2_binom(n - h, k) - _log2_binom(n, k)  # log2 P[k guessed coords all zero]
        if lp == -math.inf:
            break
        b = primal_usvp(n - k, logq, sigma_s_full, sigma_e, use_cn11=False)["beta"]
        if b is None:
            continue
        bits = coeff * b - lp
        if best_drop is None or bits < best_drop["bits"]:
            best_drop = dict(bits=bits, k=k, beta=b, log2_success=lp)
    best_mitm = None
    nu = sigma_e / sigma_s_full
    for k in range(16, min(n - 64, 1200), 16):
        nk = n - k
        for beta in range(60, 1400, 20):
            # BKZ-beta on the (n-k)-dim scaled q-ary lattice, GSA profile; Babai nearest plane
            # decodes Gaussian error iff every projection |<e, b*_i>|/||b*_i|| < ||b*_i|| / 2.
            m = nk
            dd = m + nk
            log_vol = m * logq + nk * math.log(nu)
            ld = math.log(delta_0(beta))
            lp_babai = 0.0
            for i in range(dd - 1, -1, -1):
                log_bi = (dd - 1 - 2 * i) * ld + log_vol / dd
                arg = math.exp(min(log_bi, 50.0)) / (2 * math.sqrt(2) * sigma_e)
                if arg >= 6:
                    break
                pr = math.erf(arg)
                if pr <= 0:
                    lp_babai = -math.inf
                    break
                lp_babai += math.log2(pr)
                if lp_babai < -200:
                    break
            if lp_babai < -200:
                continue
            if best_mitm is not None and coeff * beta > best_mitm["bits"]:
                break
            lat = coeff * beta
            mean_w = pnz * k
            for w in sorted(set(int(mean_w * f) for f in (0.5, 0.75, 1.0, 1.25))):
                space = _log2_sum([_log2_binom(k, i) + i for i in range(0, w + 1)])
                guess = 0.5 * space - aut_bits + math.log2(dd * dd)  # MitM sqrt, HEnbane orbit credit, Babai per guess
                lp = _log2_sum([_log2_binom(k, i) + i * math.log2(pnz) + (k - i) * math.log2(1 - pnz)
                                for i in range(0, w + 1)])
                bits = _log2_sum([lat, max(guess, 0.0)]) - lp - lp_babai
                if best_mitm is None or bits < best_mitm["bits"]:
                    best_mitm = dict(bits=bits, k=k, w=w, beta=beta, guess_bits=guess,
                                     log2_success=lp, log2_babai=lp_babai)
    return dict(drop=best_drop, mitm=best_mitm)


def ordered_dual_hybrid(n: int, logq: float, sec: dict, sigma_e: float, coeff: float, aut_bits: float,
                        sample_cap: int | None, quantum_search: bool = False) -> dict:
    """Probability-ordered dual hybrid (ePrint 2026/2117, third ingredient): guess g secret coordinates
    by enumerating the exact share-sum distribution in decreasing probability until the list holds mass
    P, and distinguish each candidate with one set of dual vectors on the remaining n - g coordinates
    (the dual vectors depend only on A, so one reduction serves every candidate). With N candidates the
    union bound needs max(1, ln N) / eps^2 dual vectors; guessing costs one inner product per
    (candidate, vector), less the orbit credit `aut_bits`; total cost / P, minimised over (g, beta, P).
    `quantum_search` replaces N by sqrt(N) (Grover over the candidate list). P = p_0^g with N = 1 is
    the drop-zeros hybrid with the dual as its lattice step."""
    pmf = sec["pmf"]
    sigma_s = math.sqrt(sec["var"])
    nu = sigma_s / sigma_e
    p_grid = [-0.01, -0.02, -0.05] + [-0.1 * i for i in range(1, 20)] + [-0.5 * i for i in range(4, 40)] \
        + [-1.0 * i for i in range(20, 121)]
    g_grid = list(range(0, min(160, n - 64), 4)) + list(range(160, n - 64, max(8, n // 64)))
    best = None
    for g in g_grid:
        nr = n - g
        curve = ordered_guess_curve(g, pmf, p_grid) if g else {lp: 0.0 for lp in p_grid}
        pts = sorted(curve.items(), reverse=True)
        g_best = None
        for beta in range(40, 3000, 2):
            ld = math.log(delta_0(beta))
            a = nr * (logq + math.log(nu))
            if a <= 0:
                continue
            d = max(nr + 1, int(math.sqrt(a / ld)))
            if sample_cap is not None:
                d = min(d, nr + sample_cap)
            log_x = math.log(sigma_e) + (d * ld + a / d - logq)
            if log_x > 300.0:
                continue
            x = math.exp(log_x)
            log2_inv_eps2 = (4 * math.pi ** 2 * x * x) / LN2
            if g_best is not None and coeff * beta > g_best["bits"]:
                break
            for lp, ln in pts:
                lnvec = log2_inv_eps2 + math.log2(max(1.0, ln * LN2))
                lat = coeff * beta + max(0.0, lnvec - SIEVE_VECTORS * beta)
                guess = max((0.5 * ln if quantum_search else ln) - aut_bits, 0.0) + lnvec
                bits = _log2_sum([lat, guess]) - lp
                if g_best is None or bits < g_best["bits"]:
                    g_best = dict(bits=bits, g=g, beta=beta, d=d, log2_success=lp, log2_candidates=ln,
                                  log2_dual_vectors=lnvec, lattice_bits=lat, guess_bits=guess)
        if g_best and (best is None or g_best["bits"] < best["bits"]):
            best = g_best
        if best is not None and g_best is not None and g_best["bits"] > best["bits"] + 6:
            break
    return best


def arora_ge(n: int, support: int, sample_cap: int | None = None) -> dict:
    """Arora-Ge over `|supp(e)| = support`: linearise the degree-`support` equations (`C(n + D, D)` samples).

    Under a per-key sample cap below that count, charge XL instead: the smallest degree `D >= support` at
    which `cap * C(n + D - support, D - support)` products reach the `C(n + D, D)` monomials (independence
    assumed, which favours the attacker), at `M^omega` for that monomial count."""
    deg = support
    lm = _log2_binom(n + deg, deg)
    out = dict(degree=deg, log2_monomials=lm, log2_samples_needed=lm,
               bits_omega_2_37=2.37 * lm, bits_omega_2_81=2.807 * lm, sample_cap=sample_cap, xl=None)
    if sample_cap is not None and sample_cap < 2:
        raise ValueError(f"sample_cap {sample_cap} < 2: no XL degree is ever reached")
    if sample_cap is not None and math.log2(sample_cap) < lm:
        lc = math.log2(sample_cap)
        # C(n + D, D) / C(n + D - deg, D - deg) -> 1 as D grows, so a cap >= 2 always reaches a degree.
        D = next(D for D in itertools.count(deg) if lc + _log2_binom(n + D - deg, D - deg) >= _log2_binom(n + D, D))
        lxm = _log2_binom(n + D, D)
        out.update(xl=dict(degree=D, log2_monomials=lxm), bits_omega_2_37=2.37 * lxm, bits_omega_2_81=2.807 * lxm)
    return out


def henbane(ps: dict) -> dict:
    aut_override = ps.get("aut_order")
    if aut_override is not None:
        n = ps["n"]
        sec = ps["secret"]
        pnz = sec["p_nonzero"]
        coll = (1 - pnz) ** 2 + 2 * (pnz / 2) ** 2
        fixed = {"order_2": (n // 2) * math.log2(coll)}
        return dict(
            applicable=True,
            aut_order=aut_override, aut_bits=math.log2(aut_override),
            lattice_rank=n, ambient_rank=n,
            rank_matches_n=True,
            log2_prob_secret_in_proper_fixed_subring=fixed,
            note=("power-of-two cyclotomic ring Z[X]/(X^n + 1) with |Aut(R)| = 2n (Galois group Z_{2n}*); "
                  "orbit-reduced search credits log2(2n) bits to every exhaustive component"),
        )
    ny = ps.get("ny")
    if ny is None:
        return dict(applicable=False, reason="plain LWE: no ring automorphisms")
    aut = 18 * ny  # Gal(Q(zeta_127)^H / Q) = Z_18 times Gal(Q(zeta_{2 ny}) / Q) of order ny
    # Z_18 acts on the 18 Gaussian periods by cyclic shift; a secret fixed by the order-p
    # subgroup is constant on its 18/p-element orbits: P = (sum_x Pr[x]^2)^((18 - 18/p) * ny).
    sec = ps["secret"]
    pnz = sec["p_nonzero"]
    coll = (1 - pnz) ** 2 + 2 * (pnz / 2) ** 2
    fixed = {}
    for p in (2, 3):
        orbits = 18 // p
        fixed[f"order_{p}"] = (18 - orbits) * ny * math.log2(coll)
    return dict(
        applicable=True,
        aut_order=aut, aut_bits=math.log2(aut),
        lattice_rank=18 * ny, ambient_rank=126 * ny,
        rank_matches_n=(18 * ny == ps["n"]),
        log2_prob_secret_in_proper_fixed_subring=fixed,
        note=("security is charged at rank 18*ny (the fixed subring's Z-rank), never at the ambient 126*ny; "
              "orbit-reduced search credits log2|Aut| bits to every exhaustive component"),
    )


def cks26(ps: dict) -> dict:
    q = ps["q"]
    t = ps["plaintext"]["t"]
    delta = ps["plaintext"]["delta"]
    out = dict(q=q, t=t, delta=delta, threshold_decryption=ps["threshold_decryption"])
    if t is not None:
        out.update(q_mod_t=q % t, divisible=(q % t == 0))
    elif delta is not None:
        out.update(q_mod_delta=q % delta, divisible=(q % delta == 0),
                   residue_bits=math.log2(q % delta) if q % delta else None)
    else:
        out.update(divisible=None,
                   prime_modulus=(q in (P61, Q_STREAM58, P_AUX_STREAM)),
                   note="no Delta fixed at the parameter level; a prime q admits no Delta in (1, q) with Delta | q")
    if out.get("divisible") is False and ps["threshold_decryption"]:
        out["flag"] = "IND-CPA-D imperfect-scaling bias nonzero under threshold decryption"
    return out


# ---------------------------------------------------------------------------------------

def evaluate(ps: dict) -> dict:
    t0 = time.time()
    n, q = ps["n"], ps["q"]
    logq = math.log(q)
    sigma_s = math.sqrt(ps["secret"]["var"])
    sigma_e = math.sqrt(ps["error"]["var"])
    hb = henbane(ps)
    aut_bits = hb.get("aut_bits", 0.0)
    primal = primal_usvp(n, logq, sigma_s, sigma_e, use_cn11=True)
    dual_c = dual_attack(n, logq, sigma_s, sigma_e, CLASSICAL)
    dual_q = dual_attack(n, logq, sigma_s, sigma_e, QUANTUM)
    hyb_c = hybrid_attacks(n, logq, ps["secret"], sigma_e, CLASSICAL, aut_bits)
    cap = ps.get("sample_cap")
    hyb_c["ordered_dual"] = ordered_dual_hybrid(n, logq, ps["secret"], sigma_e, CLASSICAL, aut_bits, cap)
    hyb_q = dict(ordered_dual=ordered_dual_hybrid(n, logq, ps["secret"], sigma_e, QUANTUM, aut_bits, cap,
                                                   quantum_search=True))
    ag = arora_ge(n, ps["error"]["support"], cap)
    cands = {
        "primal_usvp": primal.get("classical_bits"),
        "dual": dual_c["bits"],
        "hybrid_drop": (hyb_c["drop"] or {}).get("bits"),
        "hybrid_mitm": (hyb_c["mitm"] or {}).get("bits"),
        "hybrid_ordered_dual": (hyb_c["ordered_dual"] or {}).get("bits"),
        "arora_ge_omega_2_37": ag["bits_omega_2_37"],
    }
    cands = {k: v for k, v in cands.items() if v is not None}
    best = min(cands, key=cands.get)
    lattice_only = {k: v for k, v in cands.items() if not k.startswith("arora")}
    best_lat = min(lattice_only, key=lattice_only.get)
    return dict(
        name=ps["name"], source=ps["source"], ring=ps["ring"], note=ps.get("note"),
        n=n, log2_q=math.log2(q), q=q,
        secret=ps["secret"], error=ps["error"],
        log2_q_over_sigma_e=math.log2(q / sigma_e),
        primal_usvp=primal,
        dual=dict(classical=dual_c, quantum=dual_q),
        hybrid=dict(classical=hyb_c, quantum=hyb_q),
        arora_ge=ag,
        henbane_2026_1460=hb,
        cks26_2026_2546=cks26(ps),
        summary=dict(
            best_attack=best, classical_bits=cands[best],
            best_lattice_attack=best_lat, lattice_classical_bits=lattice_only[best_lat],
            lattice_quantum_bits_primal=primal.get("quantum_bits"),
            lattice_quantum_bits=min(v for v in (primal.get("quantum_bits"), dual_q["bits"],
                                                 (hyb_q["ordered_dual"] or {}).get("bits")) if v is not None),
            arora_ge_samples_log2=ag["log2_samples_needed"],
            meets_128_classical_lattice=lattice_only[best_lat] >= 128,
        ),
        seconds=time.time() - t0,
    )


def self_checks() -> dict:
    """Reproduce known reference points so a regression in the models is visible."""
    out = {}
    # delta_0 sanity: BKZ-2.0 folklore values.
    out["delta0_beta100"] = delta_0(100)
    out["delta0_beta400"] = delta_0(400)
    # Kyber-512 module-LWE as LWE(n=512, q=3329, eta=3 secret var 1.5, e var 1.5):
    # lattice-estimator primal uSVP beta ~ 403-406 (Core-SVP ~118 classical).
    k512 = primal_usvp(512, math.log(3329), math.sqrt(1.5), math.sqrt(1.5), use_cn11=True)
    out["kyber512_primal_beta"] = k512["beta"]
    out["kyber512_primal_beta_gsa"] = k512["beta_gsa"]
    # HE-standard 128-bit row: n = 4096, log q = 109, ternary s, sigma = 3.2.
    he = primal_usvp(4096, 109 * LN2, math.sqrt(2.0 / 3.0), 3.2, use_cn11=True)
    out["he_std_4096_109_primal_bits"] = he["classical_bits"]
    return out


def findings(results: list[dict]) -> list[str]:
    out = []
    for r in results:
        s = r["summary"]
        if s["lattice_classical_bits"] < 128:
            out.append(f"{r['name']}: best lattice attack ({s['best_lattice_attack']}) costs 2^{s['lattice_classical_bits']:.1f} "
                       f"Core-SVP classical (< 128)")
        ag = r["arora_ge"]
        if ag["bits_omega_2_37"] < 128:
            out.append(f"{r['name']}: Arora-Ge linearisation over |supp(e)| = {ag['degree']} costs 2^{ag['bits_omega_2_37']:.1f} "
                       f"(omega = 2.37) given 2^{ag['log2_samples_needed']:.1f} known-plaintext samples under one secret")
        c = r["cks26_2026_2546"]
        if c.get("flag"):
            out.append(f"{r['name']}: CKS26 {c['flag']} (q mod Delta = {c.get('q_mod_delta')})")
    return out


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(here, "results", "concrete_lattice_security.json")
    t0 = time.time()
    checks = self_checks()
    results = [evaluate(ps) for ps in param_sets()]
    doc = dict(
        estimator="validation/concrete_lattice_estimator.py",
        cost_model=dict(classical="0.292*beta", quantum="0.257*beta", sieve_vectors="2^(0.2075*beta)"),
        bkz_simulator="Chen-Nguyen CN11 (45-dim HKZ tail, fpylll recurrence) from the LLL Z-shape, <= 64 tours; GSA reported alongside",
        reference_checks=checks,
        findings=findings(results),
        parameter_sets=results,
        seconds=time.time() - t0,
    )
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as fh:
        json.dump(doc, fh, indent=2, sort_keys=False)
        fh.write("\n")
    for r in results:
        s = r["summary"]
        print(f"{r['name']:46s} log2q={r['log2_q']:6.2f}  lattice={s['lattice_classical_bits']:7.1f} ({s['best_lattice_attack']})"
              f"  quantum={s['lattice_quantum_bits']:7.1f}"
              f"  AG={r['arora_ge']['bits_omega_2_37']:7.1f} (2^{r['arora_ge']['log2_samples_needed']:.1f} samples)")
    print("reference:", json.dumps(checks))
    print("wrote", out_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
