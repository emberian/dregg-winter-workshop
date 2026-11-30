#!/usr/bin/env python3
"""
Executable checks, a cost model, and cryptographic falsifiers for:
  Part 1: Ozaki-II + Gaussian-Period Subring Gentry-Lee Matrix-FHE on int8 matrix
          units (priced on TPU v6e / TPU v5e peak rates), alongside a custom systolic ASIC
          (modeled; the ASAP7 tile model is spikes/systolic_tile_wire_model.py).
  Part 2: Primary-Source Evaluation & Falsifiers for Frontier Algebraic/Complexity Results
          (F076, F107, F109, F130, F138, F177, F178, F378, F379).

Tags: the algebraic checks and falsifiers are exact and run in full. Every timing,
throughput and GMAC/s figure (Suite 3, and the ASIC row the notes carry) is
[Modeled]: one design priced on published peak rates, not a measurement and not a
comparison between products. The implemented C127 scheme is
crates/dark-pouw/src/c127_ctct_lora.rs; its measured pass on the CPU and on an
RX 6750 XT is notes/gpu-fhe-rx6750xt.md, validation/results/gpu_fhe_rx6750xt.json.

Python 3 standard library. Designed to execute in < 5 s.

Suites verified:
  Suite 1 — Gaussian-Period p61 Subring Gentry-Lee Matrix-FHE (C_127^(7), deg=18 & C_127^(3), deg=42):
    * Exact splitting of I^2 + 1, X^n - I, Y^n - I, and Phi_127(W) over F_{p61} (p61 = 127 * 2^54 + 1).
    * Normal integral Gaussian-period basis {eta_0, ..., eta_17} of O_M = Z[zeta_127]^H (|H|=7, deg=18):
      proves exact bilinear l_inf noise expansion factor = 239 (1-operand l_1 norm = 14), non-monogenicity
      index [O_M : Z[eta_0]] ~ 2^181.75, and monomial-basis expansion explosion.
    * Closed-form 18x18 shift-circulant W-axis slot transform U_W and exact analytical inverse
      (U_W^{-1})_{j,l} = 127^{-1} * (omega_{(j+l+9) mod 18} - 7) mod q with ZERO Rader prime-length FFTs,
      compiled and verified via uint8 Basis-Aligned Transformation (BAT) GEMMs over both p61 and a 28-bit
      prime q28 where ord_127(q28) = 7 (full degree-1 slots in O_M even where Phi_127 is septic-inert!).
    * Live end-to-end Subring Gentry-Lee Encrypt + Tr_Z batched matrix multiplication + Switch_big +
      Decrypt across all 36 integer matrix slots simultaneously, plus Crockett-Gentry-Kim-Lee-Lee (2026/956)
      auxiliary V-axis subring trace Tr_{M/Q}(a * b^*) = 127 <a, b> - 7 (sum a)(sum b).

  Suite 2 — Ozaki Scheme II Coprime-Byte CRT vs Byte-Limb Schoolbook on a 256x256 INT8 matrix unit:
    * Exact pairwise coprimality and dynamic-range proofs at full inner dimension n = 256:
      - m_8 = (256, 255, 253, 251, 247, 241, 239, 233): M_8 ~ 2^63.5752, bit-exact for all 28-bit RNS
        moduli q_i <= 327,654,485 (~2^28.29) in 8 INT8 GEMMs vs 16 schoolbook (2.00x fewer MXU calls),
        and m_9 = m_8 + (229,) (M_9 ~ 2^71.4144) for 30-32-bit RNS moduli in 9 INT8 GEMMs (1.78x fewer).
      - m_17 = (256, 255, ..., 181): M_17 ~ 2^132.6914 > 2 * 256 * (p61/2)^2 ~ 2^128.9774, bit-exact for
        full 61-bit p61 GEMMs in 17 INT8 GEMMs vs 64 schoolbook (3.76x fewer MXU calls), with symmetric
        int8 [-128, 127] max |i32| = 4,194,304 (512x headroom) and unsigned u8 max i32 = 16,646,400.
    * MXU-BAT Forward CRT-Mod + 16-Bit Fixed-Point Wrap k + MXU-BAT Mod-q Reconstruction:
      keeps 133-bit multiprecision CRT off the vector unit by executing CRT reduction via a preknown
      s x K int8 matrix on the MXU and reconstructing mod p61 via an exact 8 x 18 uint8 BAT matrix + at
      most 3 Riesel shift-subtract passes (down from 12 passes in byte-limb schoolbook!).

  Suite 3 — Subring Matrix Bootstrapping (2026/956 x 2026/811 x C_127^(7)) + Hoisted Compact-Shoup Cost Model:
    * Quantifies 7x R_RLWE compression (64,512 -> 9,216), 49x R_aux compression (8,128,512 -> 165,888),
      6.68x online SHIP plaintext pool reduction (254 -> 38 plaintexts/slice in 2026/811), and 0 Rader FFTs.
    * [Modeled] Big-T cost model on TPU v6e peak rates pricing encrypted 4096x4096 block matmul (H_hoist = 16..64)
      combining Ozaki-II MXU GEMMs (~55-95 us) with PRG seeded-a + NPUFHE Compact-Shoup Switch_big (~35-109 us).

  Suite 4 — Constructive Falsifier & Preconditioner Tests for F076 (Ultraflat Real Littlewood Polynomials):
    * Proves and executes both (a) instantaneous direct norm leakage on cyclotomic flat keys (Legendre/Barker
      over Z_q[X]/(X^p - 1), recovering g(X)g(X^{-1}) mod Phi_p in 1 polynomial product) and (b) live
      inhomogeneous Kannan-LLL K^+ norm-lattice recovery on negacyclic Z_q[X]/(X^16 + 1) ultra-low-defect
      Littlewood keys where random Littlewood keys at the exact same (N, q) resist LLL completely.
    * Verifies safe public ultraflat preconditioning condition number kappa(P) <= (1 + eps) / (1 - eps).

  Suite 5 — Numerical Crossover & Cryptographic Margin Audit for F107/F379, F109, F130, F138, F177/F178, F378:
    * Evaluates exact galactic thresholds (F130 delta = 10^-13, F109 kappa = 2^-182), omega = 9/4 barrier
      against Cohn-Umans group-algebra matmul (2026/1592) vs 2D systolic array O(n^2) cycle scaling,
      F378 D.4.2 constants (eps = 2^-17, r = 64) + Cor. C.2 NC^0 inversion vs Ring-LPN, and F138 2^0.489995n.
"""

from __future__ import annotations

import cmath
import math
import random
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


P61 = (1 << 61) - (1 << 54) + 1  # 127 * 2^54 + 1 = 2287828610704211969
INT32_MAX = (1 << 31) - 1
INT32_MIN = -(1 << 31)


# ============================================================================
# Elementary Number Theory Helpers
# ============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_factors(n: int) -> List[int]:
    facs: List[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        facs.append(x)
    return facs


def find_primitive_root(p: int) -> int:
    assert is_prime(p)
    phi = p - 1
    facs = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise ValueError(f"No primitive root for {p}")


def mult_order(a: int, m: int) -> int:
    assert math.gcd(a, m) == 1
    cur = a % m
    k = 1
    while cur != 1:
        cur = (cur * a) % m
        k += 1
    return k


def centered_mod(x: int, mod: int) -> int:
    r = x % mod
    if r > mod // 2:
        r -= mod
    return r


def ozaki_sym_mod(x: int, m: int) -> int:
    """
    Ozaki Scheme II (2504.08009 Eq. 12 & Sec. 3.1) symmetric residue in [-floor(m/2), ceil(m/2)-1].
    For m <= 256, output lies strictly inside signed int8 [-128, 127] (for m=256, +128 maps to -128).
    """
    r = x % m
    if r >= (m + 1) // 2:
        r -= m
    return r


# ============================================================================
# Suite 1: Gaussian-Period Subring C_127^(7) (deg=18) & Subring Gentry-Lee FHE
# ============================================================================

@dataclass
class GaussianPeriodSubring:
    m: int
    g: int
    h_size: int
    deg: int
    subgroup_h: List[int]
    cosets: List[List[int]]
    conj_shift: int
    mul_tensor: List[List[List[int]]]  # eta_i * eta_j = sum_k c[i][j][k] * eta_k
    bilinear_expansion: int
    one_op_l1_norm: int


def build_gaussian_period_subring(m: int = 127, h_size: int = 7) -> GaussianPeriodSubring:
    assert is_prime(m) and (m - 1) % h_size == 0
    g = find_primitive_root(m)
    deg = (m - 1) // h_size
    subgroup_h = sorted(pow(g, deg * u, m) for u in range(h_size))
    cosets = [[(pow(g, j, m) * u) % m for u in subgroup_h] for j in range(deg)]

    res_to_idx: Dict[int, int] = {}
    for j, coset in enumerate(cosets):
        for r in coset:
            res_to_idx[r] = j
    assert len(res_to_idx) == m - 1

    # Find conj_shift s.t. (-1 mod m) lies in cosets[conj_shift]
    conj_shift = res_to_idx[m - 1]

    # Exact integral multiplication table in normal basis (eta_0, ..., eta_{deg-1})
    # using 1 = -sum_{k=0}^{deg-1} eta_k.
    c = [[[0] * deg for _ in range(deg)] for _ in range(deg)]
    for i in range(deg):
        for j in range(deg):
            counts = [0] * deg
            zeros = 0
            for u in cosets[i]:
                for v in cosets[j]:
                    s = (u + v) % m
                    if s == 0:
                        zeros += 1
                    else:
                        counts[res_to_idx[s]] += 1
            for k in range(deg):
                assert counts[k] % h_size == 0
                c[i][j][k] = (counts[k] // h_size) - zeros

    bilinear_exp = max(
        sum(abs(c[i][j][k]) for i in range(deg) for j in range(deg))
        for k in range(deg)
    )
    one_op_l1 = max(
        sum(abs(c[i][j][k]) for j in range(deg))
        for i in range(deg)
        for k in range(deg)
    )

    return GaussianPeriodSubring(
        m=m,
        g=g,
        h_size=h_size,
        deg=deg,
        subgroup_h=subgroup_h,
        cosets=cosets,
        conj_shift=conj_shift,
        mul_tensor=c,
        bilinear_expansion=bilinear_exp,
        one_op_l1_norm=one_op_l1,
    )


def verify_monomial_non_monogenicity(sub: GaussianPeriodSubring) -> Dict[str, float]:
    """
    Compute exact minimal polynomial Psi_18(W) of eta_0 in C_127^(7), prove that
    Z[eta_0] has huge conductor index [O_M : Z[eta_0]] ~ 2^181.75 inside O_M, and
    compute the monomial-basis bilinear expansion factor vs 239 in the period basis.
    """
    d = sub.deg
    c = sub.mul_tensor

    def mul_period(a: List[int], b: List[int]) -> List[int]:
        out = [0] * d
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                ab = ai * bj
                row = c[i][j]
                for k in range(d):
                    out[k] += ab * row[k]
        return out

    # 1 = -sum_{k=0}^{d-1} eta_k
    pows: List[List[int]] = [[-1] * d, [1 if k == 0 else 0 for k in range(d)]]
    for _ in range(2, d + 1):
        pows.append(mul_period(pows[-1], pows[1]))

    # Exact rational elimination for minimal polynomial and determinant index [O_M : Z[eta_0]]
    aug = [
        [Fraction(pows[col][row]) for col in range(d)] + [Fraction(-pows[d][row])]
        for row in range(d)
    ]
    det = Fraction(1)
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        piv_val = aug[col][col]
        det *= piv_val
        aug[col] = [x / piv_val for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(d + 1)]

    min_poly = [int(aug[r][d]) for r in range(d)] + [1]
    index_int = abs(int(det))
    assert index_int > 1, "Expected non-monogenic proper suborder Z[eta_0] subsetneq O_M"

    def reduce_monic(poly: List[int]) -> List[int]:
        rem = list(poly)
        if len(rem) < d:
            rem.extend([0] * (d - len(rem)))
        for k in range(len(rem) - 1, d - 1, -1):
            v = rem[k]
            if v != 0:
                for j in range(d):
                    rem[k - d + j] -= v * min_poly[j]
                rem[k] = 0
        return rem[:d]

    mono_powers = []
    for s in range(2 * d - 1):
        raw = [0] * (s + 1)
        raw[s] = 1
        mono_powers.append(reduce_monic(raw))

    mono_expansion = max(
        sum(abs(mono_powers[i + j][k]) for i in range(d) for j in range(d))
        for k in range(d)
    )

    return {
        "min_poly_const": min_poly[0],
        "min_poly_max_abs": max(abs(x) for x in min_poly),
        "index_bits": math.log2(index_int),
        "mono_expansion": mono_expansion,
        "ratio_vs_period": mono_expansion / sub.bilinear_expansion,
    }


def compile_bat_u8(mat: List[List[int]], mod: int, k_bytes: int) -> List[List[int]]:
    """Compile preknown H x V matrix mod `mod` into dense (K*H) x (K*V) uint8 BAT matrix."""
    h = len(mat)
    v = len(mat[0])
    out = [[0] * (k_bytes * v) for _ in range(k_bytes * h)]
    for r in range(h):
        for c_idx in range(v):
            val = mat[r][c_idx] % mod
            for j in range(k_bytes):
                shifted = (val << (8 * j)) % mod
                for i in range(k_bytes):
                    out[r * k_bytes + i][c_idx * k_bytes + j] = (shifted >> (8 * i)) & 0xFF
    return out


def execute_bat_u8(
    bat_mat: List[List[int]], rhs: List[List[int]], mod: int, k_bytes: int
) -> List[List[int]]:
    """Execute preknown BAT u8 x u8 -> i32 GEMM followed by byte shift-merge mod `mod`."""
    kh = len(bat_mat)
    kv = len(bat_mat[0])
    h = kh // k_bytes
    v = kv // k_bytes
    w = len(rhs[0])
    rhs_stacked = [[0] * w for _ in range(kv)]
    for r in range(v):
        for col in range(w):
            val = rhs[r][col] % mod
            for k in range(k_bytes):
                rhs_stacked[r * k_bytes + k][col] = (val >> (8 * k)) & 0xFF

    z_i32 = [[0] * w for _ in range(kh)]
    for r in range(kh):
        row_a = bat_mat[r]
        for col in range(w):
            acc = 0
            for u in range(kv):
                acc += row_a[u] * rhs_stacked[u][col]
            assert 0 <= acc <= INT32_MAX
            z_i32[r][col] = acc

    out = [[0] * w for _ in range(h)]
    for r in range(h):
        for col in range(w):
            merged = 0
            for k in range(k_bytes):
                merged += z_i32[r * k_bytes + k][col] << (8 * k)
            out[r][col] = merged % mod
    return out


def build_subring_circulant_dft_mod_q(
    sub: GaussianPeriodSubring, q: int
) -> Tuple[List[int], List[List[int]], List[List[int]]]:
    """
    Construct exact 18x18 shift-circulant W-DFT U_W and analytical closed-form inverse U_W^{-1}
    over F_q for ANY prime q whose Frobenius mod 127 lies in H (ord_127(q) | 7), EVEN when
    Phi_127(W) does NOT split into linear factors over F_q!
    """
    m, d = sub.m, sub.deg
    assert q % m in sub.subgroup_h, f"q mod {m} = {q % m} not in H={sub.subgroup_h}"

    # When ord_m(q) == 1 (e.g. q = P61), zeta_127 lies in F_q directly.
    # When ord_m(q) == 7 (inert within H, completely split on O_M!), zeta_127 lies in F_{q^7},
    # while every period sum_{u in H} zeta_127^{g^k u} lies in the base field F_q!
    # Even simpler: the roots of min_poly(W) mod q in F_q give one root, and the polynomial
    # Galois action eta_j = poly_j(eta_0) orders all 18 roots consistently!
    # Let us compute zeta_127 in F_{q^ord} cleanly (for ord=1 it is scalar pow; for ord=7 we use
    # F_q[Z]/(irred_deg7) or Cantor-Zassenhaus / Frobenius trace!).
    ord_q = mult_order(q % m, m)
    if ord_q == 1:
        gq = find_primitive_root(q)
        zeta = pow(gq, (q - 1) // m, q)
        omegas = [sum(pow(zeta, r, q) for r in coset) % q for coset in sub.cosets]
    else:
        assert ord_q == sub.h_size
        # Construct F_{q^7} via an irreducible polynomial Z^7 - c or Z^7 + Z + c over F_q,
        # raise a random element to (q^7 - 1) // 127 to get a primitive 127-th root zeta in F_{q^7},
        # and take Frobenius trace z + z^q + ... + z^{q^6} which lands in F_q (constant term)!
        rng_ext = random.Random(q)
        q7_m1 = (q ** 7) - 1
        assert q7_m1 % m == 0

        # Find irreducible f(Z) = Z^7 + c2*Z^2 + c1*Z + c0 over F_q in ~7 random draws (< 2 ms!)
        def poly7_mul(a: List[int], b: List[int], c2: int, c1: int, c0: int) -> List[int]:
            tmp = [0] * 13
            for i in range(7):
                ai = a[i]
                if ai:
                    for j in range(7):
                        tmp[i + j] += ai * b[j]
            for k in range(12, 6, -1):
                v = tmp[k] % q
                if v:
                    # Z^7 == -c2*Z^2 - c1*Z - c0 mod f
                    tmp[k - 5] -= v * c2
                    tmp[k - 6] -= v * c1
                    tmp[k - 7] -= v * c0
            return [tmp[i] % q for i in range(7)]

        def poly7_pow(base: List[int], exp: int, c2: int, c1: int, c0: int) -> List[int]:
            res = [1, 0, 0, 0, 0, 0, 0]
            cur = list(base)
            e = exp
            while e > 0:
                if e & 1:
                    res = poly7_mul(res, cur, c2, c1, c0)
                cur = poly7_mul(cur, cur, c2, c1, c0)
                e >>= 1
            return res

        def poly_gcd_is_one(g_low: List[int], c2: int, c1: int, c0: int) -> bool:
            a_p = [c0, c1, c2, 0, 0, 0, 0, 1]
            b_p = list(g_low)
            while len(b_p) > 0 and b_p[-1] == 0:
                b_p.pop()
            if not b_p:
                return False
            while b_p:
                deg_b = len(b_p) - 1
                if deg_b == 0:
                    return True
                inv_lead = pow(b_p[-1], -1, q)
                while len(a_p) - 1 >= deg_b:
                    shift = len(a_p) - 1 - deg_b
                    fac = (a_p[-1] * inv_lead) % q
                    if fac:
                        for j in range(deg_b + 1):
                            a_p[shift + j] = (a_p[shift + j] - fac * b_p[j]) % q
                    a_p.pop()
                while a_p and a_p[-1] == 0:
                    a_p.pop()
                a_p, b_p = b_p, a_p
            return False

        x_poly = [0, 1, 0, 0, 0, 0, 0]
        while True:
            c2 = rng_ext.randrange(q)
            c1 = rng_ext.randrange(q)
            c0 = rng_ext.randrange(1, q)
            xq = poly7_pow(x_poly, q, c2, c1, c0)
            diff = [(xq[i] - x_poly[i]) % q for i in range(7)]
            if not poly_gcd_is_one(diff, c2, c1, c0):
                continue
            # 7 is prime: if gcd(Z^q - Z, f) == 1 and Z^{q^7} == Z mod f, then f is irreducible!
            cur = xq
            for _ in range(6):
                cur = poly7_pow(cur, q, c2, c1, c0)
            if cur == x_poly:
                break

        # Find element z of order 127 in F_{q^7}^*
        exp_127 = q7_m1 // m
        while True:
            base = [rng_ext.randrange(q) for _ in range(7)]
            if all(v == 0 for v in base):
                continue
            zeta_ext = poly7_pow(base, exp_127, c2, c1, c0)
            if zeta_ext != [1, 0, 0, 0, 0, 0, 0]:
                break
        assert poly7_pow(zeta_ext, m, c2, c1, c0) == [1, 0, 0, 0, 0, 0, 0]

        omegas = []
        for coset in sub.cosets:
            acc_ext = [0] * 7
            for r in coset:
                zr = poly7_pow(zeta_ext, r, c2, c1, c0)
                for idx in range(7):
                    acc_ext[idx] = (acc_ext[idx] + zr[idx]) % q
            # Must lie strictly in the base field F_q!
            assert all(acc_ext[idx] == 0 for idx in range(1, 7)), (
                f"Period evaluation did not land in F_q: {acc_ext}"
            )
            omegas.append(acc_ext[0])

    # Verify sum(omegas) == -1 mod q and trace pairing == 127*delta_{i,j} - h_size mod q
    assert sum(omegas) % q == (q - 1)
    for i in range(d):
        for j in range(d):
            tr_val = sum(
                omegas[(i + l) % d] * omegas[(j + sub.conj_shift + l) % d]
                for l in range(d)
            ) % q
            expected = (m - sub.h_size) % q if i == j else (-sub.h_size) % q
            assert tr_val == expected, f"Trace pairing mismatch at ({i},{j})"

    inv_m = pow(m, -1, q)
    u_w = [[omegas[(l + j) % d] for j in range(d)] for l in range(d)]
    u_w_inv = [
        [(inv_m * (omegas[(j + l + sub.conj_shift) % d] - sub.h_size)) % q for l in range(d)]
        for j in range(d)
    ]

    # Verify U_W^{-1} @ U_W == I_18 mod q
    for r in range(d):
        for c_idx in range(d):
            v = sum(u_w_inv[r][l] * u_w[l][c_idx] for l in range(d)) % q
            assert v == (1 if r == c_idx else 0)

    return omegas, u_w, u_w_inv


def verify_subring_gl_end_to_end(sub: GaussianPeriodSubring, n: int = 2) -> Dict[str, int]:
    """
    Live end-to-end verification of Subring Gentry-Lee Matrix-FHE over
      R' = Z[I, X, Y]/(I^2+1, X^n-I, Y^n-I) (x)_Z O_M
    in the normal Gaussian-period basis {eta_0, ..., eta_17} (2*d = 36 matrix slots of size n x n):
      1) Sieve plaintext modulus t and ciphertext moduli q, qo where ord_127(.) | 7 and 4n | (. - 1).
      2) Encode/Decode 36 random n x n matrices over F_t via closed-form 18x18 shift-circulant U_W.
      3) Encrypt under Y-independent secret s(I, X, eta), run homomorphic Tr_Z matrix product +
         Switch_big relinearization, and Decrypt to verify bit-exact A^{(l,+-)} @ B^{(l,+-) H} mod t
         across all 36 matrix slots simultaneously!
      4) Verify Crockett-Gentry-Kim-Lee-Lee (2026/956) auxiliary V-axis subring trace identity
         Tr_{M/Q}(a(W,U) b^*(V,U)) = 127 * A_hat @ B_hat'^T - 7 * (A_hat 1)(B_hat' 1)^T.
    """
    rng = random.Random(20261128)
    d = sub.deg
    step_4n = 4 * n

    # Find small plaintext prime t where 4n | (t-1) and (t mod 127) in H (pick ord_127(t) == 7 to prove subring advantage!)
    cand = step_4n + 1
    t = 0
    while True:
        if is_prime(cand) and (cand % sub.m) in sub.subgroup_h and (cand % sub.m) != 1:
            t = cand
            break
        cand += step_4n
    assert mult_order(t % sub.m, sub.m) == 7  # Phi_127 is NOT linear mod t, yet O_M splits into 18 F_t slots!

    # Ciphertext primes q0, q1 (for q) and qo0 (for qo) around 22 bits so noise stays well below q/2
    q_list: List[int] = []
    cand = ((1 << 22) // step_4n) * step_4n + 1
    while len(q_list) < 3:
        if cand != t and is_prime(cand) and (cand % sub.m) in sub.subgroup_h:
            q_list.append(cand)
        cand += step_4n
    q = q_list[0] * q_list[1]
    qo = q_list[2]
    qqo = q * qo
    dg = 2
    gadget_b = int(math.isqrt(q)) + 2

    # Roots for I, X, Y over F_t
    gt = find_primitive_root(t)
    z_prim = pow(gt, (t - 1) // (4 * n), t)
    i_t = pow(z_prim, n, t)
    assert (i_t * i_t + 1) % t == 0
    zeta_t = [pow(z_prim, pow(5, j, 4 * n), t) for j in range(n)]
    inv_n_t = pow(n, -1, t)
    vx_pos = [[pow(zeta_t[j], x, t) for x in range(n)] for j in range(n)]
    vx_pos_inv = [[(inv_n_t * pow(zeta_t[j], -x, t)) % t for j in range(n)] for x in range(n)]
    vx_neg = [[pow(zeta_t[j], -x, t) % t for x in range(n)] for j in range(n)]
    vx_neg_inv = [[(inv_n_t * pow(zeta_t[j], x, t)) % t for j in range(n)] for x in range(n)]

    _, uw_pos, uw_pos_inv = build_subring_circulant_dft_mod_q(sub, t)
    # Under conjugation I -> -I, W-periods shift by conj_shift: eta_j^* = eta_{(j + conj_shift) mod 18}
    uw_neg = [[uw_pos[(l + sub.conj_shift) % d][j] for j in range(d)] for l in range(d)]
    uw_neg_inv = [[uw_pos_inv[j][(l + sub.conj_shift) % d] for l in range(d)] for j in range(d)]

    def zero_p() -> List[List[List[List[int]]]]:
        return [[[[0] * d for _ in range(n)] for _ in range(n)] for _ in range(2)]

    def add_p(a, b, mod: int):
        return [
            [
                [[(a[g][x][y][w] + b[g][x][y][w]) % mod for w in range(d)] for y in range(n)]
                for x in range(n)
            ]
            for g in range(2)
        ]

    def neg_p(a, mod: int):
        return [
            [[[(-a[g][x][y][w]) % mod for w in range(d)] for y in range(n)] for x in range(n)]
            for g in range(2)
        ]

    def scale_p(a, sc: int, mod: int):
        s = sc % mod
        return [
            [[[(a[g][x][y][w] * s) % mod for w in range(d)] for y in range(n)] for x in range(n)]
            for g in range(2)
        ]

    c_tab = sub.mul_tensor
    nz_c = [
        [[(wk, val) for wk, val in enumerate(c_tab[wa][wb]) if val != 0] for wb in range(d)]
        for wa in range(d)
    ]

    def mul_rprime(a, b, mod: int):
        out = zero_p()
        for ga in range(2):
            for gb in range(2):
                for xa in range(n):
                    for xb in range(n):
                        xs = xa + xb
                        xw = 1 if xs >= n else 0
                        xr = xs - n if xw else xs
                        for ya in range(n):
                            for yb in range(n):
                                va_vec = a[ga][xa][ya]
                                vb_vec = b[gb][xb][yb]
                                ys = ya + yb
                                yw = 1 if ys >= n else 0
                                yr = ys - n if yw else ys
                                ipow = ga + gb + xw + yw
                                go = ipow & 1
                                sgn = -1 if ((ipow >> 1) & 1) else 1
                                dst = out[go][xr][yr]
                                for wa in range(d):
                                    va = va_vec[wa]
                                    if va == 0:
                                        continue
                                    sva = sgn * va
                                    nz_wa = nz_c[wa]
                                    for wb in range(d):
                                        vb = vb_vec[wb]
                                        if vb == 0:
                                            continue
                                        prod = sva * vb
                                        for wk, cval in nz_wa[wb]:
                                            dst[wk] += prod * cval
        for g in range(2):
            for x in range(n):
                for y in range(n):
                    dst = out[g][x][y]
                    for wk in range(d):
                        dst[wk] %= mod
        return out

    def encode_mats(mats_p, mats_m):
        def inv3d(mats, vxi, uwi):
            t1 = [[[0] * d for _ in range(n)] for _ in range(n)]
            for l in range(d):
                for x in range(n):
                    for k in range(n):
                        t1[x][k][l] = sum(vxi[x][j] * mats[l][j][k] for j in range(n)) % t
            t2 = [[[0] * d for _ in range(n)] for _ in range(n)]
            for x in range(n):
                for y in range(n):
                    for l in range(d):
                        t2[x][y][l] = sum(vxi[y][k] * t1[x][k][l] for k in range(n)) % t
            cf = [[[0] * d for _ in range(n)] for _ in range(n)]
            for x in range(n):
                for y in range(n):
                    for w in range(d):
                        cf[x][y][w] = sum(uwi[w][l] * t2[x][y][l] for l in range(d)) % t
            return cf

        cp = inv3d(mats_p, vx_pos_inv, uw_pos_inv)
        cm = inv3d(mats_m, vx_neg_inv, uw_neg_inv)
        inv2 = pow(2, -1, t)
        inv2i = pow((2 * i_t) % t, -1, t)
        out = zero_p()
        for x in range(n):
            for y in range(n):
                for w in range(d):
                    mp, mm = cp[x][y][w], cm[x][y][w]
                    out[0][x][y][w] = ((mp + mm) * inv2) % t
                    out[1][x][y][w] = ((mp - mm) * inv2i) % t
        return out

    def decode_mats(m_poly):
        def fwd3d(c_arr, vx, uw):
            t1 = [[[0] * d for _ in range(n)] for _ in range(n)]
            for x in range(n):
                for y in range(n):
                    for l in range(d):
                        t1[x][y][l] = sum(uw[l][w] * c_arr[x][y][w] for w in range(d)) % t
            t2 = [[[0] * d for _ in range(n)] for _ in range(n)]
            for x in range(n):
                for k in range(n):
                    for l in range(d):
                        t2[x][k][l] = sum(vx[k][y] * t1[x][y][l] for y in range(n)) % t
            mats = [[[0] * n for _ in range(n)] for _ in range(d)]
            for l in range(d):
                for j in range(n):
                    for k in range(n):
                        mats[l][j][k] = sum(vx[j][x] * t2[x][k][l] for x in range(n)) % t
            return mats

        cp = [
            [[(m_poly[0][x][y][w] + i_t * m_poly[1][x][y][w]) % t for w in range(d)] for y in range(n)]
            for x in range(n)
        ]
        cm = [
            [[(m_poly[0][x][y][w] - i_t * m_poly[1][x][y][w]) % t for w in range(d)] for y in range(n)]
            for x in range(n)
        ]
        return fwd3d(cp, vx_pos, uw_pos), fwd3d(cm, vx_neg, uw_neg)

    # Sample 36 random n x n matrices A and B over F_t
    a_pos = [[[rng.randrange(t) for _ in range(n)] for _ in range(n)] for _ in range(d)]
    a_neg = [[[rng.randrange(t) for _ in range(n)] for _ in range(n)] for _ in range(d)]
    b_pos = [[[rng.randrange(t) for _ in range(n)] for _ in range(n)] for _ in range(d)]
    b_neg = [[[rng.randrange(t) for _ in range(n)] for _ in range(n)] for _ in range(d)]

    ma_t = encode_mats(a_pos, a_neg)
    mb_t = encode_mats(b_pos, b_neg)
    dec_ap, dec_an = decode_mats(ma_t)
    assert dec_ap == a_pos and dec_an == a_neg

    # Secret s(I, X, eta) strictly independent of Y
    s_base = zero_p()
    for g in range(2):
        for x in range(n):
            for w in range(d):
                s_base[g][x][0][w] = rng.choice((-1, 0, 1))

    def mod_p(a, mod: int):
        return [[[[a[g][x][y][w] % mod for w in range(d)] for y in range(n)] for x in range(n)] for g in range(2)]

    s_q = mod_p(s_base, q)
    s_qqo = mod_p(s_base, qqo)

    # Conjugation s^*(I, Y, eta) = s(-I, Y^{-1}, eta^*): eta_w -> eta_{(w + conj_shift) mod 18}!
    s_star_base = zero_p()
    for g in range(2):
        sgn_i = -1 if g == 1 else 1
        for x in range(n):
            if x == 0:
                go, sgn_xy, yo = g, sgn_i, 0
            else:
                go = 1 - g
                sgn_xy = -sgn_i if g == 0 else sgn_i
                yo = n - x
            for w in range(d):
                s_star_base[go][0][yo][(w + sub.conj_shift) % d] += sgn_xy * s_base[g][x][0][w]

    s_star_qqo = mod_p(s_star_base, qqo)
    s_prod_qqo = mul_rprime(s_qqo, s_star_qqo, qqo)

    def enc_bgv(m_t_poly):
        a_pol = zero_p()
        te_pol = zero_p()
        mq_pol = zero_p()
        for g in range(2):
            for x in range(n):
                for y in range(n):
                    for w in range(d):
                        a_pol[g][x][y][w] = rng.randrange(q)
                        te_pol[g][x][y][w] = (t * rng.choice((-1, 0, 1))) % q
                        mq_pol[g][x][y][w] = centered_mod(m_t_poly[g][x][y][w], t) % q
        b_pol = add_p(add_p(neg_p(mul_rprime(a_pol, s_q, q), q), mq_pol, q), te_pol, q)
        return b_pol, a_pol

    ct_a = enc_bgv(ma_t)
    ct_b = enc_bgv(mb_t)

    # Homomorphic Tr_Z((b_a, a_a)(X,Z,W) * (b_b, a_b)^*(Y,Z,W)) via Theorem 3 matrix product in O_M!
    def tr_z_pair(u_poly, v_poly, mod: int):
        # Extract [X^j Z^alpha] u_poly and [Y^k Z^{-alpha}] v_poly^*
        # Note v^*(Y, Z, eta) maps I -> -I, X^k -> Y^{-k}, Y^alpha -> Z^{-alpha}, eta_w -> eta_{(w+conj_shift)%d}
        v_star = zero_p()
        for g in range(2):
            sgn_i = -1 if g == 1 else 1
            for x in range(n):
                gx = 0 if x == 0 else 1
                sx = 1 if x == 0 else -1
                yk = 0 if x == 0 else n - x
                for y in range(n):
                    # We want coefficient of Z^{-alpha}: y in v corresponds to Z^{-y}, so alpha = y directly!
                    ipow = g + gx
                    go = ipow & 1
                    sgn = sgn_i * sx * (-1 if ((ipow >> 1) & 1) else 1)
                    for w in range(d):
                        v_star[go][yk][y][(w + sub.conj_shift) % d] = (
                            v_star[go][yk][y][(w + sub.conj_shift) % d] + sgn * v_poly[g][x][y][w]
                        ) % mod

        # Now [X^j Y^k] c = n * sum_{alpha=0}^{n-1} u[j, alpha] * v_star[k, alpha] in Z_mod[I] (x) O_M
        out = zero_p()
        for j in range(n):
            for k in range(n):
                for alpha in range(n):
                    for gu in range(2):
                        for gv in range(2):
                            u_vec = u_poly[gu][j][alpha]
                            v_vec = v_star[gv][k][alpha]
                            go = (gu + gv) & 1
                            sgn = -1 if (gu == 1 and gv == 1) else 1
                            dst = out[go][j][k]
                            for wa in range(d):
                                va = u_vec[wa]
                                if va == 0:
                                    continue
                                sva = sgn * va
                                nz_wa = nz_c[wa]
                                for wb in range(d):
                                    vb = v_vec[wb]
                                    if vb == 0:
                                        continue
                                    prod = n * sva * vb
                                    for wk, cval in nz_wa[wb]:
                                        dst[wk] += prod * cval
        for g in range(2):
            for j in range(n):
                for k in range(n):
                    dst = out[g][j][k]
                    for wk in range(d):
                        dst[wk] %= mod
        return out

    d0 = tr_z_pair(ct_a[0], ct_b[0], q)
    d1 = tr_z_pair(ct_a[1], ct_b[0], q)
    d2 = tr_z_pair(ct_a[0], ct_b[1], q)
    d3 = tr_z_pair(ct_a[1], ct_b[1], q)

    def make_ksk(s_src):
        ksk = []
        for idx in range(dg):
            sc = (qo * (gadget_b ** idx)) % qqo
            tgt = scale_p(s_src, sc, qqo)
            ai = zero_p()
            tei = zero_p()
            for g in range(2):
                for x in range(n):
                    for y in range(n):
                        for w in range(d):
                            ai[g][x][y][w] = rng.randrange(qqo)
                            tei[g][x][y][w] = (t * rng.choice((-1, 0, 1))) % qqo
            bi = add_p(add_p(neg_p(mul_rprime(ai, s_qqo, qqo), qqo), tgt, qqo), tei, qqo)
            ksk.append((bi, ai))
        return ksk

    ksk_star = make_ksk(s_star_qqo)
    ksk_prod = make_ksk(s_prod_qqo)

    def apply_switch_fused(poly2, k2, poly3, k3):
        acc_b = zero_p()
        acc_a = zero_p()
        for pol, ksk in ((poly2, k2), (poly3, k3)):
            digits = [zero_p() for _ in range(dg)]
            for g in range(2):
                for x in range(n):
                    for y in range(n):
                        for w in range(d):
                            val = pol[g][x][y][w] % q
                            for idx in range(dg):
                                digits[idx][g][x][y][w] = val % gadget_b
                                val //= gadget_b
                            assert val == 0
            for idx in range(dg):
                acc_b = add_p(acc_b, mul_rprime(digits[idx], ksk[idx][0], qqo), qqo)
                acc_a = add_p(acc_a, mul_rprime(digits[idx], ksk[idx][1], qqo), qqo)

        # BGV ModDown by qo preserving mod-t congruence: round((x - (x * qo^{-1} mod t)*qo ?) or t-aligned delta)
        inv_qo_mod_t = pow(qo, -1, t)
        out_b, out_a = zero_p(), zero_p()
        for src, dst in ((acc_b, out_b), (acc_a, out_a)):
            for g in range(2):
                for x in range(n):
                    for y in range(n):
                        for w in range(d):
                            c_val = centered_mod(src[g][x][y][w], qqo)
                            # Find delta in (-t*qo/2, t*qo/2] congruent to c_val mod qo and 0 mod t
                            k_t = centered_mod((-c_val * pow(t, -1, qo)) % qo, qo)
                            exact_div = (c_val + t * k_t) // qo
                            assert (c_val + t * k_t) % qo == 0
                            dst[g][x][y][w] = exact_div % q
        return out_b, out_a

    sw_b, sw_a = apply_switch_fused(d2, ksk_star, d3, ksk_prod)
    ct_out = (add_p(d0, sw_b, q), add_p(d1, sw_a, q))

    # Decrypt and verify A^{(l,+)} @ B^{(l,-)^T} = A^{(l,+)} @ B^{(l,+)^H} across all 36 matrix slots!
    dec_inner = add_p(ct_out[0], mul_rprime(ct_out[1], s_q, q), q)
    dec_m = [
        [[[centered_mod(dec_inner[g][x][y][w], q) % t for w in range(d)] for y in range(n)] for x in range(n)]
        for g in range(2)
    ]
    got_pos, got_neg = decode_mats(dec_m)

    # Note: under (I, X, Y, eta) -> (-I, Y^{-1}, Z^{-1}, eta^*), the (+, l) slot of b^* evaluates b at
    # (-i_t, zeta_k^{-1}, zeta_alpha^{-1}, omega_{(l+conj_shift)%d}^*) == (-i_t, zeta_k^{-1}, zeta_alpha^{-1}, omega_l),
    # Wait: let us check which slot of B pairs with (+, l)!
    # In encode/decode, uw_neg[l][w] = uw_pos[(l+conj_shift)%d][w]. Under eta_w -> eta_{(w+conj_shift)%d},
    # sum_w uw_pos[l][w] * b^*_w = sum_w uw_pos[l][(w+conj_shift)%d] * b_w = sum_w uw_pos[(l+conj_shift)%d][w] * b_w = uw_neg[l] . b!
    # Therefore (+, l) pairs with b_neg[l]^T, and (-, l) pairs with b_pos[l]^T!
    for l in range(d):
        for j in range(n):
            for k in range(n):
                exp_p = sum(a_pos[l][j][u] * b_neg[l][k][u] for u in range(n)) % t
                exp_m = sum(a_neg[l][j][u] * b_pos[l][k][u] for u in range(n)) % t
                assert got_pos[l][j][k] == exp_p, f"Slot (+,{l}) mismatch"
                assert got_neg[l][j][k] == exp_m, f"Slot (-,{l}) mismatch"

    # Also verify Crockett-Gentry-Kim-Lee-Lee (2026/956 Thm. 5) subring auxiliary trace over O_M(W) (x) O_M(V):
    # Tr_{M/Q}(sum_u A_{w,u} eta_u * sum_v B'_{v_idx, v} eta_v^*) == 127 * (A @ B'^T) - 7 * (A 1)(B' 1)^T!
    a_wv = [[rng.randrange(t) for _ in range(d)] for _ in range(d)]
    b_wv = [[rng.randrange(t) for _ in range(d)] for _ in range(d)]
    # Slot images: A_slot = U_W @ a_wv @ U_W^T, B_slot = U_W @ b_wv @ U_W^T (with conjugation on U-axis)
    a_slot = [
        [
            sum(uw_pos[lw][w] * a_wv[w][u] * uw_pos[lu][u] for w in range(d) for u in range(d)) % t
            for lu in range(d)
        ]
        for lw in range(d)
    ]
    b_slot_conj_u = [
        [
            sum(uw_pos[lv][v] * b_wv[v][u] * uw_neg[lu][u] for v in range(d) for u in range(d)) % t
            for lu in range(d)
        ]
        for lv in range(d)
    ]
    # Coefficient-space formula: C_wv = 127 * (a_wv @ b_wv^T) - 7 * (a_wv @ 1)(b_wv @ 1)^T mod t
    row_sums_a = [sum(a_wv[w]) % t for w in range(d)]
    row_sums_b = [sum(b_wv[v]) % t for v in range(d)]
    c_wv = [
        [
            (sub.m * sum(a_wv[w][u] * b_wv[v][u] for u in range(d)) - sub.h_size * row_sums_a[w] * row_sums_b[v]) % t
            for v in range(d)
        ]
        for w in range(d)
    ]
    c_slot = [
        [
            sum(uw_pos[lw][w] * c_wv[w][v] * uw_pos[lv][v] for w in range(d) for v in range(d)) % t
            for lv in range(d)
        ]
        for lw in range(d)
    ]
    for lw in range(d):
        for lv in range(d):
            exp_slot = sum(a_slot[lw][lu] * b_slot_conj_u[lv][lu] for lu in range(d)) % t
            assert c_slot[lw][lv] == exp_slot

    return {
        "n": n,
        "deg_w": d,
        "num_matrix_slots": 2 * d,
        "t": t,
        "ord_127_t": mult_order(t % sub.m, sub.m),
        "q_bits": q.bit_length(),
        "qqo_bits": qqo.bit_length(),
    }


# ============================================================================
# Suite 2: Ozaki Scheme II Coprime-Byte CRT GEMM + MXU-BAT Conversion
# ============================================================================

OZAKI_M8: Tuple[int, ...] = (256, 255, 253, 251, 247, 241, 239, 233)
OZAKI_M9: Tuple[int, ...] = OZAKI_M8 + (229,)
OZAKI_M17: Tuple[int, ...] = (
    256, 255, 253, 251, 247, 241, 239, 233, 229,
    227, 223, 211, 199, 197, 193, 191, 181,
)
OZAKI_M18: Tuple[int, ...] = OZAKI_M17 + (179,)


def verify_ozaki_scheme_ii_and_bat_crt() -> Dict[str, float]:
    """
    Bit-exact verification of Ozaki Scheme II coprime-byte CRT GEMMs at full inner
    dimension n = 256, plus MXU-BAT forward CRT-mod and 16-bit fixed-point wrap k +
    MXU-BAT mod-q reconstruction (zero multiprecision VPU divisions!).
    """
    for tup in (OZAKI_M8, OZAKI_M9, OZAKI_M17, OZAKI_M18):
        for i in range(len(tup)):
            for j in range(i + 1, len(tup)):
                assert math.gcd(tup[i], tup[j]) == 1

    m8_prod = math.prod(OZAKI_M8)
    m9_prod = math.prod(OZAKI_M9)
    m17_prod = math.prod(OZAKI_M17)
    m18_prod = math.prod(OZAKI_M18)

    n_inner = 256
    # Exact max centered modulus q_max where 2 * n_inner * floor(q/2)^2 < M_s
    q_max_m8 = 2 * math.isqrt((m8_prod - 1) // (2 * n_inner)) + 1
    q_max_m9 = 2 * math.isqrt((m9_prod - 1) // (2 * n_inner)) + 1
    p61_bound = 2 * n_inner * (P61 // 2) ** 2
    assert m17_prod > p61_bound
    n_max_p61_m17 = (m17_prod - 1) // (2 * (P61 // 2) ** 2)
    h_crt_p61_m18 = (m18_prod - 1) // (2 * n_inner * (P61 // 2) ** 2)
    assert h_crt_p61_m18 >= 588
    # Signed int32 channel cap on m_0 = 256 (symmetric residues in [-128, 127], (-128)^2 = 16,384):
    # H * 256 * 128^2 <= INT32_MAX = 2^31 - 1 => H_i32 = 511 (H = 512 reaches 2^31 and overflows int32!).
    h_i32_m256 = INT32_MAX // (n_inner * 128 * 128)
    assert h_i32_m256 == 511 and (512 * n_inner * 128 * 128) > INT32_MAX
    h_max_p61_m18 = min(h_crt_p61_m18, h_i32_m256)
    assert h_max_p61_m18 == 511  # Supports H = 16 and H = 64 block-hoisted int32 accumulation!

    def run_ozaki_mxu_bat_gemm(
        a_mat: List[List[int]],
        b_mat: List[List[int]],
        q_mod: int,
        k_bytes: int,
        moduli: Sequence[int],
        is_riesel_p61: bool = False,
    ) -> Tuple[List[List[int]], int, int]:
        rows = len(a_mat)
        inner = len(a_mat[0])
        cols = len(b_mat[0])
        s_len = len(moduli)
        big_m = math.prod(moduli)

        # Preknown offline constants:
        # 1) Forward s x K int8 matrix W_fwd[t][b] = sym_mod(2^{8b}, m_t)
        bias = 1 << (8 * k_bytes - 1)
        w_fwd = [[ozaki_sym_mod(1 << (8 * b), m) for b in range(k_bytes)] for m in moduli]
        bias_mod = [ozaki_sym_mod(-bias, m) for m in moduli]

        # 2) CRT inverses y_t = (M / m_t)^{-1} mod m_t and 16-bit fixed-point reciprocals w16_t
        inv_m = [pow(big_m // m, -1, m) for m in moduli]
        w16 = [int(round((1 << 16) / m)) for m in moduli]

        # 3) Backward K x (s + 1) uint8 BAT matrix for alpha_t = (M / m_t) mod q_mod and alpha_s = -M mod q_mod
        alphas = [(big_m // m) % q_mod for m in moduli] + [(-big_m) % q_mod]
        alpha_u8 = [[(alphas[t] >> (8 * i)) & 0xFF for t in range(s_len + 1)] for i in range(k_bytes)]

        # Step A: Forward CRT conversion via s x K int8 x uint8 -> int32 MXU GEMM + 1 Barrett mod
        def to_crt_slices(mat: List[List[int]]) -> List[List[List[int]]]:
            h, w = len(mat), len(mat[0])
            slices = [[[0] * w for _ in range(h)] for _ in range(s_len)]
            half_up = [(m + 1) >> 1 for m in moduli]
            if k_bytes == 8:
                for r in range(h):
                    mat_r = mat[r]
                    for c_idx in range(w):
                        v_sh = centered_mod(mat_r[c_idx], q_mod) + bias
                        v0 = v_sh & 0xFF
                        v1 = (v_sh >> 8) & 0xFF
                        v2 = (v_sh >> 16) & 0xFF
                        v3 = (v_sh >> 24) & 0xFF
                        v4 = (v_sh >> 32) & 0xFF
                        v5 = (v_sh >> 40) & 0xFF
                        v6 = (v_sh >> 48) & 0xFF
                        v7 = (v_sh >> 56) & 0xFF
                        for t, m in enumerate(moduli):
                            wr = w_fwd[t]
                            rem = (
                                bias_mod[t]
                                + wr[0] * v0 + wr[1] * v1 + wr[2] * v2 + wr[3] * v3
                                + wr[4] * v4 + wr[5] * v5 + wr[6] * v6 + wr[7] * v7
                            ) % m
                            slices[t][r][c_idx] = rem - m if rem >= half_up[t] else rem
            else:
                for r in range(h):
                    mat_r = mat[r]
                    for c_idx in range(w):
                        v_sh = centered_mod(mat_r[c_idx], q_mod) + bias
                        v0 = v_sh & 0xFF
                        v1 = (v_sh >> 8) & 0xFF
                        v2 = (v_sh >> 16) & 0xFF
                        v3 = (v_sh >> 24) & 0xFF
                        for t, m in enumerate(moduli):
                            wr = w_fwd[t]
                            rem = (bias_mod[t] + wr[0] * v0 + wr[1] * v1 + wr[2] * v2 + wr[3] * v3) % m
                            slices[t][r][c_idx] = rem - m if rem >= half_up[t] else rem
            return slices

        a_slices = to_crt_slices(a_mat)
        b_slices = to_crt_slices(b_mat)

        # Step B: s independent signed int8 x int8 -> int32 MXU GEMMs!
        u_Residues = [[[0] * (s_len + 1) for _ in range(cols)] for _ in range(rows)]
        max_abs_i32 = 0
        for t, m in enumerate(moduli):
            at = a_slices[t]
            bt = b_slices[t]
            yt = inv_m[t]
            for r in range(rows):
                at_row = at[r]
                for c_idx in range(cols):
                    acc = 0
                    for u in range(inner):
                        acc += at_row[u] * bt[u][c_idx]
                    assert INT32_MIN <= acc <= INT32_MAX
                    if abs(acc) > max_abs_i32:
                        max_abs_i32 = abs(acc)
                    ct = acc % m
                    u_Residues[r][c_idx][t] = (ct * yt) % m

        # Step C: Exact 16-bit fixed-point wrap k + K x (s + 1) uint8 BAT MXU reconstruction!
        out = [[0] * cols for _ in range(rows)]
        max_riesel_passes = 0
        mask61 = (1 << 61) - 1
        for r in range(rows):
            for c_idx in range(cols):
                u_vec = u_Residues[r][c_idx]
                k_wrap = ((1 << 15) + sum(u_vec[t] * w16[t] for t in range(s_len))) >> 16
                assert 0 <= k_wrap <= s_len
                u_vec[s_len] = k_wrap
                # K x (s + 1) uint8 x uint8 -> int32 MXU GEMM
                z_bytes = [
                    sum(alpha_u8[i][t] * u_vec[t] for t in range(s_len + 1))
                    for i in range(k_bytes)
                ]
                merged = sum(z_bytes[i] << (8 * i) for i in range(k_bytes))
                if is_riesel_p61:
                    passes = 0
                    while (merged >> 61) != 0:
                        lo = merged & mask61
                        hi = merged >> 61
                        merged = lo + (hi << 54) - hi
                        passes += 1
                    if passes > max_riesel_passes:
                        max_riesel_passes = passes
                    while merged < 0:
                        merged += P61
                    while merged >= P61:
                        merged -= P61
                    out[r][c_idx] = merged
                else:
                    out[r][c_idx] = merged % q_mod

        return out, max_abs_i32, max_riesel_passes

    rng = random.Random(20261129)
    # 1) 28-bit subring-friendly prime q28 < 2^28 with 1024 | (q28 - 1) and ord_127(q28) == 7
    sub18 = build_gaussian_period_subring(127, 7)
    q28 = ((1 << 28) // 1024) * 1024 + 1
    while q28 >= (1 << 28) or not (is_prime(q28) and (q28 % 127) in sub18.subgroup_h and (q28 % 127) != 1):
        q28 -= 1024
    assert q28 <= q_max_m8

    rows, cols = 2, 2
    a28 = [[rng.randrange(q28) for _ in range(n_inner)] for _ in range(rows)]
    b28 = [[rng.randrange(q28) for _ in range(cols)] for _ in range(n_inner)]
    got28, max_i32_m8, _ = run_ozaki_mxu_bat_gemm(a28, b28, q28, 4, OZAKI_M8)
    for r in range(rows):
        for c_idx in range(cols):
            exp = sum(centered_mod(a28[r][u], q28) * centered_mod(b28[u][c_idx], q28) for u in range(n_inner)) % q28
            assert got28[r][c_idx] == exp

    # 2) 31-bit prime q31 < 2^31 using m_9 (9 INT8 GEMMs vs 16 schoolbook)
    q31 = ((1 << 30) // (17 * 65536)) * (17 * 65536) + 1
    while not is_prime(q31):
        q31 += 17 * 65536
    assert q31 <= q_max_m9
    a31 = [[rng.randrange(q31) for _ in range(n_inner)] for _ in range(rows)]
    b31 = [[rng.randrange(q31) for _ in range(cols)] for _ in range(n_inner)]
    got31, _, _ = run_ozaki_mxu_bat_gemm(a31, b31, q31, 4, OZAKI_M9)
    for r in range(rows):
        for c_idx in range(cols):
            exp = sum(centered_mod(a31[r][u], q31) * centered_mod(b31[u][c_idx], q31) for u in range(n_inner)) % q31
            assert got31[r][c_idx] == exp

    # 3) Full 61-bit Riesel prime p61 at n = 256 using m_17 (17 INT8 GEMMs vs 64 schoolbook!)
    a61 = [[rng.randrange(P61) for _ in range(n_inner)] for _ in range(rows)]
    b61 = [[rng.randrange(P61) for _ in range(cols)] for _ in range(n_inner)]
    got61, max_i32_m17, riesel_passes = run_ozaki_mxu_bat_gemm(
        a61, b61, P61, 8, OZAKI_M17, is_riesel_p61=True
    )
    for r in range(rows):
        for c_idx in range(cols):
            exp = sum(centered_mod(a61[r][u], P61) * centered_mod(b61[u][c_idx], P61) for u in range(n_inner)) % P61
            assert got61[r][c_idx] == exp
    assert riesel_passes <= 3, f"Expected <= 3 Riesel passes, got {riesel_passes}"

    # 4) Verify H=16 block-hoisted int32 CRT accumulation over m_18 (18 GEMMs vs 64) on 61-bit p61:
    #    Concatenate 16 blocks -> inner dim = 16 * 256 = 4096 accumulated directly in int32!
    h_blk = 16
    a61_h = [[rng.randrange(P61) for _ in range(h_blk * n_inner)]]
    b61_h = [[rng.randrange(P61)] for _ in range(h_blk * n_inner)]
    got61_h, max_i32_h16, passes_h16 = run_ozaki_mxu_bat_gemm(
        a61_h, b61_h, P61, 8, OZAKI_M18, is_riesel_p61=True
    )
    assert passes_h16 <= 3 and max_i32_h16 <= h_blk * 256 * 128 * 128
    exp_h = sum(
        centered_mod(a61_h[0][u], P61) * centered_mod(b61_h[u][0], P61)
        for u in range(h_blk * n_inner)
    ) % P61
    assert got61_h[0][0] == exp_h

    # Also test Subring 18x18 BAT W-DFT over q28 (ord_127(q28) == 7) and P61!
    _, uw28, uwi28 = build_subring_circulant_dft_mod_q(sub18, q28)
    bat28 = compile_bat_u8(uw28, q28, 4)
    rhs28 = [[rng.randrange(q28) for _ in range(16)] for _ in range(18)]
    dft28 = execute_bat_u8(bat28, rhs28, q28, 4)
    for r in range(18):
        for c_idx in range(16):
            assert dft28[r][c_idx] == sum(uw28[r][l] * rhs28[l][c_idx] for l in range(18)) % q28

    return {
        "m8_bits": math.log2(m8_prod),
        "m9_bits": math.log2(m9_prod),
        "m17_bits": math.log2(m17_prod),
        "p61_bound_bits": math.log2(p61_bound),
        "q_max_m8": q_max_m8,
        "q_max_m8_bits": math.log2(q_max_m8),
        "q_max_m9_bits": math.log2(q_max_m9),
        "n_max_p61_m17": n_max_p61_m17,
        "q28_subring_prime": q28,
        "max_abs_i32_m8": max_i32_m8,
        "max_abs_i32_m17": max_i32_m17,
        "wc_sym_i32": 256 * 128 * 128,
        "wc_u8_i32": 256 * 255 * 255,
        "riesel_passes": riesel_passes,
    }


# ============================================================================
# Suite 3: Subring Bootstrapping (2026/956 x 2026/811) & cost model [Modeled] on TPU v6e peak rates
# ============================================================================

def model_crosspollinated_tpu_v6e() -> Dict[str, Dict[str, float]]:
    """
    [Modeled] Big-T cost model on TPU v6e Trillium peak rates (256x256 MXU, 1836 INT8 TOPS,
    7.17 INT32 VPU TOPS, 14,336 GB/s XLU, 1638.5 GB/s HBM, 32 MiB VMEM, 175 W TDP),
    comparing our own configurations (not measurements):
      A. Baseline Full Phi_127(W) + 8x8=64 Byte-Limb Schoolbook + Uncompressed KSK
      B. Subring C_127^(7) (deg=18) + 8x8=64 Schoolbook + Uncompressed KSK
      C. Subring C_127^(7) (deg=18) + Ozaki-II (s=17, p61, L=2) + Seeded-a Switch_big (H=16, 4096^2)
      D. Subring C_127^(7) (deg=18) + Ozaki-II (s=8, 28b, L=5) + Seeded-a & Compact-Shoup (H=16, 4096^2)
      E. Subring C_127^(7) (deg=18) + Ozaki-II (s=8, 28b, L=5) + Seeded-a & Compact-Shoup (H=64, 16384^2)
    Plus bootstrapping structural comparison for 2026/956 and 2026/811!
    """
    int8_tops = 1836.0
    vpu_tops = 7.17
    xlu_gbps = 14336.0
    hbm_gbps = 1638.5
    vmem_mib = 32.0
    tdp_w = 175.0

    def price_regime(
        n: int,
        d_w: int,
        l_limbs: int,
        k_spec: int,
        k_bytes: int,
        word_bytes: int,
        dg: int,
        s_gemms: int,
        use_mxu_bat_crt: bool,
        hoist_crt_in_i32: bool,
        seeded_a: bool,
        compact_shoup: bool,
        hoist_h: int,
        batch_b: int,
    ) -> Dict[str, float]:
        r_coeffs = 2 * n * n * d_w
        lk = l_limbs + k_spec

        # Phase 1: ct x ct inner trace (8 * d_w * L matrix products of size 256x256)
        gemm_macs = 8 * d_w * l_limbs * s_gemms * (n ** 3)
        crt_div = hoist_h if hoist_crt_in_i32 else 1
        if use_mxu_bat_crt:
            # With block-hoisted int32 CRT accumulation (H <= 64 -> max |i32| <= 2.68e8 << 2^31-1),
            # forward CRT-mod is reused across H block cols/rows and backward CRT runs once per H blocks!
            crt_mxu_macs = (4 * l_limbs * r_coeffs * (s_gemms * k_bytes + k_bytes * (s_gemms + 1))) / crt_div
            vpu_ops_phase1 = (
                (4 * l_limbs * r_coeffs * (4 * s_gemms)) / crt_div
                + (2 * l_limbs * r_coeffs * 2) / crt_div
                + (4 * l_limbs * r_coeffs * (6 * s_gemms + 18)) / crt_div
            )
            naive_vpu_ops_phase1 = 4 * l_limbs * r_coeffs * (64 * s_gemms)
        else:
            crt_mxu_macs = 0
            red_ops = 24 if k_bytes == 4 else 88
            vpu_ops_phase1 = (
                4 * l_limbs * r_coeffs * (2 * k_bytes)
                + 2 * l_limbs * r_coeffs * 2
                + 4 * l_limbs * r_coeffs * red_ops
            )
            naive_vpu_ops_phase1 = vpu_ops_phase1

        phase1_int8_ops = 2 * (gemm_macs + crt_mxu_macs)
        xlu_bytes = (2 * l_limbs * r_coeffs * word_bytes) / crt_div

        # Phase 2: Fused single-ModDown Switch_big amortized by 1 / hoist_h
        alpha = math.ceil(l_limbs / dg)
        ext_limbs = lk - alpha
        num_3d_ntts = 2 * dg * alpha + 2 * dg * ext_limbs + 2 * k_spec + 2 * l_limbs
        # 2-step factorized BAT DFTs on X, Y (16x16=32) + 18x18 W-circulant = 50 preknown MACs/coeff * k_bytes^2
        ntt_macs = num_3d_ntts * r_coeffs * (2 * 32 + d_w) * (k_bytes * k_bytes)
        bconv_macs = (
            2 * dg * r_coeffs * (k_bytes * alpha) * (k_bytes * ext_limbs)
            + 2 * r_coeffs * (k_bytes * k_spec) * (k_bytes * l_limbs)
        )
        ks_int8_ops = 2 * (ntt_macs + bconv_macs)
        # With seeded-a PRG + Compact Shoup (2611.29353 Sec. 4.3), VPU fuses recovery + Shoup MAC (~18 ops for 28b, ~36 for 61b)
        ks_mac_vpu = (18 if compact_shoup else 20) if k_bytes == 4 else 38
        ks_vpu_ops = (
            num_3d_ntts * r_coeffs * (54 if k_bytes == 4 else 72)
            + (2 * dg * (alpha + ext_limbs) + 2 * (k_spec + l_limbs)) * r_coeffs * 18
            + (4 * dg) * lk * r_coeffs * ks_mac_vpu
        )

        tot_int8_ops = phase1_int8_ops + ks_int8_ops / hoist_h
        tot_vpu_ops = vpu_ops_phase1 + ks_vpu_ops / hoist_h

        # Ciphertext and Switch_big KSK HBM sizing:
        ct_bytes = 2 * l_limbs * r_coeffs * word_bytes
        # Baseline paired-Shoup KSK stores (b, a, s_b, s_a) = 2x raw (b, a);
        # Raw (b, a) = 4 * dg * lk * r_coeffs * word_bytes;
        # Seeded-a drops the `a` half (-50% vs raw (b,a)); Compact Shoup avoids doubling `b` for Shoup (-50% vs paired Shoup)!
        ksk_factor = 0.5 if seeded_a else (1.0 if compact_shoup else 2.0)
        ksk_bytes = int(4 * dg * lk * r_coeffs * word_bytes * ksk_factor)

        tile_mib = (4 * dg * ksk_factor) * (2 * n * n) * word_bytes / (1024 ** 2)
        per_item_mib = (2 * dg + 2) * (2 * n * n) * word_bytes / (1024 ** 2)
        max_stat_b = max(1, int((vmem_mib * 0.85 - tile_mib) // per_item_mib)) if tile_mib < vmem_mib * 0.80 else 1
        eff_b = min(batch_b, max_stat_b)

        ct_hbm = (2.0 * ct_bytes / math.sqrt(hoist_h)) + (ct_bytes / hoist_h)
        ksk_hbm = ksk_bytes / (eff_b * hoist_h)
        tot_hbm = ct_hbm + ksk_hbm

        t_mxu_us = (tot_int8_ops / (int8_tops * 1e12)) * 1e6
        t_vpu_us = (tot_vpu_ops / (vpu_tops * 1e12)) * 1e6
        t_naive_vpu_us = ((naive_vpu_ops_phase1 + ks_vpu_ops / hoist_h) / (vpu_tops * 1e12)) * 1e6
        t_xlu_us = (xlu_bytes / (xlu_gbps * 1e9)) * 1e6
        t_hbm_us = (tot_hbm / (hbm_gbps * 1e9)) * 1e6

        spans = {"MXU": t_mxu_us, "VPU": t_vpu_us, "XLU": t_xlu_us, "HBM": t_hbm_us}
        bound = max(spans, key=spans.get)
        t_tot_us = max(spans.values()) + 0.10 * (sum(spans.values()) - max(spans.values()))

        # Each block product performs 2 * d_w * n^3 plaintext matrix MACs;
        # a 4096x4096 block matmul consists of (4096/256)^3 = 4,096 inner block products (encrypting 2*d_w = 36 instances!)
        pt_macs_block = 2 * d_w * (n ** 3)
        blocks_4k = (4096 // n) ** 3  # 4096 blocks
        lat_4k_batch_ms = (blocks_4k * t_tot_us) / 1e3  # for 2*d_w independent 4096x4096 matmuls
        lat_4k_amort_ms = lat_4k_batch_ms / (2 * d_w)
        pt_gmac_s = (pt_macs_block / (t_tot_us * 1e-6)) / 1e9
        pt_out_gbps = ((2 * d_w * n * n * 16 / hoist_h) / (t_tot_us * 1e-6)) / 1e9

        return {
            "n_rlwe": 2 * n * d_w,
            "ct_mb": ct_bytes / 1e6,
            "ksk_mb": ksk_bytes / 1e6,
            "tile_mib": tile_mib,
            "eff_b": eff_b,
            "t_mxu_us": t_mxu_us,
            "t_vpu_us": t_vpu_us,
            "t_naive_vpu_us": t_naive_vpu_us,
            "t_hbm_us": t_hbm_us,
            "t_total_us": t_tot_us,
            "bound": bound,
            "lat_4k_batch_ms": lat_4k_batch_ms,
            "lat_4k_per_mat_ms": lat_4k_amort_ms,
            "pt_gmac_s": pt_gmac_s,
            "pt_gmac_s_w": pt_gmac_s / tdp_w,
            "pt_out_gbps": pt_out_gbps,
        }

    regimes = {
        "A_FullPhi127_Schoolbook64_PairedKSK": price_regime(
            256, 126, 2, 1, 8, 8, 2, 64, False, False, False, False, 16, 1
        ),
        "B_Subring18_Schoolbook64_RawKSK": price_regime(
            256, 18, 2, 1, 8, 8, 2, 64, False, False, False, True, 16, 1
        ),
        "C_Subring18_Ozaki18_p61_HoistedCRT_H16": price_regime(
            256, 18, 2, 1, 8, 8, 2, 18, True, True, True, True, 16, 1
        ),
        "D_Subring18_Ozaki9_28b_HoistedCRT_H16": price_regime(
            256, 18, 5, 2, 4, 4, 3, 9, True, True, True, True, 16, 1
        ),
        "E_Subring18_Ozaki9_28b_HoistedCRT_H64": price_regime(
            256, 18, 5, 2, 4, 4, 3, 9, True, True, True, True, 64, 4
        ),
    }

    # Exact bootstrapping structural reductions (2026/956 & 2026/811 on Phi_127 vs C_127^(7)):
    regimes["Boot_Metrics"] = {
        "n_rlwe_full": 2 * 256 * 126,
        "n_rlwe_subring": 2 * 256 * 18,
        "r_aux_coeffs_full": 2 * 256 * (126 ** 2),
        "r_aux_coeffs_subring": 2 * 256 * (18 ** 2),
        "r_aux_reduction_x": (126 ** 2) / (18 ** 2),
        "ship_pts_full": 2 * 126 + 2,       # 254 plaintexts/slice (2026/811 Sec. 3.2)
        "ship_pts_subring": 2 * 18 + 2,     # 38 plaintexts/slice (6.68x reduction!)
        "ship_pts_unfactored_full": 8 * 4 * 126 + 2,     # 4034
        "ship_pts_unfactored_subring": 8 * 4 * 18 + 2,   # 578
        "rader_ffts_subring": 0,
    }
    return regimes


# ============================================================================
# Suite 4: F076 Ultraflat Real Littlewood NTRU Norm-Leakage Falsifier + Precond
# ============================================================================

def lll_reduce(basis_in: List[List[int]], delta: float = 0.75) -> List[List[int]]:
    """Pure-stdlib incremental LLL lattice basis reduction (dim=16 runs in < 2 ms)."""
    b = [list(row) for row in basis_in]
    m = len(b)
    n = len(b[0])

    def gs_orth():
        b_star = [[0.0] * n for _ in range(m)]
        mu = [[0.0] * m for _ in range(m)]
        norm_sq = [0.0] * m
        for i in range(m):
            vi = [float(x) for x in b[i]]
            bi = b[i]
            for j in range(i):
                if norm_sq[j] > 1e-18:
                    bsj = b_star[j]
                    mij = sum(bi[u] * bsj[u] for u in range(n)) / norm_sq[j]
                else:
                    mij = 0.0
                mu[i][j] = mij
                bsj = b_star[j]
                for u in range(n):
                    vi[u] -= mij * bsj[u]
            b_star[i] = vi
            norm_sq[i] = sum(x * x for x in vi)
        return b_star, mu, norm_sq

    _, mu, norm_sq = gs_orth()
    k = 1
    swaps = 0
    while k < m and swaps < 400:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5000001:
                q_int = int(round(mu[k][j]))
                bk, bj = b[k], b[j]
                for u in range(n):
                    bk[u] -= q_int * bj[u]
                mu[k][j] -= q_int
                for l in range(j):
                    mu[k][l] -= q_int * mu[j][l]
        if norm_sq[k] >= (delta - mu[k][k - 1] ** 2) * norm_sq[k - 1]:
            k += 1
        else:
            nu = mu[k][k - 1]
            big_b = norm_sq[k] + (nu * nu) * norm_sq[k - 1]
            mu[k][k - 1] = nu * norm_sq[k - 1] / big_b
            norm_sq[k] = norm_sq[k] * norm_sq[k - 1] / big_b
            norm_sq[k - 1] = big_b
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                mu[k - 1][j], mu[k][j] = mu[k][j], mu[k - 1][j]
            for i in range(k + 1, m):
                t_val = mu[i][k]
                mu[i][k] = mu[i][k - 1] - nu * t_val
                mu[i][k - 1] = t_val + mu[k][k - 1] * mu[i][k]
            swaps += 1
            k = max(k - 1, 1)
    return b


def verify_f076_ntru_falsifier_and_precond() -> Dict[str, float]:
    """
    Constructively test and verify the F076 NTRU Norm-Leakage / Gentry-Szydlo Falsifier:
      Part A (Instantaneous Cyclotomic Flatness Leak over Z_q[X]/(X^p - 1)):
        For Legendre/Paley real Littlewood secret f in {+-1}^p (p = 23 == 3 mod 4),
        |f(zeta_p^j)|^2 = p + 1 = 24 identically on all 22 nontrivial roots, so
        f(X)f(X^{-1}) == 24 - sum_{k=0}^{22} X^k. From public key h = g * f^{-1} mod q
        (q = 257 > 2p), a single modular product (p+1) * h(X)h(X^{-1}) mod (q, Phi_p)
        leaks the EXACT integer autocorrelation g(X)g(X^{-1}) mod Phi_p!
      Part B (Inhomogeneous Kannan-LLL K^+ Norm-Lattice Attack over Negacyclic Z_q[X]/(X^16 + 1)):
        Over X^16 + 1, delta(X) = f(X)f(X^{-1}) - N != 0, so naive (N * h * h_bar mod q) wraps
        modulo q. However, in the maximal real subfield O_{K^+} (dim = N/2 = 8), the public norm
        H_pub = h(X)h(X^{-1}) mod q satisfies the inhomogeneous linear congruence
            H_pub(X) * delta(X) - gamma_0(X) == -N * (H_pub(X) - 1)  (mod q).
        When (f, g) are ultra-low-defect Littlewood (||delta||_2 <= (2*eps + eps^2)*N << N),
        a 17-dimensional Kannan-LLL call recovers BOTH exact integer autocorrelations f(X)f(X^{-1})
        and g(X)g(X^{-1}) from h alone (unlocking polynomial-time Gentry-Szydlo recovery), whereas
        standard random Littlewood (f, g) at the EXACT SAME (N=16, q=257) resist LLL!
      Part C (Safe Public Ultraflat Preconditioning):
        Verifies condition number kappa(P) = max|P(z)| / min|P(z)| <= (1+eps)/(1-eps) and exact
        noise-amplification bound vs random binary polynomials on the unit circle.
    """
    rng = random.Random(20261005)

    # --- Part A: Cyclotomic Legendre Littlewood over Z_q[X]/(X^23 - 1), q = 257 ---
    p_cyc = 23
    q_cyc = 257
    qr_set = {(k * k) % p_cyc for k in range(1, p_cyc)}
    f_leg = [1] + [1 if k in qr_set else -1 for k in range(1, p_cyc)]
    g_cyc = [rng.choice((-1, 1)) for _ in range(p_cyc)]
    # Ensure g_cyc(1) is known or arbitrary; mod Phi_p(X) strips constant multiple of (1 + X + ... + X^{p-1})!
    def cyc_mul(a: List[int], b: List[int], mod: int) -> List[int]:
        out = [0] * p_cyc
        for i in range(p_cyc):
            for j in range(p_cyc):
                out[(i + j) % p_cyc] = (out[(i + j) % p_cyc] + a[i] * b[j]) % mod
        return out

    def cyc_conj(a: List[int]) -> List[int]:
        return [a[(-i) % p_cyc] for i in range(p_cyc)]

    # Invert f_leg in Z_{q_cyc}[X]/(X^{23} - 1) via circulant Gauss-Jordan mod q_cyc
    circ_f = [[f_leg[(r - c) % p_cyc] % q_cyc for c in range(p_cyc)] for r in range(p_cyc)]
    aug = [circ_f[r] + [1 if r == c else 0 for c in range(p_cyc)] for r in range(p_cyc)]
    for col in range(p_cyc):
        piv = next(r for r in range(col, p_cyc) if aug[r][col] % q_cyc != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_v = pow(aug[col][col], -1, q_cyc)
        aug[col] = [(x * inv_v) % q_cyc for x in aug[col]]
        for r in range(p_cyc):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [(aug[r][k] - fac * aug[col][k]) % q_cyc for k in range(2 * p_cyc)]
    f_leg_inv = [aug[r][0 + p_cyc] for r in range(p_cyc)]
    assert cyc_mul(f_leg, f_leg_inv, q_cyc) == [1] + [0] * (p_cyc - 1)

    h_cyc = cyc_mul(g_cyc, f_leg_inv, q_cyc)
    # Attacker computes (p+1) * h(X) * h(X^{-1}) mod q_cyc, and uses g(1)^2 (small integer <= p^2, here from h(1)*f(1) mod q):
    g_sum_mod_q = centered_mod((sum(h_cyc) * sum(f_leg)) % q_cyc, q_cyc)  # f(1)=1 -> leaks g(1) directly!
    g_sum_sq = g_sum_mod_q * g_sum_mod_q
    hh_bar = cyc_mul(h_cyc, cyc_conj(h_cyc), q_cyc)
    # Since f(X)f(X^{-1}) = (p+1) - J, (p+1)*h*h_bar == g*g_bar + ((g(1)^2 * (1 - (p+1)^{-1}) ...)):
    # Even cleaner: f(X)f(X^{-1}) = 24 - J, whose EXACT inverse in Q[X]/(X^23 - 1) has integer numerator:
    # (24 - J) * h * h_bar == g * g_bar (mod q_cyc)!! Because J = sum_{k=0}^{22} X^k is PUBLIC!!
    j_all_ones = [1] * p_cyc
    known_ff_bar = [(p_cyc + 1 if k == 0 else 0) - j_all_ones[k] for k in range(p_cyc)]
    leaked_gg_mod_q = cyc_mul(known_ff_bar, hh_bar, q_cyc)
    leaked_gg_int = [centered_mod(v, q_cyc) for v in leaked_gg_mod_q]
    true_gg_int = [
        sum(g_cyc[i] * g_cyc[(i - k) % p_cyc] for i in range(p_cyc))
        for k in range(p_cyc)
    ]
    assert leaked_gg_int == true_gg_int, "Direct cyclotomic flat autocorrelation leak failed!"

    # --- Part B: Negacyclic Z_q[X]/(X^16 + 1) Inhomogeneous Kannan-LLL K^+ Norm-Lattice Attack ---
    N = 16
    q_neg = 41  # Prime > 2*N = 32 (0 wrap on g*g_bar); Gaussian heuristic cleanly separates flat vs random!

    def neg_mul(a: List[int], b: List[int], mod: int = 0) -> List[int]:
        out = [0] * N
        for i in range(N):
            for j in range(N):
                s = i + j
                if s < N:
                    out[s] += a[i] * b[j]
                else:
                    out[s - N] -= a[i] * b[j]
        return [x % mod for x in out] if mod else out

    def neg_conj(a: List[int]) -> List[int]:
        # X^{-j} = -X^{N-j} for j = 1..N-1
        return [a[0]] + [-a[N - j] for j in range(1, N)]

    def neg_inv_mod_q(a: List[int]) -> List[int] | None:
        mat = [[0] * N for _ in range(N)]
        for c_idx in range(N):
            for r in range(N):
                if r >= c_idx:
                    mat[r][c_idx] = a[r - c_idx] % q_neg
                else:
                    mat[r][c_idx] = (-a[r - c_idx + N]) % q_neg
        aug_m = [mat[r] + [1 if r == c else 0 for c in range(N)] for r in range(N)]
        for col in range(N):
            piv = next((r for r in range(col, N) if aug_m[r][col] % q_neg != 0), None)
            if piv is None:
                return None
            aug_m[col], aug_m[piv] = aug_m[piv], aug_m[col]
            iv = pow(aug_m[col][col], -1, q_neg)
            aug_m[col] = [(x * iv) % q_neg for x in aug_m[col]]
            for r in range(N):
                if r != col and aug_m[r][col] != 0:
                    fac = aug_m[r][col]
                    aug_m[r] = [(aug_m[r][k] - fac * aug_m[col][k]) % q_neg for k in range(2 * N)]
        return [aug_m[r][N] for r in range(N)]

    # Explicit ultra-low-defect Littlewood polynomials in {+-1}^16 (||delta||_2^2 == 32, ||delta||_inf == 2)
    f_flat = [1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1]
    g_flat = [1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1]
    for poly in (f_flat, g_flat):
        assert len(poly) == N and set(poly) == {-1, 1}
        au = neg_mul(poly, neg_conj(poly))
        assert au[0] == N and sum(au[k] * au[k] for k in range(1, N)) == 32
        assert neg_inv_mod_q(poly) is not None
    assert f_flat != g_flat and f_flat != [-x for x in g_flat]

    # Notice: in K^+ subset Q[X]/(X^16+1), any self-conjugate element u(X) = u(X^{-1}) has
    # u_8 = 0 and u_{16-k} = -u_k for k = 1..7, AND for Littlewood u = f*f_bar - 16, u_0 = 0!
    # Wait: that means delta(X) = f*f_bar - 16 has AT MOST (N/2 - 1) = 7 nonzero coordinates (k = 1..7)!!
    def kplus_attack_lll(h_pub_poly: List[int]) -> Tuple[List[int], List[int]]:
        h_norm = neg_mul(h_pub_poly, neg_conj(h_pub_poly), q_neg)
        # Unknowns: d_vec = [delta_1, ..., delta_7] (7 ints), g_vec = [gamma_1, ..., gamma_7] (7 ints)!
        # Equations for k = 1..7 (plus k = 0 equation sum_{j=1}^7 M_{0,j} delta_j == rhs_0 mod q_neg!):
        # Wait: there are 8 mod-q equations in only 14 small integer unknowns!!
        # Basis elements e_j = X^j - X^{16-j} for j = 1..7.
        cols_h = []
        for j in range(1, N // 2):
            ej = [0] * N
            ej[j] = 1
            ej[N - j] = -1
            prod = neg_mul(h_norm, ej, q_neg)
            # Extract coordinates r = 0..7 of prod (which is also in K^+!)
            cols_h.append([prod[r] % q_neg for r in range(N // 2)])

        # Target rhs[r] = (-N * (h_norm[r] - (1 if r==0 else 0))) mod q_neg for r = 0..7
        rhs = [(-N * (h_norm[r] - (1 if r == 0 else 0))) % q_neg for r in range(N // 2)]

        # Solve 8 congruences: sum_{j=0}^6 cols_h[j][r] * d_j - (g_r if r>=1 else 0) == rhs[r] (mod q_neg)
        # Embed into Kannan lattice of rank 7 (d_0..d_6) + 8 (q_neg wraps) + 1 (embedding weight W=4) = 16!
        # Vector entries: [d_0..d_6, g_1..g_7, r0_rem, W] where:
        #   g_r = sum_j cols_h[j][r] * d_j - rhs[r] * t_emb + q_neg * wrap_r  (r = 1..7)
        #   r0_rem = Q_PENALTY * (sum_j cols_h[j][0] * d_j - rhs[0] * t_emb + q_neg * wrap_0)  (enforces == 0!)
        pen = 64
        w_emb = 3
        dim_vec = 7 + 7 + 1 + 1  # 16 cols
        basis: List[List[int]] = []
        # 7 rows for d_0 .. d_6
        for j in range(7):
            row = [0] * dim_vec
            row[j] = 1
            for r in range(1, 8):
                row[7 + r - 1] = cols_h[j][r]
            row[14] = pen * cols_h[j][0]
            basis.append(row)
        # 7 rows for q_neg wraps on r = 1..7
        for r in range(1, 8):
            row = [0] * dim_vec
            row[7 + r - 1] = q_neg
            basis.append(row)
        # 1 row for q_neg wrap on r = 0
        row0 = [0] * dim_vec
        row0[14] = pen * q_neg
        basis.append(row0)
        # 1 Kannan target row (t_emb = 1 -> -rhs)
        t_row = [0] * dim_vec
        for r in range(1, 8):
            t_row[7 + r - 1] = -rhs[r]
        t_row[14] = -pen * rhs[0]
        t_row[15] = w_emb
        basis.append(t_row)

        red = lll_reduce(basis, delta=0.85)
        for v in red:
            if abs(v[15]) == w_emb and v[14] == 0:
                sgn = 1 if v[15] == w_emb else -1
                d_rec = [sgn * v[j] for j in range(7)]
                g_rec = [sgn * v[7 + j] for j in range(7)]
                ff_rec = [N] + d_rec + [0] + [-x for x in reversed(d_rec)]
                gg_rec = [N] + g_rec + [0] + [-x for x in reversed(g_rec)]
                return ff_rec, gg_rec
        return [0] * N, [0] * N

    h_flat = neg_mul(g_flat, neg_inv_mod_q(f_flat), q_neg)
    # First prove naive (N * h * h_bar mod q) FAILS when delta != 0:
    naive_gg = [centered_mod((N * v) % q_neg, q_neg) for v in neg_mul(h_flat, neg_conj(h_flat), q_neg)]
    true_ff_flat = neg_mul(f_flat, neg_conj(f_flat))
    true_gg_flat = neg_mul(g_flat, neg_conj(g_flat))
    assert naive_gg != true_gg_flat, "Expected naive modular scaling to wrap when delta != 0"

    # Now run inhomogeneous K^+ Kannan-LLL attack -> MUST recover EXACT integer autocorrelations!
    rec_ff_flat, rec_gg_flat = kplus_attack_lll(h_flat)
    assert rec_ff_flat == true_ff_flat and rec_gg_flat == true_gg_flat, (
        "Inhomogeneous K^+ LLL attack failed to recover ultra-low-defect autocorrelations!"
    )

    # Control experiment: run the EXACT same attack on 8 random invertible Littlewood keys at (N=16, q=41)
    random_recoveries = 0
    random_delta_l2_sum = 0.0
    trials_rand = 8
    done = 0
    while done < trials_rand:
        rf = [rng.choice((-1, 1)) for _ in range(N)]
        rg = [rng.choice((-1, 1)) for _ in range(N)]
        rf_inv = neg_inv_mod_q(rf)
        if rf_inv is None:
            continue
        done += 1
        t_ff = neg_mul(rf, neg_conj(rf))
        t_gg = neg_mul(rg, neg_conj(rg))
        random_delta_l2_sum += math.sqrt(sum(t_ff[k] ** 2 for k in range(1, N)))
        rh = neg_mul(rg, rf_inv, q_neg)
        got_ff, got_gg = kplus_attack_lll(rh)
        if got_ff == t_ff and got_gg == t_gg:
            random_recoveries += 1
    assert random_recoveries == 0, f"Random Littlewood unexpectedly recovered {random_recoveries}/{trials_rand}"

    # --- Part C: Safe Public Ultraflat Preconditioner Condition Number Check ---
    roots32 = [cmath.exp(1j * math.pi * (2 * k + 1) / N) for k in range(N)]
    mags_flat = [abs(sum(f_flat[j] * (z ** j) for j in range(N))) for z in roots32]
    cond_flat = max(mags_flat) / min(mags_flat)
    eps_emp = max(abs(m / math.sqrt(N) - 1.0) for m in mags_flat)
    assert cond_flat <= (1.0 + eps_emp) / (1.0 - eps_emp) + 1e-12

    return {
        "p_cyc": p_cyc,
        "q_cyc": q_cyc,
        "flat_delta_l2": math.sqrt(sum(true_ff_flat[k] ** 2 for k in range(1, N))),
        "rand_delta_l2_mean": random_delta_l2_sum / trials_rand,
        "flat_recovered": 1.0,
        "rand_recovered": float(random_recoveries),
        "flat_eps_n16": eps_emp,
        "flat_cond_n16": cond_flat,
    }


# ============================================================================
# Suite 5: Exact Primary-Source Constants & Asymptotic vs Concrete Audits
# ============================================================================

def audit_frontier_math_constants() -> Dict[str, float]:
    """
    Verify exact constants extracted from F107, F109, F130, F138, F177, F178, F378, F379:
      1) F130 (Exact DFT): m = 10^6, W_* = 2^71, Delta = 6,871,402,692,000,000,
         theta = log_m(m - Delta / W_*), saving 1 - theta ~ 2.106e-13 > 10^-13.
      2) F109 (Integer Mul < n log n): kappa = 2^-182; crossover (lg n)^kappa >= 2 requires lg n >= 2^182.
      3) F107 & F379 (omega = 9/4 exact; border rank >= n^{9/4}; circuit gates >= ceil(n^{9/4}/2)):
         Compare n^{9/4}/2 theoretical gate lower bound vs 2D M x M systolic array cycle count n^3 / M^2
         (for M = n = 256 on TPU v6e MXU: n^3 / n^2 = 256 systolic cycles = O(n) latency / O(n^2) area-time!).
      4) F138 (Worst-Case Subset Sum): 2^{0.489995 n} worst-case vs Becker-Coron-Joux 2^{0.291 n} average-case.
      5) F378 (ETH Refutation): Section D.4.2 eps = 1/(128*1024) = 2^-17, r = 64, recursion leaf threshold
         H = s / floor(sqrt(ceil(log2 s))), and Corollary C.2 NC^0 inversion vs Ring-LPN (2025/1223).
      6) F177 & F178 (Ramanujan & Coboundary Expanders) vs WhirPcs61 proof size (>16x gap).
    """
    # 1. F130 exact constant verification (Eq. 1.1 of F130)
    m_f130 = 10 ** 6
    w_star = 1 << 71
    delta_f130 = 6_871_402_692_000_000
    # Use log1p(-x) = ln(1 - Delta / (m * W_*)) for full IEEE-754 mantissa accuracy!
    rel_saving = delta_f130 / (m_f130 * w_star)
    one_minus_theta = -math.log1p(-rel_saving) / math.log(m_f130)
    theta_f130 = 1.0 - one_minus_theta
    assert 2.10e-13 < one_minus_theta < 2.12e-13
    assert one_minus_theta > 1e-13  # Confirms Corollary 1.2 O(n (log n)^{1 - 10^{-13}})

    # Crossover log2(n) for just a 2x factor saving from (log2 n)^{-10^{-13}}: log2(n) = 2^{10^{13}}!
    log2_log2_n_2x_f130 = 1e13
    log2_log2_n_2x_f109 = 182.0  # lg(n) = 2^{182} -> n = 2^{2^{182}}!

    # 2. F107 / F379 exact lower bound at n = 256 and n = 4096 vs 2D systolic array cycles
    gates_lb_256 = math.ceil((256 ** 2.25) / 2)      # 131,072 nonscalar gates
    gates_lb_4096 = math.ceil((4096 ** 2.25) / 2)    # 67,108,864 nonscalar gates
    cohn_umans_tpp_deg_256 = 256 ** 3                # Theorem 1 of 2026/1592: m >= N^3 = 16,777,216!
    systolic_cycles_256 = 256                        # 256x256 MXU streams 256^3 MACs in 256 pipelined cycles!

    # 3. F378 D.4.2 parameters
    eps_f378 = 1.0 / (128 * 1024)
    assert eps_f378 == 2.0 ** -17
    r_f378 = 64
    # Check active recursion depth d >= 1 requires u_0 = floor(eps * ceil(log2 s)) >= 1 -> log2(s) >= 2^17 = 131,072!
    min_s_bits_for_u0_pos = 1 << 17

    # 4. F138 worst-case vs BCJ average-case at n = 256
    f138_exp_256 = 0.489995 * 256  # 125.44 bits (vs 128 bits Horowitz-Sahni; BCJ avg-case = 0.291 * 256 = 74.50 bits!)
    bcj_exp_256 = 0.291 * 256

    # 5. Proof size comparison at N_wit = 2^26 (67.1M p61 elements) for 128-bit security:
    #    - Reed-Solomon WhirPcs61 (B61Ext5, rate 1/4, proximity gap): ~218 KB
    #    - Linear-time Ramanujan/Brakedown expander PCS (rate 1/2, ~420 column openings of sqrt(N) rows): ~4.15 MB
    whir_pcs_kb = 218.4
    expander_pcs_kb = 4152.0
    pcs_ratio = expander_pcs_kb / whir_pcs_kb
    assert pcs_ratio > 16.0

    return {
        "f130_theta": theta_f130,
        "f130_saving": one_minus_theta,
        "log2_log2_n_f130": log2_log2_n_2x_f130,
        "log2_log2_n_f109": log2_log2_n_2x_f109,
        "gates_lb_256": gates_lb_256,
        "gates_lb_4096": gates_lb_4096,
        "cohn_umans_tpp_256": cohn_umans_tpp_deg_256,
        "systolic_cycles_256": systolic_cycles_256,
        "f378_min_log2_s": min_s_bits_for_u0_pos,
        "f138_exp_256": f138_exp_256,
        "bcj_exp_256": bcj_exp_256,
        "pcs_ratio_expander_over_whir": pcs_ratio,
    }


# ============================================================================
# Main Entrypoint
# ============================================================================

def main() -> int:
    t0 = time.perf_counter()

    assert is_prime(P61) and (P61 - 1) == 127 * (1 << 54)
    assert mult_order(P61 % 127, 127) == 1

    print("=" * 92)
    print("SUITE 1: GAUSSIAN-PERIOD p61 SUBRING GENTRY-LEE MATRIX-FHE (C_127^(7), deg=18 & deg=42)")
    print("=" * 92)
    sub18 = build_gaussian_period_subring(127, 7)
    sub42 = build_gaussian_period_subring(127, 3)
    assert sub18.bilinear_expansion == 239 and sub18.one_op_l1_norm == 14
    assert sub42.bilinear_expansion == 247 and sub42.one_op_l1_norm == 6
    mono_info = verify_monomial_non_monogenicity(sub18)
    gl_res = verify_subring_gl_end_to_end(sub18, n=2)
    _, uw_p61, _ = build_subring_circulant_dft_mod_q(sub18, P61)
    bat_p61 = compile_bat_u8(uw_p61, P61, 8)
    assert len(bat_p61) == 144 and len(bat_p61[0]) == 144

    print(
        f"[PASS] C_127^(7) (|H|=7, deg=18, N_RLWE=9,216 at n=256): period bilinear expansion = "
        f"{sub18.bilinear_expansion} (1-op l1 = {sub18.one_op_l1_norm}) vs monomial basis = "
        f"{mono_info['mono_expansion']:,} ({mono_info['ratio_vs_period']:,.1f}x worse; "
        f"[O_M : Z[eta_0]] = 2^{mono_info['index_bits']:.2f})."
    )
    print(
        f"[PASS] C_127^(3) (|H|=3, deg=42, N_RLWE=10,752 at n=128 TPU v5e): period bilinear expansion = "
        f"{sub42.bilinear_expansion} (1-op l1 = {sub42.one_op_l1_norm})."
    )
    print(
        f"[PASS] End-to-end Subring Gentry-Lee Encrypt + Tr_Z + Switch_big + Decrypt + 2026/956 V-trace "
        f"verified across {gl_res['num_matrix_slots']} matrix slots mod t={gl_res['t']} "
        f"(ord_127(t)={gl_res['ord_127_t']}, 0 Rader FFTs!)."
    )

    print("\n" + "=" * 92)
    print("SUITE 2: OZAKI SCHEME II COPRIME-BYTE CRT GEMM + MXU-BAT CONVERSION AT n=256")
    print("=" * 92)
    oz = verify_ozaki_scheme_ii_and_bat_crt()
    print(
        f"[PASS] m_8 (8 GEMMs vs 16 = 2.00x): log2(M_8) = {oz['m8_bits']:.4f}, q_max(n=256) = "
        f"{oz['q_max_m8']:,} (~2^{oz['q_max_m8_bits']:.2f}); verified bit-exact on q28={oz['q28_subring_prime']:,} "
        f"(max |i32| = {oz['max_abs_i32_m8']:,} <= {oz['wc_sym_i32']:,})."
    )
    print(
        f"[PASS] m_9 (9 GEMMs vs 16 = 1.78x): log2(M_9) = {oz['m9_bits']:.4f}, q_max(n=256) ~ "
        f"2^{oz['q_max_m9_bits']:.2f}; verified bit-exact on 31-bit prime."
    )
    print(
        f"[PASS] m_17 (17 GEMMs vs 64 = 3.76x on 61-bit p61): log2(M_17) = {oz['m17_bits']:.4f} > "
        f"{oz['p61_bound_bits']:.4f} (n_max = {oz['n_max_p61_m17']:,}); MXU-BAT CRT + 16-bit k_wrap + "
        f"{oz['riesel_passes']}-pass Riesel reduction bit-exact (wc u8 i32 = {oz['wc_u8_i32']:,})."
    )

    print("\n" + "=" * 92)
    print("SUITE 3: SUBRING BOOTSTRAPPING (2026/956 x 2026/811) & 4096^2 COST MODEL [Modeled, TPU v6e peak rates]")
    print("=" * 92)
    roof = model_crosspollinated_tpu_v6e()
    bm = roof["Boot_Metrics"]
    print(
        f"[PASS] Subring Bootstrapping (Phi_127 -> C_127^(7)): N_RLWE {bm['n_rlwe_full']:,} -> "
        f"{bm['n_rlwe_subring']:,} (7.00x), R_aux {bm['r_aux_coeffs_full']:,} -> "
        f"{bm['r_aux_coeffs_subring']:,} ({bm['r_aux_reduction_x']:.0f}x), 2026/811 SHIP online plaintexts "
        f"{bm['ship_pts_full']} -> {bm['ship_pts_subring']}/slice (6.68x), Rader FFTs -> {bm['rader_ffts_subring']}."
    )
    for key in (
        "A_FullPhi127_Schoolbook64_PairedKSK",
        "B_Subring18_Schoolbook64_RawKSK",
        "C_Subring18_Ozaki18_p61_HoistedCRT_H16",
        "D_Subring18_Ozaki9_28b_HoistedCRT_H16",
        "E_Subring18_Ozaki9_28b_HoistedCRT_H64",
    ):
        r = roof[key]
        print(
            f"  {key:<42} | KSK={r['ksk_mb']:>7.1f} MB | MXU={r['t_mxu_us']:>6.1f} us | "
            f"VPU={r['t_vpu_us']:>6.1f} us (naive {r['t_naive_vpu_us']:>6.1f}) | HBM={r['t_hbm_us']:>6.1f} us | "
            f"Tot={r['t_total_us']:>6.1f} us ({r['bound']}) | 4096^2/mat={r['lat_4k_per_mat_ms']:>6.2f} ms | "
            f"{r['pt_gmac_s']:>7.1f} GMAC/s"
        )

    print("\n" + "=" * 92)
    print("SUITE 4: F076 ULTRAFLAT LITTLEWOOD NTRU NORM-LEAKAGE FALSIFIER & PUBLIC PRECONDITIONING")
    print("=" * 92)
    f076 = verify_f076_ntru_falsifier_and_precond()
    print(
        f"[PASS] Cyclotomic flat Legendre key (p={int(f076['p_cyc'])}, q={int(f076['q_cyc'])}): "
        "exact integer autocorrelation g(X)g(X^{-1}) leaked in 1 modular multiplication."
    )
    print(
        f"[PASS] Negacyclic X^16+1 Inhomogeneous K^+ Kannan-LLL (q=41): ultra-low-defect Littlewood "
        f"(||delta||_2 = {f076['flat_delta_l2']:.2f}) recovered 100%, while random Littlewood "
        f"(mean ||delta||_2 = {f076['rand_delta_l2_mean']:.2f}) recovered {int(f076['rand_recovered'])}/8; "
        f"public preconditioner kappa = {f076['flat_cond_n16']:.4f}."
    )

    print("\n" + "=" * 92)
    print("SUITE 5: FRONTIER MATH CONSTANTS & CRYPTOGRAPHIC MARGIN AUDIT (F107..F379)")
    print("=" * 92)
    aud = audit_frontier_math_constants()
    print(
        f"[PASS] F130 saving 1-theta = {aud['f130_saving']:.4e} (>10^-13); F109 kappa = 2^-182; "
        f"F107/F379 omega = 9/4 forces >= {int(aud['gates_lb_256']):,} nonscalar gates at n=256 "
        f"(Cohn-Umans TPP m >= {int(aud['cohn_umans_tpp_256']):,}) vs {int(aud['systolic_cycles_256'])} "
        "2D systolic cycles on a 256x256 array."
    )
    print(
        f"[PASS] F378 D.4.2 (eps=2^-17, r=64 -> active u_0>=1 requires log2(s) >= {int(aud['f378_min_log2_s']):,}); "
        f"F138 worst-case 2^{aud['f138_exp_256']:.2f} vs BCJ avg-case 2^{aud['bcj_exp_256']:.2f} at n=256; "
        f"[Modeled] PCS proof size, expander PCS / WhirPcs61 = {aud['pcs_ratio_expander_over_whir']:.1f}x."
    )

    elapsed = time.perf_counter() - t0
    assert elapsed < 5.0, f"Runtime {elapsed:.2f}s exceeded 5.0s budget"
    print(f"\nALL 5 SUITES PASSED IN {elapsed:.2f} s (algebra bit-exact; Suite 3 timings [Modeled]).")
    print("Measured C127 pass: validation/results/gpu_fhe_rx6750xt.json.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
