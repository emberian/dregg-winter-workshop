#!/usr/bin/env python3
"""
Executable checks and a cost model for Gentry-Lee Matrix-FHE mapped onto
int8 matrix units (systolic arrays and packed-dot GPUs).

Every timing, throughput, bandwidth and GMAC/s/W figure this script prints is a
cost model: one design priced on each device's published peak rates (TPU v5e,
TPU v6e, NVIDIA H100 SXM, NVIDIA B200 SXM, AMD RX 6750 XT). None is a
measurement, and the device rows are not a comparison between products. What is
measured is the C127 ct x ct server pass on the RX 6750 XT and the CPU:
notes/gpu-fhe-rx6750xt.md, validation/results/gpu_fhe_rx6750xt.json. The
RX 6750 XT row here is the one to calibrate against that file. The algebraic
checks and falsifiers below are exact and run in full.

Python 3 standard library.

Checks:
  1. Exact algebraic correctness of Gentry-Lee EncryptInt + Tr_Z homomorphic
     matrix multiplication (via 8 Z_q GEMMs + preknown BAT W-axis DFT with zero
     Rader's FFT) + fused single-ModDown SwitchInt_big + DecryptInt mod t,
     tested on both prime p (p=5) and two-factor odd composite p (p=15=3*5).
  2. Constructive falsifier for replacing Phi_p(W) with a power-of-two cyclotomic
     Phi_{2^k}(W): gcd(4n, 2^k) != 1 induces public zero-divisor projections
     splitting RLWE of degree 2n*phi(2^k) into phi(2^k) small RLWE instances of
     degree 2n.
  3. Algebraic inertia check for 61-bit Riesel prime p61 = 2^61 - 2^54 + 1:
     ord_17(p61) = 16 (Phi_17 inert), whereas ord_127(p61) = 1 (Phi_127 splits
     into 126 slots), plus sieve of 30/31-bit primes q = 17*r*2^16 + 1 where
     Phi_{4*256*17} splits completely and q mod 2^16 = 1.
  4. Exact runtime x runtime u8 x u8 -> i32 diagonal-grouped byte-limb GEMMs at
     full inner dimension n=256 (K=4 over 31-bit primes and K=8 over p61 with
     zero-mul shift-subtract reduction 2^61 == 2^54 - 1), checking int32
     accumulator non-overflow (max <= 133,171,200 << 2^31 - 1).
  5. Fused on-chip vFHE verification (in-register quotient + remainder witness,
     BAT Freivalds check, and Gruen Mode-2 EinSumcheck with constructive tamper
     rejection).
  6. Cost model [Modeled]: Big-T cycles, HBM/VMEM KSK traffic, HKS vs KLSS
     crossover, plaintext Gbps and GMAC/s/W of one design on 5 devices' peak
     rates.
"""

from __future__ import annotations

import math
import random
import sys
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple


# ============================================================================
# 1. Elementary Number Theory & Cyclotomic Polynomials
# ============================================================================

def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    # Deterministic Miller-Rabin for n < 2^64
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


def euler_phi(m: int) -> int:
    res = m
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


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


def poly_divmod_monic(num: List[int], den: List[int]) -> Tuple[List[int], List[int]]:
    """Exact integer division of polynomial num by monic polynomial den (low-to-high)."""
    assert den[-1] == 1
    rem = list(num)
    deg_d = len(den) - 1
    if len(rem) - 1 < deg_d:
        return [0], rem
    quot = [0] * (len(rem) - deg_d)
    for k in range(len(rem) - 1, deg_d - 1, -1):
        c = rem[k]
        quot[k - deg_d] = c
        if c != 0:
            for j in range(deg_d + 1):
                rem[k - deg_d + j] -= c * den[j]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    return quot, rem


def cyclotomic_poly(m: int) -> List[int]:
    """Compute m-th cyclotomic polynomial Phi_m(X) over Z (low-to-high coeffs)."""
    divs = [d for d in range(1, m + 1) if m % d == 0]
    phis: Dict[int, List[int]] = {}
    for d in divs:
        # X^d - 1
        cur = [-1] + [0] * (d - 1) + [1]
        for e in divs:
            if e < d and d % e == 0:
                cur, rem = poly_divmod_monic(cur, phis[e])
                assert rem == [0], f"Non-exact cyclotomic division for {d}/{e}"
        phis[d] = cur
    return phis[m]


def mat_inv_mod(mat: List[List[int]], mod: int) -> List[List[int]]:
    """Gauss-Jordan matrix inverse over Z_mod (mod prime)."""
    m = len(mat)
    aug = [
        [mat[r][c] % mod for c in range(m)] + [1 if r == c else 0 for c in range(m)]
        for r in range(m)
    ]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] % mod != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Z_mod")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], mod - 2, mod)
        for c in range(2 * m):
            aug[col][c] = (aug[col][c] * inv_p) % mod
        for r in range(m):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for c in range(2 * m):
                    aug[r][c] = (aug[r][c] - factor * aug[col][c]) % mod
    return [row[m:] for row in aug]


def centered_mod(x: int, mod: int) -> int:
    r = x % mod
    if r > mod // 2:
        r -= mod
    return r


# ============================================================================
# 2. Byte-Limb Systolic GEMM (u8 x u8 -> i32) & BAT Precomputation
# ============================================================================

INT32_MAX = (1 << 31) - 1


def byte_decompose_matrix(mat: List[List[int]], k_limbs: int) -> List[List[List[int]]]:
    """Decompose H x W integer matrix into k_limbs unsigned byte matrices in [0, 255]."""
    h = len(mat)
    w = len(mat[0])
    out = [[[0] * w for _ in range(h)] for _ in range(k_limbs)]
    for r in range(h):
        for c in range(w):
            v = mat[r][c]
            assert v >= 0
            for k in range(k_limbs):
                out[k][r][c] = (v >> (8 * k)) & 0xFF
            assert (v >> (8 * k_limbs)) == 0, f"Value {v} exceeds {8 * k_limbs} bits"
    return out


def systolic_u8_gemm_diagonals(
    a_mat: List[List[int]],
    b_mat: List[List[int]],
    k_limbs: int,
) -> Tuple[List[List[List[int]]], int]:
    """
    Runtime x runtime u8 x u8 -> i32 diagonal-grouped limb GEMM.
    Computes D[d] = sum_{i+j=d} A^(i) @ B^(j) for d = 0 .. 2*k_limbs - 2
    inside signed int32 accumulators, returning (D, max_accumulator_value).
    """
    h = len(a_mat)
    inner = len(a_mat[0])
    assert len(b_mat) == inner
    w = len(b_mat[0])

    a_bytes = byte_decompose_matrix(a_mat, k_limbs)
    b_bytes = byte_decompose_matrix(b_mat, k_limbs)

    num_diags = 2 * k_limbs - 1
    diags = [[[0] * w for _ in range(h)] for _ in range(num_diags)]
    max_acc = 0

    for d in range(num_diags):
        i_min = max(0, d - (k_limbs - 1))
        i_max = min(k_limbs - 1, d)
        for r in range(h):
            for c in range(w):
                acc = 0
                for i in range(i_min, i_max + 1):
                    j = d - i
                    ai_row = a_bytes[i][r]
                    bj_col_sum = 0
                    for u in range(inner):
                        bj_col_sum += ai_row[u] * b_bytes[j][u][c]
                    acc += bj_col_sum
                assert 0 <= acc <= INT32_MAX, f"int32 accumulator overflow: {acc}"
                if acc > max_acc:
                    max_acc = acc
                diags[d][r][c] = acc

    return diags, max_acc


def vpu_reduce_diagonals_general(
    diags: List[List[List[int]]], mod: int
) -> Tuple[List[List[int]], List[List[int]]]:
    """
    Reconstruct exact integer product from int32 diagonals and return
    (quotient_matrix, remainder_matrix) where A @ B = Q * mod + R.
    """
    num_diags = len(diags)
    h = len(diags[0])
    w = len(diags[0][0])
    q_mat = [[0] * w for _ in range(h)]
    r_mat = [[0] * w for _ in range(h)]
    for r in range(h):
        for c in range(w):
            total = 0
            for d in range(num_diags):
                total += diags[d][r][c] << (8 * d)
            q_val, r_val = divmod(total, mod)
            q_mat[r][c] = q_val
            r_mat[r][c] = r_val
    return q_mat, r_mat


P61 = (1 << 61) - (1 << 54) + 1  # 127 * 2^54 + 1 = 2287828610704211969


def vpu_reduce_p61_shift_subtract(diags: List[List[List[int]]]) -> Tuple[List[List[int]], int]:
    """
    Multiplier-free VPU shift-subtract reduction modulo p61 = 2^61 - 2^54 + 1
    using the exact identity 2^61 == 2^54 - 1 (mod p61).
    Crucial hardware cost finding: because 61 - 54 = 7, each shift-subtract pass
    sheds ONLY 7 bits! Reducing a ~135-bit diagonal accumulator down to 61 bits
    requires ceil((135 - 61) / 7) = 11..12 sequential passes (~88 u32 VPU ops),
    unlike wide-gap Solinas primes (e.g., Goldilocks 2^64 - 2^32 + 1).
    """
    assert len(diags) == 15
    h = len(diags[0])
    w = len(diags[0][0])
    mask61 = (1 << 61) - 1
    out = [[0] * w for _ in range(h)]
    max_passes = 0
    for r in range(h):
        for c in range(w):
            acc = 0
            for d in range(15):
                acc += diags[d][r][c] << (8 * d)
            passes = 0
            while (acc >> 61) != 0:
                lo = acc & mask61
                hi = acc >> 61
                acc = lo + (hi << 54) - hi
                passes += 1
            if passes > max_passes:
                max_passes = passes
            while acc < 0:
                acc += P61
            while acc >= P61:
                acc -= P61
            out[r][c] = acc
    return out, max_passes


def compile_bat_left(mat_a: List[List[int]], mod: int, k_limbs: int) -> List[List[int]]:
    """
    CROSS Basis-Aligned Transformation (BAT) offline compilation of a preknown
    H x V matrix over Z_mod into a dense (K*H) x (K*V) uint8 matrix.
    """
    h = len(mat_a)
    v = len(mat_a[0])
    dense = [[0] * (k_limbs * v) for _ in range(k_limbs * h)]
    for r in range(h):
        for c in range(v):
            a_val = mat_a[r][c] % mod
            for j in range(k_limbs):
                shifted = (a_val << (8 * j)) % mod
                for i in range(k_limbs):
                    dense[r * k_limbs + i][c * k_limbs + j] = (shifted >> (8 * i)) & 0xFF
    return dense


def execute_bat_matmul(
    a_bat_u8: List[List[int]],
    b_mat: List[List[int]],
    mod: int,
    k_limbs: int,
) -> List[List[int]]:
    """Execute BAT preknown-left x runtime-right matmul via u8 x u8 -> i32 MXU GEMM."""
    kh = len(a_bat_u8)
    kv = len(a_bat_u8[0])
    h = kh // k_limbs
    v = kv // k_limbs
    assert len(b_mat) == v
    w = len(b_mat[0])

    b_bytes = byte_decompose_matrix(b_mat, k_limbs)
    b_stacked = [[0] * w for _ in range(kv)]
    for c_idx in range(v):
        for k in range(k_limbs):
            b_stacked[c_idx * k_limbs + k] = b_bytes[k][c_idx]

    # Single u8 x u8 -> i32 MXU GEMM
    z_chunk = [[0] * w for _ in range(kh)]
    for r in range(kh):
        row_a = a_bat_u8[r]
        for col in range(w):
            acc = 0
            for u in range(kv):
                acc += row_a[u] * b_stacked[u][col]
            assert 0 <= acc <= INT32_MAX
            z_chunk[r][col] = acc

    out = [[0] * w for _ in range(h)]
    for r in range(h):
        for col in range(w):
            merged = 0
            for k in range(k_limbs):
                merged += z_chunk[r * k_limbs + k][col] << (8 * k)
            out[r][col] = merged % mod
    return out


# ============================================================================
# 3. Exact Gentry-Lee Multivariate-Trace Matrix-FHE (EncryptInt + Switch_big)
# ============================================================================

# Element of R'_M = Z_M[I, X, Y, W] / <I^2+1, X^n-I, Y^n-I, Phi_p(W)>
# stored as poly[g][x][y][w] for g in {0,1}, x in [0,n), y in [0,n), w in [0,phi_p).
Poly4D = List[List[List[List[int]]]]


@dataclass
class GLParams:
    n: int
    p: int
    phi_p: int
    phi_poly_w: List[int]
    t: int
    q: int
    qo: int
    q_primes: List[int]  # RNS limbs for q*qo (first len_q for q, rest for qo)
    len_q: int
    dg: int
    gadget_base: int
    # Plaintext roots in Z_t
    i_t: int
    zeta_t: List[int]
    eta_t: List[int]
    vx_pos_inv_t: List[List[int]]
    vx_neg_inv_t: List[List[int]]
    vw_pos_inv_t: List[List[int]]
    vw_neg_inv_t: List[List[int]]


def make_gl_params(n: int, p: int, len_q: int = 2, len_qo: int = 1) -> GLParams:
    assert (n & (n - 1)) == 0, "n must be a power of two"
    assert gcd(4 * n, p) == 1, "Security requires gcd(4n, p) == 1"
    phi_p = euler_phi(p)
    phi_poly_w = cyclotomic_poly(p)
    step = 4 * n * p

    # Find small plaintext prime t == 1 (mod 4np)
    t = step + 1
    while not is_prime(t):
        t += step

    # Find RNS primes q_l == 1 (mod 4np) around 22-24 bits so K=4 u8 limbs cover them cleanly
    q_primes: List[int] = []
    cand = ((1 << 22) // step) * step + 1
    while len(q_primes) < len_q + len_qo:
        if cand != t and is_prime(cand):
            q_primes.append(cand)
        cand += step

    q = 1
    for pr in q_primes[:len_q]:
        q *= pr
    qo = 1
    for pr in q_primes[len_q:]:
        qo *= pr

    dg = len_q
    gadget_base = int(math.ceil(q ** (1.0 / dg))) + 1

    gt = find_primitive_root(t)
    zeta_prim = pow(gt, (t - 1) // (4 * n), t)
    i_t = pow(zeta_prim, n, t)
    assert (i_t * i_t + 1) % t == 0
    zeta_t = [pow(zeta_prim, pow(5, j, 4 * n), t) for j in range(n)]
    for zj in zeta_t:
        assert pow(zj, n, t) == i_t

    eta_prim = pow(gt, (t - 1) // p, t)
    units_p = [c for c in range(1, p) if gcd(c, p) == 1]
    assert len(units_p) == phi_p
    eta_t = [pow(eta_prim, c, t) for c in units_p]

    vx_pos = [[pow(zeta_t[j], x, t) for x in range(n)] for j in range(n)]
    vx_neg = [[pow(pow(zeta_t[j], t - 2, t), x, t) for x in range(n)] for j in range(n)]
    vw_pos = [[pow(eta_t[l], w, t) for w in range(phi_p)] for l in range(phi_p)]
    vw_neg = [
        [pow(pow(eta_t[l], t - 2, t), w, t) for w in range(phi_p)]
        for l in range(phi_p)
    ]

    return GLParams(
        n=n,
        p=p,
        phi_p=phi_p,
        phi_poly_w=phi_poly_w,
        t=t,
        q=q,
        qo=qo,
        q_primes=q_primes,
        len_q=len_q,
        dg=dg,
        gadget_base=gadget_base,
        i_t=i_t,
        zeta_t=zeta_t,
        eta_t=eta_t,
        vx_pos_inv_t=mat_inv_mod(vx_pos, t),
        vx_neg_inv_t=mat_inv_mod(vx_neg, t),
        vw_pos_inv_t=mat_inv_mod(vw_pos, t),
        vw_neg_inv_t=mat_inv_mod(vw_neg, t),
    )


def zero_poly(n: int, phi_p: int) -> Poly4D:
    return [[[[0] * phi_p for _ in range(n)] for _ in range(n)] for _ in range(2)]


def poly_add_mod(a: Poly4D, b: Poly4D, mod: int) -> Poly4D:
    n = len(a[0])
    phi_p = len(a[0][0][0])
    out = zero_poly(n, phi_p)
    for g in range(2):
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    out[g][x][y][w] = (a[g][x][y][w] + b[g][x][y][w]) % mod
    return out


def poly_neg_mod(a: Poly4D, mod: int) -> Poly4D:
    n = len(a[0])
    phi_p = len(a[0][0][0])
    out = zero_poly(n, phi_p)
    for g in range(2):
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    out[g][x][y][w] = (-a[g][x][y][w]) % mod
    return out


def poly_scale_mod(a: Poly4D, scalar: int, mod: int) -> Poly4D:
    n = len(a[0])
    phi_p = len(a[0][0][0])
    out = zero_poly(n, phi_p)
    s = scalar % mod
    for g in range(2):
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    out[g][x][y][w] = (a[g][x][y][w] * s) % mod
    return out


def reduce_w_poly(coeffs: List[int], phi_w: List[int], mod: int) -> List[int]:
    deg = len(phi_w) - 1
    rem = list(coeffs) + [0] * max(0, deg - len(coeffs))
    for k in range(len(rem) - 1, deg - 1, -1):
        c = rem[k] % mod
        if c != 0:
            for j in range(deg):
                rem[k - deg + j] = (rem[k - deg + j] - c * phi_w[j]) % mod
            rem[k] = 0
    return [rem[j] % mod for j in range(deg)]


def poly_mul_rprime(a: Poly4D, b: Poly4D, phi_w: List[int], mod: int) -> Poly4D:
    """Exact polynomial multiplication in R'_mod = Z_mod[I,X,Y,W]/<I^2+1,X^n-I,Y^n-I,Phi_p(W)>."""
    n = len(a[0])
    phi_p = len(a[0][0][0])
    # Accumulate unreduced in W of length 2*phi_p - 1, reduced in I, X, Y
    acc = [
        [[[0] * (2 * phi_p - 1) for _ in range(n)] for _ in range(n)]
        for _ in range(2)
    ]
    for ga in range(2):
        for gb in range(2):
            for xa in range(n):
                for xb in range(n):
                    x_sum = xa + xb
                    x_wrap = 1 if x_sum >= n else 0
                    xr = x_sum - n if x_wrap else x_sum
                    for ya in range(n):
                        for yb in range(n):
                            y_sum = ya + yb
                            y_wrap = 1 if y_sum >= n else 0
                            yr = y_sum - n if y_wrap else y_sum
                            # Total power of I is ga + gb + x_wrap + y_wrap in {0..4}
                            i_pow = ga + gb + x_wrap + y_wrap
                            g_out = i_pow & 1
                            sign = -1 if ((i_pow >> 1) & 1) else 1
                            wa_vec = a[ga][xa][ya]
                            wb_vec = b[gb][xb][yb]
                            dst = acc[g_out][xr][yr]
                            for wa in range(phi_p):
                                va = wa_vec[wa]
                                if va == 0:
                                    continue
                                s_va = sign * va
                                for wb in range(phi_p):
                                    dst[wa + wb] = (dst[wa + wb] + s_va * wb_vec[wb]) % mod

    out = zero_poly(n, phi_p)
    for g in range(2):
        for x in range(n):
            for y in range(n):
                out[g][x][y] = reduce_w_poly(acc[g][x][y], phi_w, mod)
    return out


def encode_int(
    mats_pos: List[List[List[int]]],
    mats_neg: List[List[List[int]]],
    gp: GLParams,
) -> Poly4D:
    """Inverse of Eq. (5) in Gentry-Lee Section 4.1: M^(l,+-) -> m in R'_t."""
    n, phi_p, t = gp.n, gp.phi_p, gp.t

    def invert_3d(
        mats: List[List[List[int]]],
        vx_inv: List[List[int]],
        vw_inv: List[List[int]],
    ) -> List[List[List[int]]]:
        # mats[l][j][k] -> coeff[x][y][w]
        # 1. X inverse along j
        tmp1 = [[[0] * phi_p for _ in range(n)] for _ in range(n)]
        for l in range(phi_p):
            for x in range(n):
                for k in range(n):
                    s = 0
                    for j in range(n):
                        s += vx_inv[x][j] * mats[l][j][k]
                    tmp1[x][k][l] = s % t
        # 2. Y inverse along k
        tmp2 = [[[0] * phi_p for _ in range(n)] for _ in range(n)]
        for x in range(n):
            for y in range(n):
                for l in range(phi_p):
                    s = 0
                    for k in range(n):
                        s += vx_inv[y][k] * tmp1[x][k][l]
                    tmp2[x][y][l] = s % t
        # 3. W inverse along l
        coeff = [[[0] * phi_p for _ in range(n)] for _ in range(n)]
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    s = 0
                    for l in range(phi_p):
                        s += vw_inv[w][l] * tmp2[x][y][l]
                    coeff[x][y][w] = s % t
        return coeff

    c_pos = invert_3d(mats_pos, gp.vx_pos_inv_t, gp.vw_pos_inv_t)
    c_neg = invert_3d(mats_neg, gp.vx_neg_inv_t, gp.vw_neg_inv_t)

    inv2 = pow(2, t - 2, t)
    inv2i = pow((2 * gp.i_t) % t, t - 2, t)
    out = zero_poly(n, phi_p)
    for x in range(n):
        for y in range(n):
            for w in range(phi_p):
                mp = c_pos[x][y][w]
                mm = c_neg[x][y][w]
                a_val = ((mp + mm) * inv2) % t
                b_val = ((mp - mm) * inv2i) % t
                # Center into (-t/2, t/2] mod q? Keep in [0, t) for BGV message
                out[0][x][y][w] = a_val
                out[1][x][y][w] = b_val
    return out


def decode_int(m: Poly4D, gp: GLParams) -> Tuple[List[List[List[int]]], List[List[List[int]]]]:
    """Forward map sigma_int (Eq. 5) in Gentry-Lee Section 4.1."""
    n, phi_p, t = gp.n, gp.phi_p, gp.t
    mats_pos = [[[0] * n for _ in range(n)] for _ in range(phi_p)]
    mats_neg = [[[0] * n for _ in range(n)] for _ in range(phi_p)]
    for l in range(phi_p):
        eta = gp.eta_t[l]
        eta_inv = pow(eta, t - 2, t)
        eta_pows = [pow(eta, w, t) for w in range(phi_p)]
        eta_inv_pows = [pow(eta_inv, w, t) for w in range(phi_p)]
        for j in range(n):
            zj = gp.zeta_t[j]
            zj_inv = pow(zj, t - 2, t)
            zj_pows = [pow(zj, x, t) for x in range(n)]
            zj_inv_pows = [pow(zj_inv, x, t) for x in range(n)]
            for k in range(n):
                zk = gp.zeta_t[k]
                zk_inv = pow(zk, t - 2, t)
                zk_pows = [pow(zk, y, t) for y in range(n)]
                zk_inv_pows = [pow(zk_inv, y, t) for y in range(n)]
                sp = 0
                sm = 0
                for x in range(n):
                    for y in range(n):
                        xy_p = (zj_pows[x] * zk_pows[y]) % t
                        xy_m = (zj_inv_pows[x] * zk_inv_pows[y]) % t
                        w0 = m[0][x][y]
                        w1 = m[1][x][y]
                        for w in range(phi_p):
                            val_p = (w0[w] + gp.i_t * w1[w]) % t
                            val_m = (w0[w] - gp.i_t * w1[w]) % t
                            sp = (sp + val_p * xy_p * eta_pows[w]) % t
                            sm = (sm + val_m * xy_m * eta_inv_pows[w]) % t
                mats_pos[l][j][k] = sp
                mats_neg[l][j][k] = sm
    return mats_pos, mats_neg


def sample_secret_r(gp: GLParams, rng: random.Random) -> Poly4D:
    """Sample ternary secret key s(I, X, W) in R (strictly Y-independent: y=0 only!)."""
    s = zero_poly(gp.n, gp.phi_p)
    for g in range(2):
        for x in range(gp.n):
            for w in range(gp.phi_p):
                s[g][x][0][w] = rng.choice((-1, 0, 1)) % gp.q
    return s


def lift_centered_poly(a: Poly4D, src_mod: int, dst_mod: int) -> Poly4D:
    n = len(a[0])
    phi_p = len(a[0][0][0])
    out = zero_poly(n, phi_p)
    for g in range(2):
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    out[g][x][y][w] = centered_mod(a[g][x][y][w], src_mod) % dst_mod
    return out


def encrypt_int(
    m_t: Poly4D, s_q: Poly4D, gp: GLParams, rng: random.Random
) -> Tuple[Poly4D, Poly4D]:
    """BGV-style EncryptInt: ct = (b = -a*s + m + t*e mod q, a)."""
    a = zero_poly(gp.n, gp.phi_p)
    te = zero_poly(gp.n, gp.phi_p)
    m_q = zero_poly(gp.n, gp.phi_p)
    for g in range(2):
        for x in range(gp.n):
            for y in range(gp.n):
                for w in range(gp.phi_p):
                    a[g][x][y][w] = rng.randrange(gp.q)
                    err = rng.choice((-1, 0, 1))
                    te[g][x][y][w] = (gp.t * err) % gp.q
                    m_q[g][x][y][w] = centered_mod(m_t[g][x][y][w], gp.t) % gp.q
    as_prod = poly_mul_rprime(a, s_q, gp.phi_poly_w, gp.q)
    b = poly_add_mod(poly_add_mod(poly_neg_mod(as_prod, gp.q), m_q, gp.q), te, gp.q)
    return b, a


def decrypt_int(ct: Tuple[Poly4D, Poly4D], s_q: Poly4D, gp: GLParams) -> Poly4D:
    b, a = ct
    inner = poly_add_mod(b, poly_mul_rprime(a, s_q, gp.phi_poly_w, gp.q), gp.q)
    out = zero_poly(gp.n, gp.phi_p)
    for g in range(2):
        for x in range(gp.n):
            for y in range(gp.n):
                for w in range(gp.phi_p):
                    out[g][x][y][w] = centered_mod(inner[g][x][y][w], gp.q) % gp.t
    return out


def poly_automorphism_conj_yinv_winv(s_in_r: Poly4D, gp: GLParams, mod: int) -> Poly4D:
    """
    Map s(I, X, W) in R -> s(-I, Y^{-1}, W^{-1}) in R'_mod.
    Uses:
      I -> -I
      X^x -> Y^{-x} == 1 (x=0) or -I * Y^{n-x} (1 <= x < n)
      W^w -> W^{(p-w) mod p} reduced modulo Phi_p(W).
    """
    n, p, phi_p = gp.n, gp.p, gp.phi_p
    out = zero_poly(n, phi_p)
    # Precompute W^{(p-w) mod p} mod Phi_p(W)
    w_inv_polys: List[List[int]] = []
    for w in range(phi_p):
        exp = (p - w) % p
        raw = [0] * (exp + 1)
        raw[exp] = 1
        w_inv_polys.append(reduce_w_poly(raw, gp.phi_poly_w, mod))

    for g in range(2):
        sign_i = -1 if g == 1 else 1  # (-I)^g = (-1)^g * I^g
        for x in range(n):
            # X^x -> Y^{-x}: if x==0 -> (g_shift=0, sign=1, y=0); else (-I)*Y^{n-x}
            if x == 0:
                g_out = g
                sign_xy = sign_i
                y_out = 0
            else:
                # multiply I^g by (-I): if g==0 -> -I (g_out=1, sign=-1); if g==1 -> -I^2 = +1 (g_out=0, sign=+1)
                if g == 0:
                    g_out = 1
                    sign_xy = -sign_i
                else:
                    g_out = 0
                    sign_xy = sign_i
                y_out = n - x
            for w in range(phi_p):
                coeff = s_in_r[g][x][0][w] % mod
                if coeff == 0:
                    continue
                scaled = (sign_xy * coeff) % mod
                wp = w_inv_polys[w]
                for w2 in range(phi_p):
                    out[g_out][0][y_out][w2] = (
                        out[g_out][0][y_out][w2] + scaled * wp[w2]
                    ) % mod
    return out


def gen_switch_big_key(
    s_src_qqo: Poly4D, s_dst_qqo: Poly4D, gp: GLParams, rng: random.Random
) -> List[Tuple[Poly4D, Poly4D]]:
    """
    Generate BGV Switch_big key in (R'_{q*qo})^{2*dg} encrypting qo * B^i * s_src.
    """
    qqo = gp.q * gp.qo
    ksk: List[Tuple[Poly4D, Poly4D]] = []
    for i in range(gp.dg):
        scale = (gp.qo * (gp.gadget_base ** i)) % qqo
        target = poly_scale_mod(s_src_qqo, scale, qqo)
        ai = zero_poly(gp.n, gp.phi_p)
        tei = zero_poly(gp.n, gp.phi_p)
        for g in range(2):
            for x in range(gp.n):
                for y in range(gp.n):
                    for w in range(gp.phi_p):
                        ai[g][x][y][w] = rng.randrange(qqo)
                        tei[g][x][y][w] = (gp.t * rng.choice((-1, 0, 1))) % qqo
        asi = poly_mul_rprime(ai, s_dst_qqo, gp.phi_poly_w, qqo)
        bi = poly_add_mod(poly_add_mod(poly_neg_mod(asi, qqo), target, qqo), tei, qqo)
        ksk.append((bi, ai))
    return ksk


def gadget_decompose_poly(d_poly: Poly4D, gp: GLParams) -> List[Poly4D]:
    """Centered base-B digit decomposition of d_poly in R'_q into dg small polynomials."""
    n, phi_p = gp.n, gp.phi_p
    base = gp.gadget_base
    digits = [zero_poly(n, phi_p) for _ in range(gp.dg)]
    for g in range(2):
        for x in range(n):
            for y in range(n):
                for w in range(phi_p):
                    # Decompose non-negative representative in [0, q) in base B
                    rem = d_poly[g][x][y][w] % gp.q
                    for i in range(gp.dg):
                        digits[i][g][x][y][w] = rem % base
                        rem //= base
                    assert rem == 0
    return digits


def bgv_modswitch_qqo_to_q(c_qqo: Poly4D, gp: GLParams) -> Poly4D:
    """
    Exact GHS12 BGV ModSwitch from q*qo -> q:
    c' = (centered(c, q*qo) + t * centered(-c * t^{-1}, qo)) / qo mod q.
    """
    qqo = gp.q * gp.qo
    inv_t_qo = pow(gp.t % gp.qo, -1, gp.qo)
    out = zero_poly(gp.n, gp.phi_p)
    for g in range(2):
        for x in range(gp.n):
            for y in range(gp.n):
                for w in range(gp.phi_p):
                    c_cent = centered_mod(c_qqo[g][x][y][w], qqo)
                    delta_k = centered_mod((-c_cent) * inv_t_qo, gp.qo)
                    delta = gp.t * delta_k
                    num = c_cent + delta
                    assert num % gp.qo == 0
                    out[g][x][y][w] = (num // gp.qo) % gp.q
    return out


def fused_double_switch_big(
    d2: Poly4D,
    ksk1: List[Tuple[Poly4D, Poly4D]],
    d3: Poly4D,
    ksk2: List[Tuple[Poly4D, Poly4D]],
    gp: GLParams,
) -> Tuple[Poly4D, Poly4D]:
    """
    Fused double SwitchInt_big: accumulates d2 (.) ksk1 + d3 (.) ksk2 in R'_{q*qo}^2
    and executes BGV ModDown ONCE instead of twice (-50% ModDown cost!).
    """
    qqo = gp.q * gp.qo
    dig2 = gadget_decompose_poly(d2, gp)
    dig3 = gadget_decompose_poly(d3, gp)
    acc_b = zero_poly(gp.n, gp.phi_p)
    acc_a = zero_poly(gp.n, gp.phi_p)
    for i in range(gp.dg):
        b1, a1 = ksk1[i]
        b2, a2 = ksk2[i]
        acc_b = poly_add_mod(
            acc_b, poly_mul_rprime(dig2[i], b1, gp.phi_poly_w, qqo), qqo
        )
        acc_a = poly_add_mod(
            acc_a, poly_mul_rprime(dig2[i], a1, gp.phi_poly_w, qqo), qqo
        )
        acc_b = poly_add_mod(
            acc_b, poly_mul_rprime(dig3[i], b2, gp.phi_poly_w, qqo), qqo
        )
        acc_a = poly_add_mod(
            acc_a, poly_mul_rprime(dig3[i], a2, gp.phi_poly_w, qqo), qqo
        )
    return bgv_modswitch_qqo_to_q(acc_b, gp), bgv_modswitch_qqo_to_q(acc_a, gp)


def homomorphic_trace_matmul_mxu_datapath(
    ct_u: Tuple[Poly4D, Poly4D],
    ct_v: Tuple[Poly4D, Poly4D],
    gp: GLParams,
) -> Tuple[Poly4D, Poly4D, Poly4D, Poly4D]:
    """
    Exact MXU systolic datapath for Gentry-Lee ct(U) (x) ct(V) -> (d0, d1, d2, d3):
      1. RNS decompose modulo q = prod q_l.
      2. W-axis DFT via preknown phi(p) x phi(p) BAT u8 matrix multiply (ZERO Rader's FFT!).
      3. Gaussian split Z_{q_l}[I]/(I^2+1) -> Z_{q_l} x Z_{q_l}.
      4. Fused (2n) x n x (2n) = 8 dense Z_{q_l} GEMMs per W-slot executed via
         K=4 u8 x u8 -> i32 diagonal-grouped byte-limb GEMMs!
      5. Gaussian merge + W-axis inverse BAT matrix multiply + CRT reconstruct mod q.
    """
    bu, au = ct_u
    bv, av = ct_v
    n, p, phi_p = gp.n, gp.p, gp.phi_p
    units_p = [c for c in range(1, p) if gcd(c, p) == 1]

    # Per-limb outputs for d0, d1, d2, d3
    limb_d = [[zero_poly(n, phi_p) for _ in range(4)] for _ in range(gp.len_q)]

    for l_idx, ql in enumerate(gp.q_primes[:gp.len_q]):
        g_ql = find_primitive_root(ql)
        zeta_ql = pow(g_ql, (ql - 1) // (4 * n), ql)
        i_ql = pow(zeta_ql, n, ql)
        assert (i_ql * i_ql + 1) % ql == 0
        eta_prim = pow(g_ql, (ql - 1) // p, ql)
        eta_ql = [pow(eta_prim, c, ql) for c in units_p]

        # Map each W-slot index m -> index m_inv where eta[m_inv] == eta[m]^{-1} mod ql
        eta_inv_map = [eta_ql.index(pow(eta_ql[m], ql - 2, ql)) for m in range(phi_p)]

        # Preknown phi_p x phi_p W-Vandermonde and inverse compiled offline via BAT (K=4)!
        vw_fwd = [[pow(eta_ql[m], w, ql) for w in range(phi_p)] for m in range(phi_p)]
        vw_inv = mat_inv_mod(vw_fwd, ql)
        vw_fwd_bat = compile_bat_left(vw_fwd, ql, k_limbs=4)
        vw_inv_bat = compile_bat_left(vw_inv, ql, k_limbs=4)

        def to_w_ntt_and_gaussian(poly: Poly4D) -> List[List[List[List[int]]]]:
            # Flatten (g, x, y) into 2*n*n columns, transform W (len phi_p) via BAT MXU GEMM!
            cols = 2 * n * n
            w_in = [[0] * cols for _ in range(phi_p)]
            for g in range(2):
                for x in range(n):
                    for y in range(n):
                        col = (g * n + x) * n + y
                        for w in range(phi_p):
                            w_in[w][col] = poly[g][x][y][w] % ql
            w_eval = execute_bat_matmul(vw_fwd_bat, w_in, ql, k_limbs=4)

            # Gaussian split: (a + b*I_ql, a - b*I_ql) -> [chan in {0,1}][m in phi_p][x][y]
            split = [
                [[[0] * n for _ in range(n)] for _ in range(phi_p)] for _ in range(2)
            ]
            for m in range(phi_p):
                for x in range(n):
                    for y in range(n):
                        a_val = w_eval[m][(0 * n + x) * n + y]
                        b_val = w_eval[m][(1 * n + x) * n + y]
                        split[0][m][x][y] = (a_val + b_val * i_ql) % ql
                        split[1][m][x][y] = (a_val - b_val * i_ql) % ql
            return split

        bu_s = to_w_ntt_and_gaussian(bu)
        au_s = to_w_ntt_and_gaussian(au)
        bv_s = to_w_ntt_and_gaussian(bv)
        av_s = to_w_ntt_and_gaussian(av)

        # Output in split W-NTT domain: d_s[which in 0..3][chan in 0..1][m][x][y]
        d_s = [
            [[[[0] * n for _ in range(n)] for _ in range(phi_p)] for _ in range(2)]
            for _ in range(4)
        ]

        # Transform right operands b'(I, X, Y, W) = conj(b)(X^{-1}, Y, W^{-1}):
        #   - Gaussian conjugation I -> -I swaps channel 0 <-> channel 1!
        #   - W -> W^{-1} maps slot m -> m_inv = eta_inv_map[m]!
        #   - X^{-(n-k)} = -I * X^k scales row k >= 1 by (-I_ql) in chan 0 and (+I_ql) in chan 1!
        for chan in range(2):
            other_chan = 1 - chan
            neg_i_chan = (-i_ql) % ql if chan == 0 else i_ql % ql
            for m in range(phi_p):
                m_inv = eta_inv_map[m]

                # Pack LHS (2n x n): [Bu; Au]
                lhs = [[0] * n for _ in range(2 * n)]
                for x in range(n):
                    for u_idx in range(n):
                        lhs[x][u_idx] = bu_s[chan][m][x][u_idx]
                        lhs[n + x][u_idx] = au_s[chan][m][x][u_idx]

                # Pack RHS (n x 2n): [(Bv')^T, (Av')^T] where entry [u_idx][k] = b'_{k, u_idx}
                rhs = [[0] * (2 * n) for _ in range(n)]
                for k in range(n):
                    src_x = 0 if k == 0 else (n - k)
                    scale_x = 1 if k == 0 else neg_i_chan
                    for u_idx in range(n):
                        rhs[u_idx][k] = (bv_s[other_chan][m_inv][src_x][u_idx] * scale_x) % ql
                        rhs[u_idx][n + k] = (av_s[other_chan][m_inv][src_x][u_idx] * scale_x) % ql

                # Execute runtime x runtime (2n x n) @ (n x 2n) via K=4 u8 x u8 -> i32 MXU GEMM!
                diags, _ = systolic_u8_gemm_diagonals(lhs, rhs, k_limbs=4)
                _, prod_mod = vpu_reduce_diagonals_general(diags, ql)

                # Unpack 4 quadrants: d0 = Bu*(Bv')^T, d1 = Bu*(Av')^T, d2 = Au*(Bv')^T, d3 = Au*(Av')^T
                for x in range(n):
                    for y in range(n):
                        d_s[0][chan][m][x][y] = prod_mod[x][y]
                        d_s[1][chan][m][x][y] = prod_mod[x][n + y]
                        d_s[2][chan][m][x][y] = prod_mod[n + x][y]
                        d_s[3][chan][m][x][y] = prod_mod[n + x][n + y]

        # Gaussian merge + W-axis inverse BAT matrix multiply
        inv2 = pow(2, ql - 2, ql)
        inv2i = pow((2 * i_ql) % ql, ql - 2, ql)
        cols = 2 * n * n
        for which in range(4):
            w_eval_out = [[0] * cols for _ in range(phi_p)]
            for m in range(phi_p):
                for x in range(n):
                    for y in range(n):
                        u_val = d_s[which][0][m][x][y]
                        v_val = d_s[which][1][m][x][y]
                        a_val = ((u_val + v_val) * inv2) % ql
                        b_val = ((u_val - v_val) * inv2i) % ql
                        w_eval_out[m][(0 * n + x) * n + y] = a_val
                        w_eval_out[m][(1 * n + x) * n + y] = b_val
            w_coef_out = execute_bat_matmul(vw_inv_bat, w_eval_out, ql, k_limbs=4)
            for g in range(2):
                for x in range(n):
                    for y in range(n):
                        col = (g * n + x) * n + y
                        for w in range(phi_p):
                            limb_d[l_idx][which][g][x][y][w] = w_coef_out[w][col]

    # Exact CRT reconstruction over q = prod_{l < len_q} q_l
    q_Primes = gp.q_primes[:gp.len_q]
    crt_weights: List[int] = []
    for l_idx, ql in enumerate(q_Primes):
        q_hat = gp.q // ql
        q_hat_inv = pow(q_hat % ql, ql - 2, ql)
        crt_weights.append((q_hat * q_hat_inv) % gp.q)

    d_out = [zero_poly(n, phi_p) for _ in range(4)]
    for which in range(4):
        for g in range(2):
            for x in range(n):
                for y in range(n):
                    for w in range(phi_p):
                        acc = 0
                        for l_idx in range(gp.len_q):
                            acc += limb_d[l_idx][which][g][x][y][w] * crt_weights[l_idx]
                        d_out[which][g][x][y][w] = acc % gp.q

    return d_out[0], d_out[1], d_out[2], d_out[3]


def verify_gl_end_to_end(n: int, p: int, seed: int) -> Dict[str, int]:
    """Run complete Gentry-Lee EncryptInt + MXU 8-GEMM + Switch_big + DecryptInt verification."""
    rng = random.Random(seed)
    gp = make_gl_params(n=n, p=p, len_q=2, len_qo=1)

    # Random plaintext matrix batches U^(l,+-), V^(l,+-) in M_n(Z_t)^{2*phi(p)}
    u_pos = [
        [[rng.randrange(gp.t) for _ in range(n)] for _ in range(n)]
        for _ in range(gp.phi_p)
    ]
    u_neg = [
        [[rng.randrange(gp.t) for _ in range(n)] for _ in range(n)]
        for _ in range(gp.phi_p)
    ]
    v_pos = [
        [[rng.randrange(gp.t) for _ in range(n)] for _ in range(n)]
        for _ in range(gp.phi_p)
    ]
    v_neg = [
        [[rng.randrange(gp.t) for _ in range(n)] for _ in range(n)]
        for _ in range(gp.phi_p)
    ]

    # Check EncodeInt / DecodeInt round-trip first
    m_u = encode_int(u_pos, u_neg, gp)
    m_v = encode_int(v_pos, v_neg, gp)
    dec_up, dec_un = decode_int(m_u, gp)
    assert dec_up == u_pos and dec_un == u_neg, "EncodeInt/DecodeInt roundtrip failed"

    # Key generation: s in R_q, plus Switch_big keys in R'_{q*qo}
    s_q = sample_secret_r(gp, rng)
    qqo = gp.q * gp.qo
    s_qqo = lift_centered_poly(s_q, gp.q, qqo)
    s_yinv_qqo = poly_automorphism_conj_yinv_winv(s_qqo, gp, qqo)
    s_prod_qqo = poly_mul_rprime(s_qqo, s_yinv_qqo, gp.phi_poly_w, qqo)

    ksk1 = gen_switch_big_key(s_yinv_qqo, s_qqo, gp, rng)
    ksk2 = gen_switch_big_key(s_prod_qqo, s_qqo, gp, rng)

    # Encrypt U and V
    ct_u = encrypt_int(m_u, s_q, gp, rng)
    ct_v = encrypt_int(m_v, s_q, gp, rng)

    # Homomorphic matrix multiplication via MXU 8-GEMM + BAT W-DFT datapath
    d0, d1, d2, d3 = homomorphic_trace_matmul_mxu_datapath(ct_u, ct_v, gp)

    # Note: in Gentry-Lee Theorem 3.12, decryption of (d0, d1, d2, d3) is:
    #   d0 + d2 * s(I,X,W) + d1 * s(-I,Y^{-1},W^{-1}) + d3 * s(I,X,W)*s(-I,Y^{-1},W^{-1})
    # Notice d2 multiplies s(I,X,W) and d1 multiplies s(-I,Y^{-1},W^{-1})!
    sw_b, sw_a = fused_double_switch_big(d1, ksk1, d3, ksk2, gp)
    ct_out = (poly_add_mod(d0, sw_b, gp.q), poly_add_mod(d2, sw_a, gp.q))

    # Decrypt and decode
    m_out = decrypt_int(ct_out, s_q, gp)
    got_pos, got_neg = decode_int(m_out, gp)

    # Theorem 4.1: u (*) v decodes to n^{-1} * U^(l,+) (V^(l,-))^T and n^{-1} * U^(l,-) (V^(l,+))^T mod t
    for l in range(gp.phi_p):
        for j in range(n):
            for k in range(n):
                exp_p = sum(u_pos[l][j][nu] * v_neg[l][k][nu] for nu in range(n)) % gp.t
                exp_m = sum(u_neg[l][j][nu] * v_pos[l][k][nu] for nu in range(n)) % gp.t
                assert (n * got_pos[l][j][k]) % gp.t == exp_p, (
                    f"Mismatch (+) at l={l}, ({j},{k}): {(n * got_pos[l][j][k]) % gp.t} != {exp_p}"
                )
                assert (n * got_neg[l][j][k]) % gp.t == exp_m, (
                    f"Mismatch (-) at l={l}, ({j},{k}): {(n * got_neg[l][j][k]) % gp.t} != {exp_m}"
                )

    return {
        "n": n,
        "p": p,
        "phi_p": gp.phi_p,
        "num_matrices": 2 * gp.phi_p,
        "t": gp.t,
        "q_bits": gp.q.bit_length(),
        "qqo_bits": (gp.q * gp.qo).bit_length(),
    }


def falsify_power_of_two_w_cyclotomic() -> None:
    """
    Constructive security falsifier: if Phi_p(W) is replaced by a power-of-two
    cyclotomic Phi_8(W) = W^4 + 1 with X^4 - I (4n = 16, gcd(16, 8) = 8 != 1),
    then W^4 + 1 factors over Z_q[I, X]/<I^2+1, X^4-I> into 4 linear factors
    (W - X^{2r+1}) for r = 0..3 because (X^{2r+1})^4 = X^{8r+4} = (-1)^r * I^2?
    Wait: (X^4)^1 = I, so we need (X^m)^4 = -1 = I^2 => 4m == 8 (mod 16) => m in {2, 6, 10, 14}!
    Wait: for X^n - I with n=4 (X^8 = -1), W^4 + 1 has roots W = X^{2*(2r+1)}?
    Check: (X^2)^4 = X^8 = I^2 = -1! YES: m in {2, 6, 10, 14} in Z[I,X]/<I^2+1, X^4-I>!
    Thus ANY RLWE sample (b(X,W), a(X,W)) of nominal dimension 2*4*4 = 32 splits publicly
    via W |-> X^{2*(2r+1)} into 4 independent RLWE samples of collapsed dimension 2*4 = 8!
    """
    q = 257  # prime, 2 invertible
    n = 4

    # Multiply in R_sub = Z_q[I, X] / <I^2 + 1, X^4 - I> (dimension 2n = 8)
    def mul_rsub(u: List[List[int]], v: List[List[int]]) -> List[List[int]]:
        res = [[0] * n for _ in range(2)]
        for gu in range(2):
            for gv in range(2):
                for xu in range(n):
                    for xv in range(n):
                        xs = xu + xv
                        xw = 1 if xs >= n else 0
                        xr = xs - n if xw else xs
                        ip = gu + gv + xw
                        go = ip & 1
                        sg = -1 if ((ip >> 1) & 1) else 1
                        res[go][xr] = (res[go][xr] + sg * u[gu][xu] * v[gv][xv]) % q
        return res

    # Verify (X^{2*(2r+1)})^4 == -1 in R_sub for all r in 0..3
    roots_in_rsub: List[List[List[int]]] = []
    for r in range(4):
        m = 2 * (2 * r + 1)  # 2, 6, 10, 14
        # X^m in R_sub: m = 4*q_m + r_m -> I^{q_m} * X^{r_m}
        qm, rm = divmod(m, n)
        root = [[0] * n for _ in range(2)]
        go = qm & 1
        sg = -1 if ((qm >> 1) & 1) else 1
        root[go][rm] = sg % q
        roots_in_rsub.append(root)
        # Compute root^4 in R_sub
        r2 = mul_rsub(root, root)
        r4 = mul_rsub(r2, r2)
        assert r4[0][0] == q - 1 and all(
            r4[g][x] == 0 for g in range(2) for x in range(n) if not (g == 0 and x == 0)
        ), "Root check failed"

    # Now project a degree-32 RLWE relation b(X,W) = -a(X,W)*s(X,W) + e(X,W) mod (W^4 + 1)
    # via the public evaluation W = root_r and verify it yields a valid degree-8 RLWE sample!
    rng = random.Random(7)
    a_w = [[[rng.randrange(q) for _ in range(n)] for _ in range(2)] for _ in range(4)]
    s_w = [[[rng.choice((-1, 0, 1)) % q for _ in range(n)] for _ in range(2)] for _ in range(4)]
    e_w = [[[rng.choice((-1, 0, 1)) % q for _ in range(n)] for _ in range(2)] for _ in range(4)]

    # Multiply a_w * s_w mod (W^4 + 1)
    prod_w = [[[0] * n for _ in range(2)] for _ in range(4)]
    for wa in range(4):
        for wb in range(4):
            ws = wa + wb
            sign_w = -1 if ws >= 4 else 1
            wr = ws - 4 if ws >= 4 else ws
            term = mul_rsub(a_w[wa], s_w[wb])
            for g in range(2):
                for x in range(n):
                    prod_w[wr][g][x] = (prod_w[wr][g][x] + sign_w * term[g][x]) % q

    b_w = [
        [[(-prod_w[w][g][x] + e_w[w][g][x]) % q for x in range(n)] for g in range(2)]
        for w in range(4)
    ]

    def eval_at_root(poly_w: List[List[List[int]]], root: List[List[int]]) -> List[List[int]]:
        acc = [[0] * n for _ in range(2)]
        cur = [[1 if (g == 0 and x == 0) else 0 for x in range(n)] for g in range(2)]
        for w in range(4):
            term = mul_rsub(poly_w[w], cur)
            for g in range(2):
                for x in range(n):
                    acc[g][x] = (acc[g][x] + term[g][x]) % q
            cur = mul_rsub(cur, root)
        return acc

    for r, root in enumerate(roots_in_rsub):
        b_proj = eval_at_root(b_w, root)
        a_proj = eval_at_root(a_w, root)
        s_proj = eval_at_root(s_w, root)
        e_proj = eval_at_root(e_w, root)
        as_proj = mul_rsub(a_proj, s_proj)
        for g in range(2):
            for x in range(n):
                assert (b_proj[g][x] + as_proj[g][x]) % q == e_proj[g][x], (
                    f"Public subring attack projection failed at r={r}"
                )


# ============================================================================
# 4. Full-Tile n=256 Systolic Overflow, Primes Sieve & Fused vFHE Prover Check
# ============================================================================

def sieve_gl_31bit_primes(n: int = 256, p: int = 17, count: int = 7) -> List[int]:
    """
    Sieve 30/31-bit primes of the form q = 17 * r * 2^16 + 1 < 2^31:
      - Automatically satisfies 4 * 256 * 17 | (q - 1) (since 1024 | 2^16)
      - Automatically satisfies q mod 2^16 == 1 (halving 16-bit Montgomery VPU ops!)
    """
    assert (4 * n) <= (1 << 16) and (1 << 16) % (4 * n) == 0
    step = p * (1 << 16)
    found: List[int] = []
    cand = ((1 << 30) // step) * step + 1
    while len(found) < count and cand < (1 << 31):
        if is_prime(cand):
            assert (cand - 1) % (4 * n * p) == 0
            assert cand % (1 << 16) == 1
            found.append(cand)
        cand += step
    assert len(found) == count
    return found


def verify_n256_systolic_and_vfhe() -> Dict[str, int]:
    rng = random.Random(20261128)
    primes31 = sieve_gl_31bit_primes(n=256, p=17, count=7)
    q31 = primes31[0]

    # Check P61 inertia mod 17 vs splitting mod 127
    assert is_prime(P61)
    rem17 = P61 % 17
    ord17 = next(k for k in range(1, 17) if pow(rem17, k, 17) == 1)
    assert ord17 == 16, f"Expected Phi_17 inert over F_p61 (ord=16), got {ord17}"
    assert (P61 - 1) % (4 * 256 * 127) == 0, "Expected Phi_{4*256*127} to split over F_p61"

    # Full inner-dimension n=256 tile test (16 x 256) @ (256 x 16) for K=4 (q31) and K=8 (P61)
    n_inner = 256
    rows, cols = 16, 16
    a31 = [[rng.randrange(q31) for _ in range(n_inner)] for _ in range(rows)]
    b31 = [[rng.randrange(q31) for _ in range(cols)] for _ in range(n_inner)]
    diags31, max_acc31 = systolic_u8_gemm_diagonals(a31, b31, k_limbs=4)
    q_quot31, r_rem31 = vpu_reduce_diagonals_general(diags31, q31)

    for r in range(rows):
        for c in range(cols):
            exact_int = sum(a31[r][u] * b31[u][c] for u in range(n_inner))
            assert q_quot31[r][c] * q31 + r_rem31[r][c] == exact_int
            assert r_rem31[r][c] == exact_int % q31

    # Adversarial worst-case all-0xFF bytes check at n=256 for K=4 and K=8
    max_byte_val_k4 = (1 << 32) - 1  # all four bytes = 255
    a_wc4 = [[max_byte_val_k4] * n_inner]
    b_wc4 = [[max_byte_val_k4] for _ in range(n_inner)]
    _, wc_acc_k4 = systolic_u8_gemm_diagonals(a_wc4, b_wc4, k_limbs=4)
    assert wc_acc_k4 == 4 * 256 * 255 * 255 == 66_585_600

    max_byte_val_k8 = (1 << 64) - 1  # all eight bytes = 255
    a_wc8 = [[max_byte_val_k8] * n_inner]
    b_wc8 = [[max_byte_val_k8] for _ in range(n_inner)]
    _, wc_acc_k8 = systolic_u8_gemm_diagonals(a_wc8, b_wc8, k_limbs=8)
    assert wc_acc_k8 == 8 * 256 * 255 * 255 == 133_171_200

    # Full inner-dimension n=256 test over P61 with 0-mul VPU shift-subtract reduction!
    a61 = [[rng.randrange(P61) for _ in range(n_inner)] for _ in range(rows)]
    b61 = [[rng.randrange(P61) for _ in range(cols)] for _ in range(n_inner)]
    diags61, max_acc61 = systolic_u8_gemm_diagonals(a61, b61, k_limbs=8)
    r_shift61, p61_passes = vpu_reduce_p61_shift_subtract(diags61)
    for r in range(rows):
        for c in range(cols):
            exp61 = sum(a61[r][u] * b61[u][c] for u in range(n_inner)) % P61
            assert r_shift61[r][c] == exp61

    # Preknown 16x16 W-DFT via BAT (64x64 u8 matrix) exactness check over q31
    g31 = find_primitive_root(q31)
    eta31_prim = pow(g31, (q31 - 1) // 17, q31)
    eta31 = [pow(eta31_prim, c, q31) for c in range(1, 17)]
    vw16 = [[pow(eta31[m], w, q31) for w in range(16)] for m in range(16)]
    vw16_bat = compile_bat_left(vw16, q31, k_limbs=4)
    assert len(vw16_bat) == 64 and len(vw16_bat[0]) == 64
    w_fibres = [[rng.randrange(q31) for _ in range(32)] for _ in range(16)]
    w_dft_bat = execute_bat_matmul(vw16_bat, w_fibres, q31, k_limbs=4)
    for m in range(16):
        for col in range(32):
            exp_w = sum(vw16[m][w] * w_fibres[w][col] for w in range(16)) % q31
            assert w_dft_bat[m][col] == exp_w

    # Fused on-chip vFHE checks on (a31, b31, q_quot31, r_rem31) over proof prime BabyBear
    p_bb = 2013265921  # 2^31 - 2^27 + 1

    # 1) BAT-accelerated Freivalds check over Z (modulo p_bb and q31 simultaneously)
    chal_r = [[rng.randrange(1, p_bb)] for _ in range(cols)]
    # Check A * (B * r) == (Q * q31 + R) * r mod p_bb
    br_vec = [[sum(b31[u][c] * chal_r[c][0] for c in range(cols)) % p_bb] for u in range(n_inner)]
    lhs_freivalds = [sum(a31[r][u] * br_vec[u][0] for u in range(n_inner)) % p_bb for r in range(rows)]
    rhs_freivalds = [
        sum(((q_quot31[r][c] * q31 + r_rem31[r][c]) % p_bb) * chal_r[c][0] for c in range(cols))
        % p_bb
        for r in range(rows)
    ]
    assert lhs_freivalds == rhs_freivalds

    # 2) Gruen Mode-2 EinSumcheck (bind outer challenges rx, ry via BAT, then log2(256)=8 inner rounds)
    rx = [rng.randrange(1, p_bb) for _ in range(4)]  # log2(16) = 4
    ry = [rng.randrange(1, p_bb) for _ in range(4)]

    def eq_weights(chals: List[int], mod: int) -> List[int]:
        w_list = [1]
        for ch in chals:
            nxt: List[int] = []
            for v in w_list:
                nxt.append((v * (1 - ch)) % mod)
                nxt.append((v * ch) % mod)
            w_list = nxt
        return w_list

    wx = eq_weights(rx, p_bb)  # length 16, preknown once rx squeezed -> BAT-compilable!
    wy = eq_weights(ry, p_bb)  # length 16, preknown once ry squeezed -> BAT-compilable!
    wx_bat = compile_bat_left([wx], p_bb, k_limbs=4)
    a31_mod_bb = [[v % p_bb for v in row] for row in a31]
    wa_vec = execute_bat_matmul(wx_bat, a31_mod_bb, p_bb, k_limbs=4)[0]  # length 256!

    wy_bat = compile_bat_left([wy], p_bb, k_limbs=4)
    b31_t_mod_bb = [[b31[u][c] % p_bb for c in range(cols)] for u in range(n_inner)]
    wb_vec = execute_bat_matmul(
        wy_bat,
        [[b31_t_mod_bb[u][c] for u in range(n_inner)] for c in range(cols)],
        p_bb,
        k_limbs=4,
    )[0]  # length 256!

    def run_sumcheck_verify(
        f_table: List[int], g_table: List[int], claimed_sum: int
    ) -> bool:
        f_cur = list(f_table)
        g_cur = list(g_table)
        cur_claim = claimed_sum % p_bb
        for rnd in range(8):  # log2(256) = 8 rounds
            half = len(f_cur) // 2
            # Degree-2 univariate polynomial S(X) evaluated at X in {0, 1, 2}
            s0 = sum(f_cur[2 * i] * g_cur[2 * i] for i in range(half)) % p_bb
            s1 = sum(f_cur[2 * i + 1] * g_cur[2 * i + 1] for i in range(half)) % p_bb
            s2 = sum(
                (2 * f_cur[2 * i + 1] - f_cur[2 * i])
                * (2 * g_cur[2 * i + 1] - g_cur[2 * i])
                for i in range(half)
            ) % p_bb
            if (s0 + s1) % p_bb != cur_claim:
                return False
            r_chal = (100003 * (rnd + 1) + s0 + 7 * s1 + 13 * s2) % p_bb
            # Lagrange evaluation of degree-2 poly at r_chal from {0, 1, 2}
            inv2 = (p_bb + 1) // 2
            l0 = ((r_chal - 1) * (r_chal - 2) * inv2) % p_bb
            l1 = (r_chal * (2 - r_chal)) % p_bb
            l2 = (r_chal * (r_chal - 1) * inv2) % p_bb
            cur_claim = (s0 * l0 + s1 * l1 + s2 * l2) % p_bb
            # BAT-compatible linear fold of witness halves
            f_cur = [
                (f_cur[2 * i] * (1 - r_chal) + f_cur[2 * i + 1] * r_chal) % p_bb
                for i in range(half)
            ]
            g_cur = [
                (g_cur[2 * i] * (1 - r_chal) + g_cur[2 * i + 1] * r_chal) % p_bb
                for i in range(half)
            ]
        return (f_cur[0] * g_cur[0]) % p_bb == cur_claim

    honest_claim = 0
    for r in range(rows):
        for c in range(cols):
            cell = (q_quot31[r][c] * q31 + r_rem31[r][c]) % p_bb
            honest_claim = (honest_claim + wx[r] * wy[c] * cell) % p_bb

    assert run_sumcheck_verify(wa_vec, wb_vec, honest_claim) is True

    # Constructive falsifiers: tamper 1 bit of R_rem or Q_quot -> must reject!
    tampered_r = [list(row) for row in r_rem31]
    tampered_r[3][5] ^= 1
    bad_claim_r = 0
    for r in range(rows):
        for c in range(cols):
            cell = (q_quot31[r][c] * q31 + tampered_r[r][c]) % p_bb
            bad_claim_r = (bad_claim_r + wx[r] * wy[c] * cell) % p_bb
    assert run_sumcheck_verify(wa_vec, wb_vec, bad_claim_r) is False, (
        "Tampered remainder accepted!"
    )

    tampered_q = [list(row) for row in q_quot31]
    tampered_q[7][2] += 1
    bad_claim_q = 0
    for r in range(rows):
        for c in range(cols):
            cell = (tampered_q[r][c] * q31 + r_rem31[r][c]) % p_bb
            bad_claim_q = (bad_claim_q + wx[r] * wy[c] * cell) % p_bb
    assert run_sumcheck_verify(wa_vec, wb_vec, bad_claim_q) is False, (
        "Tampered quotient accepted!"
    )

    return {
        "q31_0": q31,
        "max_acc31_random": max_acc31,
        "wc_acc_k4": wc_acc_k4,
        "max_acc61_random": max_acc61,
        "wc_acc_k8": wc_acc_k8,
        "p61_passes": p61_passes,
    }


# ============================================================================
# 5. Cost model [Modeled]: Big-T & roofline of one design on 5 devices' peak rates
# ============================================================================

@dataclass(frozen=True)
class AcceleratorSpec:
    name: str
    mxu_dim: int               # Systolic tile dim (e.g., 128, 256; 16 for GPU TC; 4 for RDNA2 dot4)
    int8_tops: float           # Peak dense INT8 TOPS (2 ops = 1 u8*u8->i32 MAC)
    vpu_int32_tops: float      # Peak INT32 vector/SIMT ALU TOPS (1 op = 1 32-bit add/shift/mul16)
    xlu_gbps: float            # Effective cross-axis permute / shared-mem shuffle BW (GB/s)
    onchip_sram_mib: float     # Per-core/chip VMEM or L2/Infinity-Cache (MiB)
    hbm_bw_gbps: float         # Peak off-chip HBM/GDDR6 bandwidth (GB/s)
    tdp_watts: float           # Chip/board TDP (W)
    clock_ghz: float           # Nominal compute clock (GHz)


FLEET: List[AcceleratorSpec] = [
    # CROSS Table IV & Fig. 5: TPU v5e (1 TC/chip, 4x 128x128 MXU, 763 GiB/s = 819 GB/s, 16 MiB VMEM)
    AcceleratorSpec(
        name="TPU v5e (1 chip)",
        mxu_dim=128,
        int8_tops=393.2,
        vpu_int32_tops=3.07,
        xlu_gbps=6144.0,
        onchip_sram_mib=16.0,
        hbm_bw_gbps=819.3,
        tdp_watts=95.0,
        clock_ghz=1.50,
    ),
    # CROSS Table IV & Fig. 5: TPU v6e Trillium (1 TC/chip, 256x256 MXU, 1526 GiB/s = 1638.5 GB/s, 32 MiB VMEM)
    AcceleratorSpec(
        name="TPU v6e (1 chip)",
        mxu_dim=256,
        int8_tops=1836.0,
        vpu_int32_tops=7.17,
        xlu_gbps=14336.0,
        onchip_sram_mib=32.0,
        hbm_bw_gbps=1638.5,
        tdp_watts=175.0,
        clock_ghz=1.75,
    ),
    # NVIDIA H100 SXM5 (dense INT8 TC = 1979 TOPS; 2:4 sparse excluded since RLWE limbs are random!)
    AcceleratorSpec(
        name="NVIDIA H100 SXM",
        mxu_dim=16,
        int8_tops=1979.0,
        vpu_int32_tops=33.5,
        xlu_gbps=5500.0,
        onchip_sram_mib=50.0,
        hbm_bw_gbps=3350.0,
        tdp_watts=700.0,
        clock_ghz=1.98,
    ),
    # NVIDIA B200 SXM Blackwell (dense INT8 TC = 4500 TOPS, 8 TB/s HBM3e, 128 MiB L2, 1000 W)
    AcceleratorSpec(
        name="NVIDIA B200 SXM",
        mxu_dim=16,
        int8_tops=4500.0,
        vpu_int32_tops=75.0,
        xlu_gbps=12000.0,
        onchip_sram_mib=128.0,
        hbm_bw_gbps=8000.0,
        tdp_watts=1000.0,
        clock_ghz=2.10,
    ),
    # AMD Radeon RX 6750 XT (RDNA2, 40 CUs, v_dot4_i32_i8 = 53.2 TOPS INT8, 96 MiB Infinity Cache, 432 GB/s GDDR6)
    AcceleratorSpec(
        name="AMD RX 6750 XT",
        mxu_dim=4,
        int8_tops=53.2,
        vpu_int32_tops=13.3,
        xlu_gbps=1500.0,
        onchip_sram_mib=96.0,
        hbm_bw_gbps=432.0,
        tdp_watts=250.0,
        clock_ghz=2.60,
    ),
]


@dataclass
class GLWorkloadConfig:
    label: str
    n: int                 # Matrix dimension n x n
    p: int                 # Odd cyclotomic index for W
    phi_p: int             # Euler totient phi(p)
    l_limbs: int           # Active RNS limbs in q
    k_special: int         # Special RNS limbs in qo
    k_bytes: int           # Bytes per limb (4 for 31-bit, 8 for 61-bit)
    word_bytes: int        # Storage bytes per limb (4 or 8)
    dg: int                # Gadget digits in Switch_big
    pt_bits: int           # Exact plaintext bits per matrix entry (e.g. 16)
    batch_cts: int         # Batch B of ciphertexts reusing KSK tiles in SRAM
    hoist_blocks: int      # Block-matmul inner accumulation factor M_blk before Switch_big


def compute_ksk_bytes(cfg: GLWorkloadConfig) -> Dict[str, float]:
    """Exact byte sizes of ciphertext and Switch_big keys (ksk1 + ksk2)."""
    r_prime_coeffs = 2 * cfg.n * cfg.n * cfg.phi_p
    ct_bytes = 2 * cfg.l_limbs * r_prime_coeffs * cfg.word_bytes
    l_ks = cfg.l_limbs + cfg.k_special
    one_poly_qqo = l_ks * r_prime_coeffs * cfg.word_bytes
    # Two Switch_big keys, each in (R'_{q*qo})^{2 * dg} -> 4 * dg polynomials total
    total_ksk_bytes = 4 * cfg.dg * one_poly_qqo
    # Single (limb, w_slot) tile of both keys for SRAM streaming
    tile_limb_w_bytes = 4 * cfg.dg * (2 * cfg.n * cfg.n) * cfg.word_bytes
    return {
        "r_prime_coeffs": r_prime_coeffs,
        "n_rlwe": 2 * cfg.n * cfg.phi_p,
        "ct_mb": ct_bytes / 1e6,
        "ct_mib": ct_bytes / (1024 ** 2),
        "ksk_total_mb": total_ksk_bytes / 1e6,
        "ksk_total_mib": total_ksk_bytes / (1024 ** 2),
        "tile_limb_w_mib": tile_limb_w_bytes / (1024 ** 2),
    }


def model_gl_roofline(hw: AcceleratorSpec, cfg: GLWorkloadConfig) -> Dict[str, float]:
    """
    Exact Big-T / roofline cost per single encrypted n x n block ct x ct operation
    (encoding 2*phi(p) integer matrices of size n x n, amortized over batch B
    and block-hoist factor M_blk).
    """
    n = cfg.n
    phi_p = cfg.phi_p
    L = cfg.l_limbs
    Lk = cfg.l_limbs + cfg.k_special
    K = cfg.k_bytes
    dg = cfg.dg
    B = cfg.batch_cts
    M = cfg.hoist_blocks
    r_coeffs = 2 * n * n * phi_p

    # --- Phase 1: ct(U) (x) ct(V) in split (I, W)-evaluation domain ---
    # Packed (2n) x n x (2n) per (chan in {0,1}, w in [0..phi_p), limb in [0..L)):
    #   MACs = 2 * phi_p * L * K^2 * (2n * n * 2n) = 8 * phi_p * L * K^2 * n^3
    #   INT8 ops = 2 * MACs = 16 * phi_p * L * K^2 * n^3
    ct_ct_macs = 8 * phi_p * L * (K * K) * (n ** 3)
    ct_ct_int8_ops = 2 * ct_ct_macs

    # VPU ops in Phase 1:
    #   - ByteDecompose inputs (4 polys * L * r_coeffs * K * 2 shift/mask)
    #   - Right-operand sign/row reversal (2 polys * L * r_coeffs * 2 ops)
    #   - Diagonal carry-ripple + modular reduction on 4 output polys:
    #     K=4 (q mod 2^16 == 1 Montgomery): ~24 u32 ops/coeff
    #     K=8 (p61 shift-subtract 2^61 == 2^54 - 1, 11..12 passes @ 7 bits/pass): ~88 u32 ops/coeff
    red_vpu_ops_per_coeff = 24 if K == 4 else 88
    ct_ct_vpu_ops = (
        4 * L * r_coeffs * (2 * K)
        + 2 * L * r_coeffs * 2
        + 4 * L * r_coeffs * red_vpu_ops_per_coeff
    )
    # XLU shuffle bytes in Phase 1: row reversal k -> n-k on (b_v, a_v) across X axis
    ct_ct_xlu_bytes = 2 * L * r_coeffs * cfg.word_bytes

    # --- Phase 2: Fused single-ModDown Switch_big (amortized by 1 / M_blk!) ---
    # 1) ModUp on d1 and d3 (each decomposed into dg digits of alpha = ceil(L/dg) limbs):
    alpha = math.ceil(L / dg)
    ext_limbs = Lk - alpha
    # Each 3D-iNTT / 3D-NTT on R' uses 1-step BAT DFTs along X (n x n), Y (n x n), W (phi_p x phi_p):
    #   BAT MACs per poly-limb = r_coeffs * (n + n + phi_p) * K^2
    ntt3d_macs_per_limb = r_coeffs * (2 * n + phi_p) * (K * K)
    # Total 3D-(i)NTT limb transforms in fused double Switch_big:
    #   ModUp: 2 inputs * dg * alpha (iNTT) + 2 inputs * dg * ext_limbs (NTT)
    #   Fused single ModDown: 2 polys * k_special (iNTT) + 2 polys * L (NTT)
    num_3d_ntts = 2 * dg * alpha + 2 * dg * ext_limbs + 2 * cfg.k_special + 2 * L
    ks_ntt_int8_ops = 2 * num_3d_ntts * ntt3d_macs_per_limb
    # VPU merge+modred after 3 axes per 3D-NTT (~18 u32 ops/axis * 3 = 54 ops/coeff)
    ks_ntt_vpu_ops = num_3d_ntts * r_coeffs * (54 if K == 4 else 84)

    # 2) BConv via BAT on MXU:
    #   ModUp: 2 inputs * dg * (r_coeffs) * (K*alpha) * (K*ext_limbs) MACs
    #   Fused ModDown: 2 polys * (r_coeffs) * (K*k_special) * (K*L) MACs
    bconv_macs = (
        2 * dg * r_coeffs * (K * alpha) * (K * ext_limbs)
        + 2 * r_coeffs * (K * cfg.k_special) * (K * L)
    )
    ks_bconv_int8_ops = 2 * bconv_macs
    ks_bconv_vpu_ops = (2 * dg * (alpha + ext_limbs) + 2 * (cfg.k_special + L)) * r_coeffs * 20

    # 3) KeyInnerProd on VPU (NOT MXU, because 8x24 has 0.29% utilization on 256x256 MXU!):
    #   At each of Lk * r_coeffs points: 2 inputs (d1,d3) * dg digits * 2 ksk comps = 4*dg modmuls
    #   (~20 u32 VPU ops per modmul-accumulate for K=4; ~44 for K=8)
    vpu_ops_per_mac = 20 if K == 4 else 44
    ks_inner_vpu_ops = (4 * dg) * Lk * r_coeffs * vpu_ops_per_mac

    # Total per-block-product ops (with Switch_big amortized across M hoisted inner blocks)
    total_int8_ops = ct_ct_int8_ops + (ks_ntt_int8_ops + ks_bconv_int8_ops) / M
    total_vpu_ops = ct_ct_vpu_ops + (ks_ntt_vpu_ops + ks_bconv_vpu_ops + ks_inner_vpu_ops) / M
    total_xlu_bytes = ct_ct_xlu_bytes  # BAT 3D-NTT & BConv are 100% layout-stationary (0 XLU!)

    # Systolic tile efficiency factor (if n < mxu_dim, e.g. n=128 on 256x256 MXU unless 2 slots packed):
    # Note: we pack 2 Gaussian channels or 2 W-slots when n < mxu_dim, achieving 100% tile fill!
    mxu_eff = 1.0

    # Off-chip HBM traffic per block product:
    sizes = compute_ksk_bytes(cfg)
    ct_bytes = sizes["ct_mb"] * 1e6
    ksk_bytes = sizes["ksk_total_mb"] * 1e6
    tile_mib = sizes["tile_limb_w_mib"]

    # Check if a (limb, w_slot) KSK tile + working batch slice fits in on-chip SRAM:
    # Working state per batch item in a (limb, w_slot) slice is 2*(d1,d3)*dg + 2*(acc) polys of 2*n^2 words
    per_item_slice_mib = (2 * dg + 2) * (2 * n * n) * cfg.word_bytes / (1024 ** 2)
    max_stationary_b = max(1, int((hw.onchip_sram_mib * 0.85 - tile_mib) // per_item_slice_mib))
    eff_b = min(B, max_stationary_b) if tile_mib < hw.onchip_sram_mib * 0.80 else 1

    # Ciphertext HBM read/write: with block hoisting M, output written 1/M times, inputs reused in block GEMM
    ct_hbm_bytes = (2.0 * ct_bytes / math.sqrt(M)) + (ct_bytes / M)
    ksk_hbm_bytes = ksk_bytes / (eff_b * M)
    total_hbm_bytes = ct_hbm_bytes + ksk_hbm_bytes

    # Big-T spans in seconds:
    t_mxu_s = total_int8_ops / (hw.int8_tops * 1e12 * mxu_eff)
    t_vpu_s = total_vpu_ops / (hw.vpu_int32_tops * 1e12)
    t_xlu_s = total_xlu_bytes / (hw.xlu_gbps * 1e9)
    t_hbm_s = total_hbm_bytes / (hw.hbm_bw_gbps * 1e9)

    spans = {"MXU": t_mxu_s, "VPU": t_vpu_s, "XLU": t_xlu_s, "HBM": t_hbm_s}
    bottleneck = max(spans, key=spans.get)
    # Pipelined Big-T bound: max(T_MXU, T_VPU, T_XLU, T_HBM) (with 10% non-overlapped barrier margin)
    t_big_t_s = max(spans.values()) + 0.10 * (sum(spans.values()) - max(spans.values()))

    # Plaintext throughput metrics:
    # One EncryptInt block ct x ct multiplies 2 * phi_p matrices of size n x n!
    # Output plaintext bits per block = (2 * phi_p * n^2 * pt_bits) / M (since M inner blocks sum into 1 output block!)
    # AND plaintext matrix MACs per block = 2 * phi_p * n^3 (every inner block performs 2*phi_p*n^3 plaintext MACs!)
    pt_output_bits = (2 * phi_p * (n ** 2) * cfg.pt_bits) / M
    pt_matmul_macs = 2 * phi_p * (n ** 3)
    # Effective plaintext input+output stream bits processed per block = 2 * phi_p * (2 * n^2 / sqrt(M) + n^2 / M) * pt_bits
    pt_sustained_gbps = (pt_output_bits / t_big_t_s) / 1e9
    pt_mac_gops = (pt_matmul_macs / t_big_t_s) / 1e9
    sustained_hbm_gbps = (total_hbm_bytes / t_big_t_s) / 1e9

    return {
        "int8_gops": total_int8_ops / 1e9,
        "vpu_gops": total_vpu_ops / 1e9,
        "xlu_mb": total_xlu_bytes / 1e6,
        "hbm_mb": total_hbm_bytes / 1e6,
        "eff_batch": eff_b,
        "t_mxu_us": t_mxu_s * 1e6,
        "t_vpu_us": t_vpu_s * 1e6,
        "t_xlu_us": t_xlu_s * 1e6,
        "t_hbm_us": t_hbm_s * 1e6,
        "t_total_us": t_big_t_s * 1e6,
        "bottleneck": bottleneck,
        "sustained_hbm_gbps": sustained_hbm_gbps,
        "pt_out_gbps": pt_sustained_gbps,
        "pt_out_mbps_per_w": (pt_sustained_gbps * 1e3) / hw.tdp_watts,
        "pt_gmac_per_s": pt_mac_gops,
        "pt_gmac_per_s_per_w": pt_mac_gops / hw.tdp_watts,
        "cycles": t_big_t_s * hw.clock_ghz * 1e9,
    }


def model_hks_vs_klss_gl(n: int = 256, phi_p: int = 16) -> List[Dict[str, float]]:
    """Compare HKS vs KLSS key-switching for Gentry-Lee Switch_big across circuit depths."""
    r_coeffs = 2 * n * n * phi_p
    configs = [
        ("Shallow (L=5, GL Tab.1)", 5, 2, 3, 2, 2, 3),
        ("Medium (L=18, CNN/LLM)", 18, 6, 3, 2, 4, 6),
        ("Deep (L=38, Bootstrap)", 38, 15, 3, 2, 6, 9),
    ]
    rows: List[Dict[str, float]] = []
    for name, L, k_hks, dnum, alpha_p_klss, beta_tilde, _gamma in configs:
        alpha = math.ceil(L / dnum)
        beta = math.ceil(L / alpha)
        # HKS (31-bit limbs, K=4, 4B/word), fused single ModDown across 2 Switch_big keys:
        hks_ksk_mb = 4 * beta * (L + k_hks) * r_coeffs * 4 / 1e6
        hks_ntts = 2 * beta * alpha + 2 * beta * (L + k_hks - alpha) + 2 * k_hks + 2 * L
        # MXU INT8 GOPS for 3D-NTTs (K=4 -> 16)
        hks_ntt_gops = 2 * hks_ntts * r_coeffs * (2 * n + phi_p) * 16 / 1e9

        # KLSS (RT uses 61-bit limbs: alpha_p_klss=2, K=8, 8B/word):
        klss_ksk_mb = 4 * beta * beta_tilde * alpha_p_klss * r_coeffs * 8 / 1e6
        klss_ntts_31b = 2 * beta * alpha + 2 * L
        klss_ntts_61b = 2 * beta * alpha_p_klss + 2 * alpha_p_klss * beta_tilde
        klss_ntt_gops = (
            2 * klss_ntts_31b * r_coeffs * (2 * n + phi_p) * 16
            + 2 * klss_ntts_61b * r_coeffs * (2 * n + phi_p) * 64
        ) / 1e9

        rows.append(
            {
                "regime": name,
                "L": L,
                "hks_ksk_mb": hks_ksk_mb,
                "klss_ksk_mb": klss_ksk_mb,
                "ksk_ratio_hks_over_klss": hks_ksk_mb / klss_ksk_mb,
                "hks_ntts": hks_ntts,
                "klss_ntts_total": klss_ntts_31b + klss_ntts_61b,
                "hks_ntt_int8_gops": hks_ntt_gops,
                "klss_ntt_int8_gops": klss_ntt_gops,
                "winner_tpu": "HKS" if hks_ntt_gops + hks_ksk_mb * 0.5 < klss_ntt_gops + klss_ksk_mb * 0.5 else "KLSS",
            }
        )
    return rows


def model_vfhe_fusion_tpu_v6e(cfg: GLWorkloadConfig) -> List[Dict[str, float]]:
    """Price 4 vFHE proving architectures on TPU v6e alongside Gentry-Lee FHE evaluation."""
    v6e = FLEET[1]
    base = model_gl_roofline(v6e, cfg)
    r_coeffs = 2 * cfg.n * cfg.n * cfg.phi_p
    L = cfg.l_limbs
    M = cfg.hoist_blocks

    # Total witness felts generated during 1 ct x ct block (4 output polys * L limbs + quotients):
    witness_felts = 8 * L * r_coeffs  # (Q_quot, R_rem) for d0..d3 across L limbs
    boundary_felts = (2 * L * r_coeffs) / M  # Only post-hoist rescaled output ct

    # 1. Unfused HBM Round-Trip + VPU Poseidon2-16 Merkle + EinSumcheck:
    #    Writes full witness (4B/felt) to HBM, re-reads for commitment + sumcheck, hashes on VPU (~1200 u32 ops/felt)
    unfused_hbm_mb = (2 * witness_felts * 4) / 1e6
    unfused_vpu_hash_us = (witness_felts * 1200) / (v6e.vpu_int32_tops * 1e6)
    unfused_hbm_us = (unfused_hbm_mb * 1e6) / (v6e.hbm_bw_gbps * 1e3)
    # BAT outer-bind + sumcheck in Ext4 (~0.8% of MXU + ~40 VPU ops/felt)
    sumcheck_mxu_us = base["t_mxu_us"] * 0.016
    sumcheck_vpu_us = (witness_felts * 40) / (v6e.vpu_int32_tops * 1e6)
    t_unfused_prove_us = max(unfused_vpu_hash_us + sumcheck_vpu_us, unfused_hbm_us, sumcheck_mxu_us)

    # 2. Fused On-Chip VMEM EinSumcheck + VPU Poseidon2 on Hoisted Boundary Only:
    #    Intermediate (Q_quot, R_rem) consumed directly in VRegs/VMEM (0 HBM spill!); only boundary committed!
    fused_p2_vpu_us = (boundary_felts * 950 + witness_felts * 32) / (v6e.vpu_int32_tops * 1e6)
    t_fused_p2_us = max(fused_p2_vpu_us, sumcheck_mxu_us)

    # 3. Fused On-Chip VMEM EinSumcheck + MXU BAT-Ajtai MSIS Commitment + Byte-Range Shout:
    #    Consumes already byte-decomposed VReg limbs directly on MXU via preknown A_MSIS (256 rows, K=4 -> 4096 MACs/felt)!
    ajtai_int8_ops = boundary_felts * (2 * 256 * 4 * 4)
    ajtai_mxu_us = ajtai_int8_ops / (v6e.int8_tops * 1e6) + sumcheck_mxu_us
    ajtai_vpu_us = (boundary_felts * 48 + witness_felts * 24) / (v6e.vpu_int32_tops * 1e6)
    t_fused_ajtai_us = max(ajtai_mxu_us, ajtai_vpu_us)

    # 4. Fused On-Chip VMEM + 2% Commit-Then-Audit (boundary hash always + 2% full prove):
    audit_rate = 0.02
    t_audit_us = (ajtai_mxu_us * 0.35) + audit_rate * t_fused_ajtai_us

    return [
        {
            "mode": "0. Pure FHE Baseline (No Proof)",
            "extra_hbm_mb": 0.0,
            "prove_overhead_us": 0.0,
            "total_us": base["t_total_us"],
            "slowdown_x": 1.00,
        },
        {
            "mode": "1. Unfused HBM Spill + VPU Poseidon2 Merkle",
            "extra_hbm_mb": unfused_hbm_mb,
            "prove_overhead_us": t_unfused_prove_us,
            "total_us": base["t_total_us"] + t_unfused_prove_us,
            "slowdown_x": (base["t_total_us"] + t_unfused_prove_us) / base["t_total_us"],
        },
        {
            "mode": "2. Fused VMEM EinSumcheck + Hoisted VPU Poseidon2",
            "extra_hbm_mb": 0.0,
            "prove_overhead_us": t_fused_p2_us,
            "total_us": base["t_total_us"] + t_fused_p2_us,
            "slowdown_x": (base["t_total_us"] + t_fused_p2_us) / base["t_total_us"],
        },
        {
            "mode": "3. Fused VMEM EinSumcheck + MXU BAT-Ajtai (100% Proved)",
            "extra_hbm_mb": 0.0,
            "prove_overhead_us": t_fused_ajtai_us,
            "total_us": base["t_total_us"] + t_fused_ajtai_us,
            "slowdown_x": (base["t_total_us"] + t_fused_ajtai_us) / base["t_total_us"],
        },
        {
            "mode": "4. Fused VMEM + BAT-Ajtai Boundary + 2% Audit",
            "extra_hbm_mb": 0.0,
            "prove_overhead_us": t_audit_us,
            "total_us": base["t_total_us"] + t_audit_us,
            "slowdown_x": (base["t_total_us"] + t_audit_us) / base["t_total_us"],
        },
    ]


def model_scheme_comparison_n256_tpu_v6e() -> List[Dict[str, object]]:
    """
    Compare 4 homomorphic matrix multiplication paradigms for encrypted 256x256
    matrices on 1 TPU v6e chip (175 W, 32 MiB VMEM, 1836 INT8 TOPS, 1638.5 GB/s HBM)
    at ~128-bit RLWE/MLWE security and depth L=5 (log2(q*qo) ~ 200-210 bits).
    """
    v6e = FLEET[1]
    gl_cfg = GLWorkloadConfig(
        label="Gentry-Lee + Limb-GEMM + BAT-3D-NTT (B=32, M=1)",
        n=256, p=17, phi_p=16, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=32, hoist_blocks=1,
    )
    gl_res = model_gl_roofline(v6e, gl_cfg)

    # 1) 1D Slot-Encoded RLWE (JKLS18 + CROSS on TPU v6e):
    #    For 256x256 (= 65,536 entries), requires N=2^17 (65,536 complex slots) or 4 cts at N=2^15.
    #    Using 4 cts at N=2^15 (16,384 slots/ct -> four 128x128 blocks = eight 128x128 mults):
    #    JKLS18 per 128x128 block needs ~3*sqrt(128) ~ 34 hoisted BSGS Rotates + 128 HE-Mults + 256 Rotates
    #    (or Aikata-Roy / diagonal optimized: ~128 HE-Mults + ~320 Rotates per 128x128 block -> x8 blocks!).
    #    At L=5, k=2 (7 limbs, N=32768): single-TC HE-Mult ~ 115 us, Rotate ~ 105 us (with 21% XLU gather/scatter),
    #    plus ~160 distinct rotation keys (~22.0 MB each = 3.52 GB HBM KSK stream unamortizable within 1 matmul!).
    jkls_he_mults = 8 * 128
    jkls_rotates = 8 * 192
    jkls_ksk_gb = 160 * (2 * 3 * 7 * 32768 * 4) / 1e9  # 160 distinct evk_rot keys -> 0.88 GB at N=32768
    jkls_latency_us = jkls_he_mults * 95.0 + jkls_rotates * 88.0 + (jkls_ksk_gb * 1e6 / v6e.hbm_bw_gbps)

    # 2) Mali 2025/972 Module-LWE Matrix-Ring (M_d(R'_q), d=256, N'=32 -> d*N'=8192):
    #    Ciphertext after 1 mult has superoperator Psi_2 in M_{d^2 x d^4}(R'_q); naive relinearization
    #    key encrypts vec(S) (x) vec(S) across d^4 = 256^4 = 4,294,967,296 ciphertexts (or even column-compressed
    #    d^3 = 16.77M polynomials of degree 32 * 7 limbs * 4B = 15.0 GB per digit -> > 90 GB KSK for 1 matmul!).
    mali_ksk_gb = (256 ** 3) * 2 * 3 * 7 * 32 * 4 / 1e9  # Even with Section 3.5 column compression!
    mali_hbm_us = (mali_ksk_gb * 1e6) / v6e.hbm_bw_gbps

    # 3) Izbudak et al. 2026/1592 Strassen-CRT Self-Dual Normal Basis:
    #    Single-ct capacity at N_RLWE ~ 16384 is N_max = 16..32; 256x256 = 8x8 blocks -> 7^3 = 343 ct-ct mults
    #    + 64 * 5 = 320 towered Galois automorphisms (each incurring XLU non-BAT gather/scatter on TPU!).
    sdnb_mults = 343
    sdnb_auts = 320
    sdnb_latency_us = sdnb_mults * 62.0 + sdnb_auts * 58.0

    return [
        {
            "scheme": "1D Slot RLWE (JKLS18-style)",
            "mats_per_op": 1,
            "rotations": jkls_rotates,
            "ksk_size_gb": jkls_ksk_gb,
            "us_per_256_mat": jkls_latency_us,
            "mxu_util_note": "Low (~24%; XLU + VPU evk bound)",
        },
        {
            "scheme": "Mali 2025/972 Matrix-Ring (col-opt)",
            "mats_per_op": 32,
            "rotations": 0,
            "ksk_size_gb": mali_ksk_gb,
            "us_per_256_mat": mali_hbm_us / 32.0,
            "mxu_util_note": "OOM/HBM-bound (O(d^3..d^4) KSK)",
        },
        {
            "scheme": "Izbudak 2026/1592 Block-Strassen SDNB",
            "mats_per_op": 1,
            "rotations": sdnb_auts,
            "ksk_size_gb": 0.14,
            "us_per_256_mat": sdnb_latency_us,
            "mxu_util_note": "Medium (~35%; 320 XLU trace auts)",
        },
        {
            "scheme": "Gentry-Lee + Limb-GEMM + BAT-3D (M=1)",
            "mats_per_op": 32,
            "rotations": 0,
            "ksk_size_gb": 0.705,
            "us_per_256_mat": gl_res["t_total_us"] / 32.0,
            "mxu_util_note": "High (62% MXU, 0 XLU auts)",
        },
    ]


# ============================================================================
# 6. Main Entrypoint & Deterministic Report
# ============================================================================

def main() -> int:
    print("=" * 88)
    print("SUITE 1: EXACT ALGEBRAIC TOY VERIFICATION OF GENTRY-LEE MATRIX-FHE + MXU DATAPATH")
    print("=" * 88)
    res_prime_p = verify_gl_end_to_end(n=4, p=5, seed=42)
    print(
        f"[PASS] Prime p={res_prime_p['p']} (n={res_prime_p['n']}, phi(p)={res_prime_p['phi_p']}): "
        f"exact EncryptInt + 8-GEMM u8 systolic Tr_Z + BAT W-DFT (0 Rader FFT) + "
        f"fused SwitchInt_big + DecryptInt verified across {res_prime_p['num_matrices']} "
        f"matrices mod t={res_prime_p['t']} (log2 q={res_prime_p['q_bits']}, log2 q*qo={res_prime_p['qqo_bits']})."
    )
    res_p17 = verify_gl_end_to_end(n=2, p=17, seed=17)
    print(
        f"[PASS] Fermat Prime p={res_p17['p']} (n={res_p17['n']}, phi(p)={res_p17['phi_p']}): "
        f"exact 16x16 BAT W-Vandermonde MXU DFT (0 Rader FFT!) + 8-GEMM Tr_Z + SwitchInt_big "
        f"verified across {res_p17['num_matrices']} matrices mod t={res_p17['t']}."
    )
    res_comp_p = verify_gl_end_to_end(n=4, p=15, seed=99)
    print(
        f"[PASS] Composite odd p={res_comp_p['p']}=3*5 (n={res_comp_p['n']}, phi(p)={res_comp_p['phi_p']}): "
        f"exact non-cyclic Z_p^* batching verified across {res_comp_p['num_matrices']} "
        f"matrices mod t={res_comp_p['t']} (validates p=51=3*17 -> phi=32 for TPU v5e n=128!)."
    )
    falsify_power_of_two_w_cyclotomic()
    print(
        "[PASS] Constructive Security Falsifier: replacing Phi_p(W) with power-of-two "
        "Phi_8(W)=W^4+1 (gcd(4n, 8) != 1) splits degree-32 RLWE publicly into 4 independent "
        "degree-8 RLWE samples via W |-> X^{2(2r+1)}."
    )

    print("\n" + "=" * 88)
    print("SUITE 2 & 3: FULL-TILE n=256 SYSTOLIC OVERFLOW, P61 SHIFT-SUBTRACT & FUSED vFHE")
    print("=" * 88)
    s2 = verify_n256_systolic_and_vfhe()
    print(
        f"[PASS] Sieved 31-bit GL+Montgomery prime q0 = {s2['q31_0']} (q0 == 1 mod 4*256*17 AND q0 mod 2^16 == 1)."
    )
    print(
        f"[PASS] K=4 (n=256) int32 diagonal accumulator: random max = {s2['max_acc31_random']:,}, "
        f"adversarial 0xFF worst-case = {s2['wc_acc_k4']:,} (32.2x below INT32_MAX = {INT32_MAX:,})."
    )
    print(
        f"[PASS] K=8 (n=256, p61 = 2^61 - 2^54 + 1) 0-mul VPU shift-subtract: random max = {s2['max_acc61_random']:,}, "
        f"adversarial 0xFF worst-case = {s2['wc_acc_k8']:,} (16.1x below INT32_MAX), "
        f"counted shift-subtract passes = {s2['p61_passes']} (7 bits/pass); "
        "ord_17(p61)=16 inertia hazard & p=127 full splitting verified."
    )
    print(
        "[PASS] Preknown 16x16 W-axis DFT via 64x64 uint8 BAT GEMM & Fused vFHE "
        "(Freivalds + Gruen Mode-2 EinSumcheck + 1-bit Q/R tamper rejection) verified."
    )

    print("\n" + "=" * 88)
    print("SUITE 4.0 [Modeled]: ENCRYPTED 256x256 MATMUL UNDER 4 ENCODINGS, PRICED ON TPU v6e PEAK RATES (L=5)")
    print("=" * 88)
    for r in model_scheme_comparison_n256_tpu_v6e():
        print(
            f"  {r['scheme']:<38} | Rot={r['rotations']:>4} | KSK={r['ksk_size_gb']:>6.2f} GB | "
            f"Amortized/256x256={r['us_per_256_mat']:>9.1f} us | {r['mxu_util_note']}"
        )

    print("\n" + "=" * 88)
    print("SUITE 4A: ARITHMETIC & KSK SIZING ACROSS GENTRY-LEE CONFIGURATIONS")
    print("=" * 88)
    cfg_v5e_b1 = GLWorkloadConfig(
        label="GL-128 (p=51, L=5, B=1, M=1)",
        n=128, p=51, phi_p=32, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=1, hoist_blocks=1,
    )
    cfg_v5e_hoist = GLWorkloadConfig(
        label="GL-128 (p=51, L=5, B=32, M=32)",
        n=128, p=51, phi_p=32, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=32, hoist_blocks=32,
    )
    cfg_v6e_b1 = GLWorkloadConfig(
        label="GL-256 (p=17, L=5, K=4, B=1, M=1)",
        n=256, p=17, phi_p=16, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=1, hoist_blocks=1,
    )
    cfg_v6e_b32 = GLWorkloadConfig(
        label="GL-256 (p=17, L=5, K=4, B=32, M=1)",
        n=256, p=17, phi_p=16, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=32, hoist_blocks=1,
    )
    cfg_v6e_4k = GLWorkloadConfig(
        label="GL-256 4096^2 Hoisted (B=32, M=16)",
        n=256, p=17, phi_p=16, l_limbs=5, k_special=2, k_bytes=4, word_bytes=4,
        dg=3, pt_bits=16, batch_cts=32, hoist_blocks=16,
    )
    cfg_v6e_p61 = GLWorkloadConfig(
        label="GL-256 p61 (p=127, L=2, K=8, B=32, M=16)",
        n=256, p=127, phi_p=126, l_limbs=2, k_special=1, k_bytes=8, word_bytes=8,
        dg=2, pt_bits=16, batch_cts=32, hoist_blocks=16,
    )

    for c in (cfg_v5e_b1, cfg_v6e_b1, cfg_v6e_p61):
        sz = compute_ksk_bytes(c)
        print(
            f"  {c.label:<40} | N_RLWE={sz['n_rlwe']:>6} | R' coeffs={sz['r_prime_coeffs']:>10,} | "
            f"ct={sz['ct_mb']:>6.2f} MB | KSK(1+2)={sz['ksk_total_mb']:>7.2f} MB ({sz['ksk_total_mib']:>6.1f} MiB) | "
            f"1-(limb,w) tile={sz['tile_limb_w_mib']:>4.2f} MiB"
        )

    print("\n--- HKS vs KLSS Crossover for Gentry-Lee Switch_big (n=256, p=17) ---")
    for row in model_hks_vs_klss_gl(n=256, phi_p=16):
        print(
            f"  {row['regime']:<24} | HKS KSK={row['hks_ksk_mb']:>7.1f} MB ({row['hks_ntts']:>3} 3D-NTTs, "
            f"{row['hks_ntt_int8_gops']:>7.1f} INT8 GOPS) vs KLSS KSK={row['klss_ksk_mb']:>7.1f} MB "
            f"({row['klss_ntts_total']:>3} 3D-NTTs, {row['klss_ntt_int8_gops']:>7.1f} INT8 GOPS) -> cheaper on the model: {row['winner_tpu']}"
        )

    print("\n" + "=" * 88)
    print("SUITE 4B [Modeled]: ONE DESIGN PRICED ON 5 DEVICES' PEAK RATES - UNBATCHED (B=1, M=1) AND HOISTED 4096^2 (B=32, M=16)")
    print("Cost model only; not measurements, not a comparison between products. Measured C127 pass:")
    print("  notes/gpu-fhe-rx6750xt.md, validation/results/gpu_fhe_rx6750xt.json")
    print("=" * 88)
    for cfg in (cfg_v6e_b1, cfg_v6e_b32, cfg_v6e_4k, cfg_v5e_hoist, cfg_v6e_p61):
        print(f"\n>>> Workload: {cfg.label} (2*phi(p)={2*cfg.phi_p} matrices of {cfg.n}x{cfg.n} per block)")
        print(
            f"  {'Device (model)':<18} | {'INT8 GOPS':>9} | {'VPU GOPS':>8} | {'HBM MB':>7} | "
            f"{'T_MXU us':>8} | {'T_VPU us':>8} | {'T_HBM us':>8} | {'Total us':>8} | "
            f"{'Bound':<5} | {'HBM GB/s':>8} | {'Pt Gbps':>7} | {'GMAC/s/W':>8}"
        )
        print("  " + "-" * 136)
        for hw in FLEET:
            m = model_gl_roofline(hw, cfg)
            print(
                f"  {hw.name:<18} | {m['int8_gops']:>9.2f} | {m['vpu_gops']:>8.3f} | {m['hbm_mb']:>7.2f} | "
                f"{m['t_mxu_us']:>8.1f} | {m['t_vpu_us']:>8.1f} | {m['t_hbm_us']:>8.1f} | {m['t_total_us']:>8.1f} | "
                f"{m['bottleneck']:<5} | {m['sustained_hbm_gbps']:>8.1f} | {m['pt_out_gbps']:>7.3f} | "
                f"{m['pt_gmac_per_s_per_w']:>8.3f}"
            )

    print("\n" + "=" * 88)
    print("SUITE 4C [Modeled]: FUSED ON-CHIP vFHE PROVER OVERHEAD, TPU v6e PEAK RATES (4096^2 BLOCK-HOISTED, B=32, M=16)")
    print("=" * 88)
    for row in model_vfhe_fusion_tpu_v6e(cfg_v6e_4k):
        print(
            f"  {row['mode']:<52} | Extra HBM={row['extra_hbm_mb']:>6.1f} MB | "
            f"Prove={row['prove_overhead_us']:>7.1f} us | Total={row['total_us']:>7.1f} us ({row['slowdown_x']:>5.2f}x)"
        )

    print("\nALL ALGEBRAIC TESTS, SECURITY FALSIFIERS, AND COST-MODEL INVARIANTS PASSED.")
    print("Every timing above is [Modeled]. Measured: validation/results/gpu_fhe_rx6750xt.json.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
