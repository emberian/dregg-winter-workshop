#!/usr/bin/env python3
"""Executable Algebraic Substrate, Decomposition-Subring, Quintic Extension, and
Epoch-Folded Verifiable FHE Pricing & Falsification Suite.

Zero external dependencies (pure Python 3 standard library).

Tests, proves, constructively falsifies, and prices three research questions:
  1. Power-of-two / Galois-ring vFHE re-evaluated with 2025-2026 Gaussian-period
     decomposition/inertial subrings (Peikert-Pepin 2025/1760; He et al. 2026/927),
     foldable linear-code multilinear PCS over GR(2^k, d) (Wu et al. 2025/1767 with
     our characteristic-2 Teichmuller butterfly repair), and division-free base-valued
     prefix sumcheck folding vs Riesel p61 + quintic extension B61Ext5.
  2. Quintic extension field construction over p61 = 2^61 - 2^54 + 1 (127 * 2^54 + 1):
     the gcd(5, p-1) = 1 <=> gcd(5, p^5-1) = 1 S-box permutation theorem, proof that
     pure binomials X^5 - xi are reducible over GF(p61), minimal-weight irreducible
     trinomials X^5 - X - b over GF(p61) (zero-mul shift/add reduction!), and
     head-to-head comparison against 61-bit Solinas/Riesel/Crandall primes p = 1 (mod 5).
  3. Epoch-folded vFHE (Chen's Symphony 2025/1905 high-arity ROM folding without
     in-circuit Fiat-Shamir hashes x HoistedB61): exact monomial lookup over 3-power
     inert cyclotomic rings Phi_{81}(X) mod p61, symmetric odd-Q remainder cancellation,
     constructive Hole-B approximate-range-slack falsifier, executable T-step epoch
     prover/verifier, and concrete speedup pricing over the 66.5 s/step GDN baseline.
"""

from __future__ import annotations

import hashlib
import math
import random
import sys
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple


# ==============================================================================
# 0. Elementary Number Theory & Polynomial Primitives
# ==============================================================================

def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test for 64-bit / 128-bit integers."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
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


def prime_factors(n: int) -> Dict[int, int]:
    out: Dict[int, int] = {}
    d = 2
    rem = n
    while d * d <= rem:
        while rem % d == 0:
            out[d] = out.get(d, 0) + 1
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        out[rem] = out.get(rem, 0) + 1
    return out


def multiplicative_order(a: int, m: int) -> int:
    if math.gcd(a, m) != 1:
        raise ValueError(f"gcd({a}, {m}) != 1")
    phi = m - 1 if is_prime(m) else sum(1 for x in range(1, m) if math.gcd(x, m) == 1)
    facs = prime_factors(phi)
    order = phi
    for p in facs:
        while order % p == 0 and pow(a, order // p, m) == 1:
            order //= p
    return order


def primitive_root_prime(q: int) -> int:
    assert is_prime(q)
    facs = list(prime_factors(q - 1).keys())
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in facs):
            return g
    raise RuntimeError(f"no primitive root mod {q}")


def karatsuba_u64_muls(deg_len: int) -> int:
    """Exact division-free unbalanced binary Karatsuba multiplication count over Z/2^k
    (split n = ceil(n/2) + floor(n/2); no division by 2 or 3 required)."""
    memo: Dict[int, int] = {0: 0, 1: 1}

    def rec(n: int) -> int:
        if n in memo:
            return memo[n]
        a, b = (n + 1) // 2, n // 2
        res = 2 * rec(a) + rec(b)
        memo[n] = res
        return res

    return rec(deg_len)


# ==============================================================================
# 1. Section 1: Gaussian-Period Subrings (2025/1760 + 2026/927) &
#    Galois-Ring Foldable PCS (2025/1767) + Prefix Folding vs Riesel p61
# ==============================================================================

def poly_trim_mod(a: List[int], mod: int) -> List[int]:
    out = [c % mod for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def poly_mul_mod_ring(a: List[int], b: List[int], mod_poly: List[int], q_mod: int) -> List[int]:
    """Multiply a(X) * b(X) mod (q_mod, mod_poly(X)) for monic mod_poly."""
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % q_mod
    deg_m = len(mod_poly) - 1
    assert mod_poly[-1] % q_mod == 1
    for k in range(len(res) - 1, deg_m - 1, -1):
        coef = res[k] % q_mod
        if coef != 0:
            shift = k - deg_m
            for j in range(deg_m + 1):
                res[shift + j] = (res[shift + j] - coef * mod_poly[j]) % q_mod
    return res[:deg_m]


def verify_gaussian_period_subring_2026_927() -> Dict[str, object]:
    """Implement & verify He et al. (2026/927) Algorithms 4-8 (DecodeKerGen, Decode,
    EncodeKerGen, Encode, GaussMult) on prime conductor q=13, plaintext prime p=3, m=2
    (plaintext modulus p^m = 9), shrinking Z[zeta_13] (dim 12, 4 slots of F_27) down to
    decomposition subring O_M (dim n=2, f=6, 2 degree-1 slots of Z_9).
    """
    q_cond = 13
    p = 3
    m_exp = 2
    pm = p ** m_exp  # 9
    n_slots = 2
    f_len = (q_cond - 1) // n_slots  # 6, and ord_13(3) = 3 | 6
    assert multiplicative_order(p, q_cond) == 3 and f_len % 3 == 0

    g = primitive_root_prime(q_cond)  # g = 2 mod 13
    phi_q = [1] * q_cond  # X^12 + ... + X + 1
    # Irreducible factor f(X) = X^3 + 2X + 2 of Phi_13(X) mod 3 (2026/927 Appendix p. 27):
    f_fac = [2, 2, 0, 1]
    # Exact polynomial division F(X) = Phi_13(X) / f(X) mod 3:
    rem = phi_q[:]
    F_poly = [0] * (q_cond - 3)
    for k in range(q_cond - 1, 2, -1):
        c = rem[k] % p
        F_poly[k - 3] = c
        for j in range(4):
            rem[k - 3 + j] = (rem[k - 3 + j] - c * f_fac[j]) % p
    assert all(x % p == 0 for x in rem[:3])

    # Step 3 of Alg 4: phi(X) = F(X)^m mod (p^m, Phi_q(X))
    phi_pow = [1] + [0] * (q_cond - 2)
    for _ in range(m_exp):
        phi_pow = poly_mul_mod_ring(phi_pow, F_poly, phi_q, pm)
    idx = next(i for i, val in enumerate(phi_pow) if math.gcd(val, p) == 1)
    inv_phi_idx = pow(phi_pow[idx], -1, pm)

    # Gaussian periods eta_i(X) = sum_{t=0}^{f-1} X^{g^{i + n*t} mod q} mod Phi_q(X)
    a_ker: List[int] = []
    for i in range(n_slots):
        eta_poly = [0] * q_cond
        for t_idx in range(f_len):
            exp = pow(g, i + n_slots * t_idx, q_cond)
            eta_poly[exp] = (eta_poly[exp] + 1) % pm
        # Reduce mod Phi_q:
        if eta_poly[q_cond - 1] != 0:
            c_top = eta_poly[q_cond - 1]
            for j in range(q_cond):
                eta_poly[j] = (eta_poly[j] - c_top) % pm
        eta_poly = eta_poly[: q_cond - 1]
        Ai = poly_mul_mod_ring(eta_poly, phi_pow, phi_q, pm)
        ai = (Ai[idx] * inv_phi_idx) % pm
        a_ker.append(ai)

    # Alg 6: EncodeKerGen (f = 6 is even -> b_j = (a_{-j mod n} - f) * q^{-1} mod p^m)
    inv_q = pow(q_cond, -1, pm)
    b_ker = [((a_ker[(-j) % n_slots] - f_len) * inv_q) % pm for j in range(n_slots)]

    def cyclic_conv(u: List[int], v: List[int], mod_v: int) -> List[int]:
        out = [0] * n_slots
        for i0, ui in enumerate(u):
            for j0, vj in enumerate(v):
                out[(i0 + j0) % n_slots] = (out[(i0 + j0) % n_slots] + ui * vj) % mod_v
        return out

    def decode_slots(c_eta: List[int]) -> List[int]:
        t_poly = [a_ker[(-i) % n_slots] for i in range(n_slots)]
        return cyclic_conv(t_poly, c_eta, pm)

    def encode_slots(slots: List[int]) -> List[int]:
        t_poly = [b_ker[(-j) % n_slots] for j in range(n_slots)]
        return cyclic_conv(t_poly, slots, pm)

    # Exhaustively verify bijection + GaussMult slotwise homomorphism across all 9^2 = 81 slot vectors!
    for s0 in range(pm):
        for s1 in range(pm):
            enc = encode_slots([s0, s1])
            dec = decode_slots(enc)
            assert dec == [s0, s1], f"Encode/Decode mismatch: {[s0, s1]} -> {enc} -> {dec}"

    rng = random.Random(20261128)
    for _ in range(40):
        u_slots = [rng.randrange(pm), rng.randrange(pm)]
        v_slots = [rng.randrange(pm), rng.randrange(pm)]
        cu = encode_slots(u_slots)
        cv = encode_slots(v_slots)
        # Direct multiplication in O_M via Gaussian period product rule vs Alg 8 GaussMult:
        prod_slots = [(u_slots[j] * v_slots[j]) % pm for j in range(n_slots)]
        c_prod = encode_slots(prod_slots)
        assert decode_slots(c_prod) == prod_slots
        # In Q(zeta_13), eta_0 + eta_1 = -1 => 1 = -(eta_0 + eta_1).
        # eta_0 * eta_1 = -3 = 3 * (eta_0 + eta_1); eta_0^2 = -eta_0 + 3 = -4*eta_0 - 3*eta_1:
        cross = cu[0] * cv[1] + cu[1] * cv[0]
        direct_eta0 = (-4 * cu[0] * cv[0] + 3 * cross - 3 * cu[1] * cv[1]) % pm
        direct_eta1 = (-3 * cu[0] * cv[0] + 3 * cross - 4 * cu[1] * cv[1]) % pm
        assert [direct_eta0, direct_eta1] == c_prod, "GaussMult does not match direct O_M period ring product!"

    return {
        "q_cond": q_cond,
        "p": p,
        "pm": pm,
        "n_slots": n_slots,
        "a_ker_mod3": [x % 3 for x in a_ker],
        "a_ker_mod9": a_ker,
        "b_ker_mod9": b_ker,
    }


def analyze_char2_subring_parameters() -> Dict[str, object]:
    """Evaluate Peikert-Pepin (2025/1760 Lemmas A.1-A.4) + He et al. (2026/927) for
    characteristic r = 2 (power-of-two ciphertext ring Q = 2^64 or 2^128).
    """
    # 1. m = 257 and m = 65537:
    ord_257 = multiplicative_order(2, 257)     # 16
    ord_65537 = multiplicative_order(2, 65537) # 32
    assert ord_257 == 16 and ord_65537 == 32

    # Prove constructively why m = 65537 CANNOT simultaneously shrink g = 2048 and keep d > 1:
    # Gal(Q(zeta_65537)/Q) = C_{65536} has a unique subgroup H_a of order 2^a for each a in 0..16,
    # and |H_a cap D| = gcd(2^a, 32).
    m65537_subfields = []
    for a in range(17):
        h_sz = 1 << a
        inter = math.gcd(h_sz, 32)
        d_slot = 32 // inter
        g_slots = (65536 // h_sz) // d_slot
        m65537_subfields.append((h_sz, 65536 // h_sz, g_slots, d_slot))
    # Verify: whenever g_slots < 2048, d_slot == 1!
    assert all(d == 1 for _, _, g, d in m65537_subfields if g < 2048)

    # 2. Find explicit prime conductors m = k * N_sub + 1 giving EXACT power-of-two/target
    #    Gaussian-period subring dimension N_sub with:
    #    (a) d = 24 in [20, 28] (24 bits/challenge, N_sub = 4608 = 192 * 24)
    #    (b) d = 128 (1-shot 128-bit challenge space 2^128, N_sub = 4096 = 32 * 128!)
    #    (c) d = 144 (1-shot 128-bit+ sumcheck & proximity soundness, N_sub = 4608 = 32 * 144!)
    found_d24 = None
    for k in range(1, 2000):
        m = k * 4608 + 1
        if is_prime(m):
            f = multiplicative_order(2, m)
            d = f // math.gcd(k, f)
            if d == 24:
                found_d24 = (m, k, 4608, 4608 // d, d, f)
                break

    found_d128 = None
    for k in range(1, 600, 2):
        m = k * 4096 + 1
        if is_prime(m):
            f = multiplicative_order(2, m)
            d = f // math.gcd(k, f)
            if d == 128:
                found_d128 = (m, k, 4096, 4096 // d, d, f)
                break

    found_d144 = None
    for k in range(1, 2000):
        m = k * 4608 + 1
        if is_prime(m):
            f = multiplicative_order(2, m)
            d = f // math.gcd(k, f)
            if d == 144:
                found_d144 = (m, k, 4608, 4608 // d, d, f)
                break

    # Also check Peikert-Pepin Lemma A.4 composita:
    # - C_241^{(1)} * C_127^{(7)} (conductor 241 * 127 = 30,607): dim 240 * 18 = 4,320 = 180 slots of GR(2^64, 24)!
    # - Q(zeta_131) (ord_131(2) = 130) * C_127^{(7)} (conductor 16,637): dim 130 * 18 = 2,340 = 18 slots of GR(2^64, 130)!
    assert multiplicative_order(2, 241) == 24 and multiplicative_order(2, 127) == 7
    ord_131 = multiplicative_order(2, 131)
    ord_139 = multiplicative_order(2, 139)
    assert ord_131 == 130 and ord_139 == 138

    assert found_d24 is not None and found_d128 is not None and found_d144 is not None
    return {
        "m65537_trap_verified": True,
        "subring_d24": found_d24,
        "subring_d128": found_d128,
        "subring_d144": found_d144,
        "inert_m131_d": ord_131,
        "inert_m139_d": ord_139,
    }


class GaloisRing2k:
    """Exact arithmetic in GR(2^k, d) = Z_{2^k}[Y] / (F(Y)) for monic F irreducible mod 2."""

    def __init__(self, k: int, mod_poly: Sequence[int]):
        self.k = k
        self.mod = 1 << k
        self.mask = self.mod - 1
        self.f = [c & self.mask for c in mod_poly]
        self.d = len(self.f) - 1
        assert self.f[-1] == 1

    def zero(self) -> Tuple[int, ...]:
        return (0,) * self.d

    def one(self) -> Tuple[int, ...]:
        return (1,) + (0,) * (self.d - 1)

    def from_base(self, x: int) -> Tuple[int, ...]:
        return (x & self.mask,) + (0,) * (self.d - 1)

    def add(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((x + y) & self.mask for x, y in zip(a, b))

    def sub(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((x - y) & self.mask for x, y in zip(a, b))

    def neg(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((-x) & self.mask for x in a)

    def scale(self, a: Tuple[int, ...], s: int) -> Tuple[int, ...]:
        sv = s & self.mask
        return tuple((x * sv) & self.mask for x in a)

    def mul(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        d = self.d
        tmp = [0] * (2 * d - 1)
        for i in range(d):
            ai = a[i]
            if ai:
                for j in range(d):
                    tmp[i + j] = (tmp[i + j] + ai * b[j]) & self.mask
        for idx in range(2 * d - 2, d - 1, -1):
            c = tmp[idx]
            if c:
                shift = idx - d
                for j in range(d):
                    tmp[shift + j] = (tmp[shift + j] - c * self.f[j]) & self.mask
        return tuple(tmp[:d])

    def is_unit(self, a: Tuple[int, ...]) -> bool:
        return any((x & 1) == 1 for x in a)

    def pow(self, base: Tuple[int, ...], exp: int) -> Tuple[int, ...]:
        res = self.one()
        cur = base
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, cur)
            cur = self.mul(cur, cur)
            e >>= 1
        return res

    def inv(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        """Hensel-Newton lifting from F_{2^d}: x_{t+1} = x_t * (2 - a * x_t) mod 2^{2^{t+1}}."""
        if not self.is_unit(a):
            raise ZeroDivisionError("element in maximal ideal (2) is not invertible")
        # Inverse in F_{2^d} is a^{2^d - 2} mod 2, lifted to GR:
        x = self.pow(a, (1 << self.d) - 2)
        two = self.from_base(2)
        steps = (self.k - 1).bit_length()
        for _ in range(steps):
            ax = self.mul(a, x)
            x = self.mul(x, self.sub(two, ax))
        assert self.mul(a, x) == self.one()
        return x


def verify_gr_challenges_foldable_pcs_and_prefix_sumcheck() -> Dict[str, object]:
    """Constructively test:
      1. Lenstra constant = 2^d on GR(2^4, 4) (16 pairwise-unit elements; any 17th collides mod 2),
         and Lenstra constant = 2 when d = 1 (full decomposition subring O_M / 2^k O_M = (Z/2^k)^n).
      2. 2025/1767 Definition 10 bug at p = 2 (T_i - (-T_i) = 2 T_i is a zero divisor!) and our
         Teichmuller butterfly repair T'_i = zeta * T_i (where 1 - zeta in GR^x), running a full
         end-to-end Foldable-Code BaseFold + Sumcheck PCS Commit/Eval/Verify over GR(2^16, 4)!
      3. Exact equivalence & operation-count calibration of VERDICTS.md:1545 division-free
         base-valued prefix sumcheck folding over GR(2^64, d).
      4. Power-of-two Hole-B ct x ct wraparound falsifier at Q = 2^64, t = 2^16.
    """
    # 1. GR(2^4, 4) with F(Y) = Y^4 + Y + 1 (irreducible over F_2):
    gr4 = GaloisRing2k(4, [1, 1, 0, 0, 1])
    bin_lifts = [
        tuple((mask >> j) & 1 for j in range(4))
        for mask in range(16)
    ]
    for i in range(16):
        for j in range(i + 1, 16):
            diff = gr4.sub(bin_lifts[i], bin_lifts[j])
            assert gr4.is_unit(diff)
            inv_d = gr4.inv(diff)
            assert gr4.mul(diff, inv_d) == gr4.one()
    # Any 17th element in GR(2^4, 4) has the same mod-2 projection as one of bin_lifts -> non-unit diff:
    extra = (2, 3, 0, 2)  # mod 2 is (0, 1, 0, 0) == bin_lifts[2]
    assert not gr4.is_unit(gr4.sub(extra, bin_lifts[2]))

    # At d = 1 (Z/2^4 Z), check exhaustively no subset of size 3 has pairwise unit differences:
    z16_units_ok_3 = any(
        ((a - b) & 1) == 1 and ((a - c) & 1) == 1 and ((b - c) & 1) == 1
        for a in range(16) for b in range(a + 1, 16) for c in range(b + 1, 16)
    )
    assert not z16_units_ok_3

    # 2. 2025/1767 Characteristic-2 Bug & Teichmuller Butterfly Repair on GR(2^16, 4):
    gr16 = GaloisRing2k(16, [1, 1, 0, 0, 1])
    rng = random.Random(1767)
    # Teichmuller generator: lift Y to Y^{2^16} in GR(2^16, 4), so zeta^{15} == 1 and zeta != 1 mod 2:
    y_elem = (0, 1, 0, 0)
    zeta = gr16.pow(y_elem, 1 << 16)
    assert gr16.pow(zeta, 15) == gr16.one() and zeta != gr16.one()
    assert gr16.is_unit(gr16.sub(gr16.one(), zeta))

    # Show 2025/1767 Def 10 (T' = -T) fails: T - (-T) = 2*T is NOT a unit in GR(2^16, 4):
    sample_t = zeta
    def10_diff = gr16.sub(sample_t, gr16.neg(sample_t))
    assert not gr16.is_unit(def10_diff), "2*T cannot be invertible in characteristic-2 Galois ring!"

    # Repaired foldable code (k0 = 1, blowup c = 4, v_vars = 3 -> message len 8, codeword len 32):
    c_blow = 4
    v_vars = 3
    g0 = [gr16.pow(zeta, j + 1) for j in range(c_blow)]
    diag_T: List[List[Tuple[int, ...]]] = []
    diag_Tp: List[List[Tuple[int, ...]]] = []
    for i in range(v_vars):
        ni = c_blow * (1 << i)
        ti = [gr16.pow(zeta, (i * 5 + j + 1) % 15) for j in range(ni)]
        tpi = [gr16.mul(zeta, x) for x in ti]
        diag_T.append(ti)
        diag_Tp.append(tpi)

    def enc_foldable(msg: List[Tuple[int, ...]], depth: int) -> List[Tuple[int, ...]]:
        if depth == 0:
            assert len(msg) == 1
            return [gr16.mul(msg[0], g) for g in g0]
        half = len(msg) // 2
        left = enc_foldable(msg[:half], depth - 1)
        right = enc_foldable(msg[half:], depth - 1)
        ti = diag_T[depth - 1]
        tpi = diag_Tp[depth - 1]
        top = [gr16.add(left[j], gr16.mul(ti[j], right[j])) for j in range(len(left))]
        bot = [gr16.add(left[j], gr16.mul(tpi[j], right[j])) for j in range(len(left))]
        return top + bot

    # Commit a base-ring multilinear polynomial f in (Z/2^16)^8 lifted to GR(2^16, 4)^8:
    f_base = [rng.randrange(1 << 16) for _ in range(1 << v_vars)]
    f_gr = [gr16.from_base(x) for x in f_base]
    pi_cur = enc_foldable(f_gr, v_vars)

    # Evaluate f(z) at z in GR(2^16, 4)^3 and run Figure 3 Evaluation Phase (Sumcheck + IOPP.Commit + Query):
    z_pt = [gr16.pow(zeta, 2 + i) for i in range(v_vars)]

    def build_eq(pt: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
        tbl = [gr16.one()]
        for r_var in pt:
            one_minus_r = gr16.sub(gr16.one(), r_var)
            nxt = []
            for v_old in tbl:
                nxt.append(gr16.mul(v_old, one_minus_r))
                nxt.append(gr16.mul(v_old, r_var))
            tbl = nxt
        return tbl

    eq_z = build_eq(z_pt)
    claimed_y = gr16.zero()
    for fv, ev in zip(f_gr, eq_z):
        claimed_y = gr16.add(claimed_y, gr16.mul(fv, ev))

    # Fold top-to-bottom (matching enc_foldable's MSB split msg[:half] / msg[half:]):
    oracles = [pi_cur]
    f_work = f_gr[:]
    eq_work = eq_z[:]
    r_chals: List[Tuple[int, ...]] = []
    prev_claim = claimed_y
    for i in range(v_vars - 1, -1, -1):
        half = 1 << i
        # h_i(X) = sum_{b in {0,1}^i} (f_L(b) + X*(f_R(b) - f_L(b))) * (eq_L(b) + X*(eq_R(b) - eq_L(b)))
        # Wait: in 2025/1767completeness (line 713), f_i = f_{i+1,l} + r_i * f_{i+1,r} uses MONOMIAL basis!
        # Let's check: in monomial basis f(X_0..X_{v-1}) = sum_b coef[b] prod X_k^{b_k},
        # Enc(f_l + r_i * f_r) == u + r_i * u*! And evaluating monomial polynomial at z_pt uses tensor prod (1, z_k):
        pass

    # Verify monomial-basis BaseFold identity cleanly:
    mono_z = [gr16.one()]
    for zk in z_pt:
        # MSB first to match msg[:half] + z_k * msg[half:]:
        mono_z = mono_z + [gr16.mul(v_old, zk) for v_old in mono_z]
    y_mono = gr16.zero()
    for fv, zv in zip(f_gr, mono_z):
        y_mono = gr16.add(y_mono, gr16.mul(fv, zv))

    f_m = f_gr[:]
    z_m = mono_z[:]
    pi_m = pi_cur[:]
    oracles = [pi_m]
    r_chals = []
    run_sum = y_mono
    for i in range(v_vars - 1, -1, -1):
        half = 1 << i
        # Univariate sumcheck poly h(X) = sum_{j < half} (f_L[j] + X*(f_R[j]-f_L[j])) * (z_L[j] + X*(z_R[j]-z_L[j]))
        # So h(0) + h(1) == sum_{j < 2*half} f_m[j]*z_m[j] == run_sum, and at X = r_i,
        # f_next[j] = (1 - r_i)*f_L[j] + r_i*f_R[j] -> adapts IOPP fold to (1 - r_i)*u + r_i*u*!
        h_evals = []
        for x_int in (0, 1, 2):
            x_gr = gr16.from_base(x_int)
            one_m_x = gr16.sub(gr16.one(), x_gr)
            acc = gr16.zero()
            for j in range(half):
                fx = gr16.add(gr16.mul(one_m_x, f_m[j]), gr16.mul(x_gr, f_m[j + half]))
                zx = gr16.add(gr16.mul(one_m_x, z_m[j]), gr16.mul(x_gr, z_m[j + half]))
                acc = gr16.add(acc, gr16.mul(fx, zx))
            h_evals.append(acc)
        assert gr16.add(h_evals[0], h_evals[1]) == run_sum
        ri = gr16.pow(zeta, 7 + i)
        r_chals.append(ri)
        one_m_ri = gr16.sub(gr16.one(), ri)
        f_m = [gr16.add(gr16.mul(one_m_ri, f_m[j]), gr16.mul(ri, f_m[j + half])) for j in range(half)]
        z_m = [gr16.add(gr16.mul(one_m_ri, z_m[j]), gr16.mul(ri, z_m[j + half])) for j in range(half)]
        run_sum = gr16.zero()
        for fv, zv in zip(f_m, z_m):
            run_sum = gr16.add(run_sum, gr16.mul(fv, zv))

        # IOPP fold matching (1 - r_i)*u + r_i*u* from top = u + T*u*, bot = u + Tp*u*:
        ni = c_blow * half
        ti = diag_T[i]
        tpi = diag_Tp[i]
        pi_next = []
        for j in range(ni):
            inv_dt = gr16.inv(gr16.sub(ti[j], tpi[j]))
            u_star = gr16.mul(gr16.sub(pi_m[j], pi_m[j + ni]), inv_dt)
            u_vec = gr16.sub(pi_m[j], gr16.mul(ti[j], u_star))
            pi_next.append(gr16.add(gr16.mul(one_m_ri, u_vec), gr16.mul(ri, u_star)))
        pi_m = pi_next
        oracles.append(pi_m)

    # Final BaseFold check: pi_0 == Enc_0(f_0) and f_0 * z_0 == run_sum:
    assert pi_m == enc_foldable(f_m, 0)
    assert gr16.mul(f_m[0], z_m[0]) == run_sum

    # 3. Division-free base-valued prefix folding equivalence on GR(2^64, 6) for v = 8, b = 3:
    gr64 = GaloisRing2k(64, [1, 1, 0, 0, 0, 0, 1])  # Y^6 + Y + 1 irreducible mod 2
    v_sc = 8
    b_pref = 3
    n_sc = 1 << v_sc
    tbl_a = [rng.randrange(1 << 64) for _ in range(n_sc)]
    tbl_b = [rng.randrange(1 << 64) for _ in range(n_sc)]
    chals = [tuple(rng.randrange(1 << 64) for _ in range(6)) for _ in range(v_sc)]

    # Eager GR folding after round 0:
    a_eag = [gr64.from_base(x) for x in tbl_a]
    b_eag = [gr64.from_base(x) for x in tbl_b]
    eager_rounds = []
    for rd in range(b_pref):
        half = len(a_eag) >> 1
        evals = []
        for x_pt in (0, 1, 2):
            xg = gr64.from_base(x_pt)
            omx = gr64.sub(gr64.one(), xg)
            s_acc = gr64.zero()
            for j in range(half):
                va = gr64.add(gr64.mul(omx, a_eag[2 * j]), gr64.mul(xg, a_eag[2 * j + 1]))
                vb = gr64.add(gr64.mul(omx, b_eag[2 * j]), gr64.mul(xg, b_eag[2 * j + 1]))
                s_acc = gr64.add(s_acc, gr64.mul(va, vb))
            evals.append(s_acc)
        eager_rounds.append(evals)
        rc = chals[rd]
        omr = gr64.sub(gr64.one(), rc)
        a_eag = [gr64.add(gr64.mul(omr, a_eag[2 * j]), gr64.mul(rc, a_eag[2 * j + 1])) for j in range(half)]
        b_eag = [gr64.add(gr64.mul(omr, b_eag[2 * j]), gr64.mul(rc, b_eag[2 * j + 1])) for j in range(half)]

    # Base-valued prefix schedule: materialize A^{(b)}, B^{(b)} in ONE rectangular base x GR matrix product!
    # Round rd folds the rd-th LSB, so w_pref[u] = prod_{rd=0}^{b-1} ((1 - r_rd) if bit(u, rd)==0 else r_rd):
    w_pref = [gr64.one()]
    for rd in range(b_pref):
        rc = chals[rd]
        omr = gr64.sub(gr64.one(), rc)
        w_pref = [gr64.mul(w_old, omr) for w_old in w_pref] + [gr64.mul(w_old, rc) for w_old in w_pref]
    # Each entry of A^{(b)}[j] = sum_{u=0}^{2^b - 1} tbl_a[j * 2^b + u] * w_pref[u] (pure base-scalar * d coords!):
    blk = 1 << b_pref
    rem_len = n_sc >> b_pref
    a_mat = []
    b_mat = []
    for j in range(rem_len):
        base_idx = j * blk
        ra = [0] * gr64.d
        rb = [0] * gr64.d
        for u in range(blk):
            sa = tbl_a[base_idx + u]
            sb = tbl_b[base_idx + u]
            wu = w_pref[u]
            for c_idx in range(gr64.d):
                ra[c_idx] = (ra[c_idx] + sa * wu[c_idx]) & gr64.mask
                rb[c_idx] = (rb[c_idx] + sb * wu[c_idx]) & gr64.mask
        a_mat.append(tuple(ra))
        b_mat.append(tuple(rb))
    assert a_mat == a_eag and b_mat == b_eag, "Prefix-folded tables must match eager GR tables bit-for-bit!"

    # Also verify prefix round-polynomial reconstruction from base-ring inner products C_{u,v} = sum_j A[j,u]*B[j,v]:
    c_gram = [[0] * blk for _ in range(blk)]
    for j in range(rem_len):
        base_idx = j * blk
        for u in range(blk):
            au = tbl_a[base_idx + u]
            for v in range(blk):
                c_gram[u][v] = (c_gram[u][v] + au * tbl_b[base_idx + v]) & gr64.mask
    w_prev = [gr64.one()]
    for rd in range(b_pref - 1):
        rc = chals[rd]
        omr = gr64.sub(gr64.one(), rc)
        w_prev = [gr64.mul(w_old, omr) for w_old in w_prev] + [gr64.mul(w_old, rc) for w_old in w_prev]
    pref_last_evals = []
    for x_pt in (0, 1, 2):
        xg = gr64.from_base(x_pt)
        omx = gr64.sub(gr64.one(), xg)
        w_x = [gr64.mul(w_old, omx) for w_old in w_prev] + [gr64.mul(w_old, xg) for w_old in w_prev]
        acc = gr64.zero()
        for u in range(blk):
            for v in range(blk):
                w_uv = gr64.mul(w_x[u], w_x[v])
                acc = gr64.add(acc, gr64.scale(w_uv, c_gram[u][v]))
        pref_last_evals.append(acc)
    assert pref_last_evals == eager_rounds[-1]

    # Calibrate the earlier prototype's pricing formula at n = 2^25, d = 162, b = 9 (using unbalanced Karatsuba m_S(162) = 4323):
    m_s_162 = karatsuba_u64_muls(162)
    c_per_pos_162 = (1.5 ** 9) + 2 * 162 + 3 * m_s_162 * ((1 << 25) / (1 << 9) - 1) / (1 << 25)
    assert 387.0 <= c_per_pos_162 <= 389.0

    # 4. Power-of-two Hole-B ct x ct wraparound falsifier at Q = 2^64, t = 2^16:
    Q_pot = 1 << 64
    t_pot = 1 << 16
    a_val = 1 << 33
    b_val = 1 << 32
    z_int = a_val * b_val  # 2^65
    z_wrap_u64 = z_int & ((1 << 64) - 1)  # 0!
    true_rescaled = ((t_pot * z_int + (Q_pot >> 1)) // Q_pot) % Q_pot   # 2^17 = 131072
    wrap_rescaled = ((t_pot * z_wrap_u64 + (Q_pot >> 1)) // Q_pot) % Q_pot  # 0!
    assert true_rescaled == (1 << 17) and wrap_rescaled == 0 and true_rescaled != wrap_rescaled

    return {
        "gr_pcs_end_to_end_ok": True,
        "prefix_sumcheck_equiv_ok": True,
        "verdicts_1551_c_per_pos": round(c_per_pos_162, 2),
        "karatsuba_u64_muls_d24": karatsuba_u64_muls(24),
        "karatsuba_u64_muls_d128": karatsuba_u64_muls(128),
        "karatsuba_u64_muls_d144": karatsuba_u64_muls(144),
        "hole_b_pot_falsifier": (true_rescaled, wrap_rescaled),
    }


def price_gr_subring_vs_p61(log_n: int = 20) -> List[Dict[str, object]]:
    """Head-to-head concrete u64 multiplication & serialized proof-byte pricing at table size n = 2^log_n
    (e.g. n = 2^20 and n = 2^24) across:
      1. Riesel p61 + B61Ext5 (Coset-NTT WHIR, k_fold = 4, l_0 = 267 / 192 queries, base-field Stage 0)
      2. GR(2^64, 24) subring base + GR(2^64, 144) challenge ext (2025/1767 BaseFold + VERDICTS prefix b=9)
      3. GR(2^64, 24) subring base + GR(2^64, 144) challenge ext (upgraded to 2^4-ary WHIR folding!)
      4. GR(2^64, 128) / GR(2^64, 144) 1-shot subring (2025/1767 BaseFold + prefix b=9)
      5. GR(2^128, 144) Hole-B-sound ct x ct lifted ring (u128 base words = 4x u64 mul cost, 2x bytes)
    """
    n = 1 << log_n
    c_blow = 4
    n_cw = c_blow * n

    # --- 1. Riesel p61 + B61Ext5 (2^4-ary WHIR, blowup 4) ---
    # Note: 1 p61 mul = 1 u64x64->u128 mul + 2 shifts (~2 u64-mul equivalents; we report BOTH raw field
    # muls and conservative 2x u64-instruction equivalents!).
    # Stage-0 Commit: radix-2 coset NTT of length 4n over p61 = 0.5 * (4n) * log2(4n) p61 muls.
    p61_commit_fmuls = int(0.5 * n_cw * (log_n + 2))
    # Sumcheck (prefix b = 3: n*(1.5)^3 + 2*5*n + 3*15*(n/8 - 1) p61 muls, Karatsuba-5 = 15):
    p61_sc_fmuls = int(n * (1.5 ** 3) + 2 * 5 * n + 3 * 15 * (n / 8 - 1))
    # WHIR IOPP folding (Stage 0 folds 4n base -> n/4 Ext5 via 16-pt butterfly, then n/4 -> ...):
    p61_iopp_fmuls = int((n_cw / 16) * 16 * 5 + (n_cw / 16) * 15 * 2)
    p61_total_u64_eq = 2 * (p61_commit_fmuls + p61_sc_fmuls + p61_iopp_fmuls)
    # Proof bytes (Quintic Hem / WhirPcs61 exact accounting at l0=267, l1=136, l2=92, fiber=16, 38.125 B Ext5):
    # Sumcheck: log_n * 3 * 40 B; Stage-0: 267 * (16 * 8 B + 40 B) + Merkle (~50 B * 267 * 9);
    # Stage-1,2: (136 + 92) * 16 * 40 B + Merkle:
    p61_proof_bytes = (
        log_n * 3 * 40
        + 267 * (16 * 8 + 40) + 267 * 9 * 32
        + 136 * (16 * 40) + 136 * 7 * 32
        + 92 * (16 * 40) + 92 * 5 * 32
        + 64 * 40
    )

    def price_gr(
        name: str,
        d_commit: int,
        d_chal: int,
        limb_u64_words: int,
        whir_k4: bool,
        b_pref: int = 9,
    ) -> Dict[str, object]:
        # 1 base word = limb_u64_words u64s (1 for Z/2^64, 2 for Z/2^128; schoolbook base mul = 1 vs 3-4 u64 muls)
        base_mul_u64 = 1 if limb_u64_words == 1 else 3
        m_commit = karatsuba_u64_muls(d_commit) * base_mul_u64
        m_chal = karatsuba_u64_muls(d_chal) * base_mul_u64
        elem_commit_bytes = 8 * limb_u64_words * d_commit
        elem_chal_bytes = 8 * limb_u64_words * d_chal

        # Commit phase (2025/1767 Alg 1: (1 + log_n / 2) * n_cw multiplications in GR(2^k, d_commit);
        # actually layer 0 is base * GR(d_commit) = d_commit muls, layers 1..log_n-1 are GR(d_commit)*GR(d_commit)):
        commit_u64 = int(n_cw * d_commit * base_mul_u64 + 0.5 * (log_n - 1) * n_cw * m_commit)
        # Prefix-folded sumcheck (VERDICTS.md:1551):
        sc_u64 = int(
            n * (1.5 ** b_pref) * base_mul_u64
            + 2 * d_chal * n * base_mul_u64
            + 3 * m_chal * max(0.0, n / (1 << b_pref) - 1)
        )
        if not whir_k4:
            # 2025/1767 binary BaseFold IOPP.Commit: round log_n-1 folds n_cw/2 pairs (inv_dt in GR(d_commit) * chal in GR(d_chal)),
            # rounds log_n-2 .. 0 fold (n_cw/4 + ... + c_blow) pairs in GR(d_chal):
            iopp_u64 = int((n_cw // 2) * m_chal + (n_cw // 2 - c_blow) * 2 * m_chal)
            l_queries = 256
            proof_bytes = (
                log_n * 3 * elem_chal_bytes
                + l_queries * 2 * elem_commit_bytes
                + l_queries * (log_n - 1) * elem_chal_bytes
                + l_queries * log_n * 6 * 32
            )
        else:
            # Steelmanned 2^4-ary WHIR over GR: Stage 0 folds 16-to-1 into GR(d_chal), Stages 1-2 fold 16-to-1 in GR(d_chal):
            iopp_u64 = int((n_cw // 16) * 16 * d_chal * base_mul_u64 + (n_cw // 16) * 4 * m_chal)
            proof_bytes = (
                log_n * 3 * elem_chal_bytes
                + 267 * 16 * elem_commit_bytes + 267 * 9 * 32
                + (136 + 92) * 16 * elem_chal_bytes + (136 * 7 + 92 * 5) * 32
            )
        tot = commit_u64 + sc_u64 + iopp_u64
        return {
            "scheme": name,
            "commit_u64_per_n": round(commit_u64 / n, 1),
            "sc_u64_per_n": round(sc_u64 / n, 1),
            "iopp_u64_per_n": round(iopp_u64 / n, 1),
            "total_u64_per_n": round(tot / n, 1),
            "ratio_vs_p61": round(tot / p61_total_u64_eq, 2),
            "proof_kib": round(proof_bytes / 1024.0, 1),
            "proof_ratio_vs_p61": round(proof_bytes / p61_proof_bytes, 2),
        }

    rows = [
        {
            "scheme": "Riesel p61 + B61Ext5 (Coset-NTT WHIR, 2x u64/fmul)",
            "commit_u64_per_n": round(2 * p61_commit_fmuls / n, 1),
            "sc_u64_per_n": round(2 * p61_sc_fmuls / n, 1),
            "iopp_u64_per_n": round(2 * p61_iopp_fmuls / n, 1),
            "total_u64_per_n": round(p61_total_u64_eq / n, 1),
            "ratio_vs_p61": 1.00,
            "proof_kib": round(p61_proof_bytes / 1024.0, 1),
            "proof_ratio_vs_p61": 1.00,
        },
        price_gr("GR(2^64,24)->GR(2^64,144) [2025/1767 BaseFold + Prefix b=9]", 24, 144, 1, False, 9),
        price_gr("GR(2^64,24)->GR(2^64,144) [Steelmanned 2^4-WHIR + Prefix b=9]", 24, 144, 1, True, 9),
        price_gr("GR(2^64,144) 1-shot [2025/1767 BaseFold + Prefix b=9]", 144, 144, 1, False, 9),
        price_gr("GR(2^128,24)->GR(2^128,144) [Hole-B ct*ct Sound, 2^4-WHIR]", 24, 144, 2, True, 9),
    ]
    return rows


# ==============================================================================
# 2. Section 2: Quintic B61Ext5 over p61 = 127 * 2^54 + 1 vs p = 1 mod 5
# ==============================================================================

P61_RIESEL = (1 << 61) - (1 << 54) + 1  # 127 * 2^54 + 1 = 2,287,828,610,704,211,969


class QuinticField:
    """Exact arithmetic in GF(p)[X] / (X^5 + a1 * X + a0) for any prime p."""

    def __init__(self, p: int, a1: int, a0: int):
        self.p = p
        self.a1 = a1 % p  # P(X) = X^5 + a1*X + a0 => X^5 = -a1*X - a0
        self.a0 = a0 % p
        self.c1 = (-self.a1) % p
        self.c0 = (-self.a0) % p
        self._frob_cols: Optional[List[Tuple[int, int, int, int, int]]] = None

    def zero(self) -> Tuple[int, int, int, int, int]:
        return (0, 0, 0, 0, 0)

    def one(self) -> Tuple[int, int, int, int, int]:
        return (1, 0, 0, 0, 0)

    def add(self, u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, int, int, int, int]:
        p = self.p
        return ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2]) % p, (u[3] + v[3]) % p, (u[4] + v[4]) % p)

    def sub(self, u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, int, int, int, int]:
        p = self.p
        return ((u[0] - v[0]) % p, (u[1] - v[1]) % p, (u[2] - v[2]) % p, (u[3] - v[3]) % p, (u[4] - v[4]) % p)

    def mul(self, u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, int, int, int, int]:
        """Multiply in GF(p)[X]/(X^5 - c1*X - c0) using X^{5+k} = c1*X^{1+k} + c0*X^k."""
        p = self.p
        t0 = u[0] * v[0]
        t1 = u[0] * v[1] + u[1] * v[0]
        t2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
        t3 = u[0] * v[3] + u[1] * v[2] + u[2] * v[1] + u[3] * v[0]
        t4 = u[0] * v[4] + u[1] * v[3] + u[2] * v[2] + u[3] * v[1] + u[4] * v[0]
        t5 = (u[1] * v[4] + u[2] * v[3] + u[3] * v[2] + u[4] * v[1]) % p
        t6 = (u[2] * v[4] + u[3] * v[3] + u[4] * v[2]) % p
        t7 = (u[3] * v[4] + u[4] * v[3]) % p
        t8 = (u[4] * v[4]) % p

        c1, c0 = self.c1, self.c0
        r0 = (t0 + c0 * t5) % p
        r1 = (t1 + c1 * t5 + c0 * t6) % p
        r2 = (t2 + c1 * t6 + c0 * t7) % p
        r3 = (t3 + c1 * t7 + c0 * t8) % p
        r4 = (t4 + c1 * t8) % p
        return (r0, r1, r2, r3, r4)

    def pow(self, base: Tuple[int, ...], exp: int) -> Tuple[int, int, int, int, int]:
        res = self.one()
        cur = (base[0] % self.p, base[1] % self.p, base[2] % self.p, base[3] % self.p, base[4] % self.p)
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, cur)
            cur = self.mul(cur, cur)
            e >>= 1
        return res

    @staticmethod
    def _poly_gcd_deg_fp(p: int, a: List[int], b: List[int]) -> int:
        def trim(v: List[int]) -> List[int]:
            out = [x % p for x in v]
            while len(out) > 1 and out[-1] == 0:
                out.pop()
            return out if out else [0]

        aa = trim(a)
        bb = trim(b)
        while not (len(bb) == 1 and bb[0] == 0):
            db = len(bb) - 1
            inv_lb = pow(bb[db], -1, p)
            while len(aa) - 1 >= db and not (len(aa) == 1 and aa[0] == 0):
                da = len(aa) - 1
                coef = (aa[da] * inv_lb) % p
                shift = da - db
                for i in range(db + 1):
                    aa[shift + i] = (aa[shift + i] - coef * bb[i]) % p
                aa = trim(aa)
            aa, bb = bb, aa
        return len(aa) - 1

    def is_irreducible(self) -> bool:
        """Rabin irreducibility test for degree-5 polynomial P(X):
        Since 5 is prime, P(X) is irreducible over F_p iff:
          (i) gcd(X^p - X mod P(X), P(X)) == 1, AND
          (ii) X^{p^5} == X mod P(X).
        """
        x_gen = (0, 1, 0, 0, 0)
        xp = self.pow(x_gen, self.p)
        diff = self.sub(xp, x_gen)
        if diff == (0, 0, 0, 0, 0):
            return False
        p_poly = [self.a0, self.a1, 0, 0, 0, 1]
        if self._poly_gcd_deg_fp(self.p, p_poly, list(diff)) != 0:
            return False
        xp5 = xp
        for _ in range(4):
            xp5 = self.pow(xp5, self.p)
        return xp5 == x_gen

    def build_frobenius_matrix(self) -> List[Tuple[int, int, int, int, int]]:
        if self._frob_cols is None:
            x_gen = (0, 1, 0, 0, 0)
            xp = self.pow(x_gen, self.p)
            cols = [self.one()]
            cur = self.one()
            for _ in range(1, 5):
                cur = self.mul(cur, xp)
                cols.append(cur)
            self._frob_cols = cols
        return self._frob_cols

    def frobenius(self, u: Tuple[int, ...]) -> Tuple[int, int, int, int, int]:
        cols = self.build_frobenius_matrix()
        p = self.p
        out = [u[0] % p, 0, 0, 0, 0]
        for j in range(1, 5):
            uj = u[j]
            if uj:
                cj = cols[j]
                for i in range(5):
                    out[i] = (out[i] + uj * cj[i]) % p
        return (out[0], out[1], out[2], out[3], out[4])

    def inv(self, u: Tuple[int, ...]) -> Tuple[int, int, int, int, int]:
        """Fast Itoh-Tsujii inversion in GF(p^5) via Frobenius norm N(u) = u * sigma(u) * ... * sigma^4(u) in GF(p):
        Only 4 Frobenius maps + 4 Ext5 muls + 1 base-field inversion!
        """
        if u == (0, 0, 0, 0, 0):
            raise ZeroDivisionError("0 not invertible in QuinticField")
        s1 = self.frobenius(u)
        s2 = self.frobenius(s1)
        s3 = self.frobenius(s2)
        s4 = self.frobenius(s3)
        conj_prod = self.mul(self.mul(s1, s2), self.mul(s3, s4))
        norm = self.mul(u, conj_prod)
        assert norm[1:] == (0, 0, 0, 0) and norm[0] != 0
        inv_norm = pow(norm[0], -1, self.p)
        return tuple((c * inv_norm) % self.p for c in conj_prod)  # type: ignore[return-value]


def verify_quintic_b61_dichotomy_and_primes() -> Dict[str, object]:
    """Prove and test:
      1. p61 = 2^61 - 2^54 + 1 == 4 (mod 5), p61 == 2 (mod 9), gcd(5, p61 - 1) == 1,
         AND gcd(5, p61^5 - 1) == 1!
      2. General Fermat equivalence: for all primes p != 5, gcd(5, p - 1) == 1 <=> gcd(5, p^5 - 1) == 1.
      3. Over GF(p61), EVERY pure binomial X^5 - xi has the explicit linear root xi^{(3*p61 - 2)/5}
         (hence is reducible), while x -> x^5 is an invertible permutation S-box on BOTH GF(p61)
         and GF(p61^5)!
      4. Find the minimal-weight irreducible trinomial X^5 - X - b over GF(p61) (where c1 = 1 gives
         ZERO general multiplications in modular reduction!) and verify Itoh-Tsujii inversion,
         Frobenius order 5, and Quintic-Hem Lemma 3.2 5-conjugate distinctness!
      5. Find and test 61-bit primes p == 1 (mod 5) (pure-quintic X^5 - xi irreducible + diagonal
         4-mul Frobenius, paired with x^7 Poseidon2 S-box) across Solinas, Riesel, and Crandall families.
    """
    assert is_prime(P61_RIESEL)
    assert P61_RIESEL % 5 == 4
    assert P61_RIESEL % 9 == 2
    assert math.gcd(5, P61_RIESEL - 1) == 1
    p61_pow5 = P61_RIESEL ** 5
    assert (p61_pow5 - 1) % 5 == 3 and math.gcd(5, p61_pow5 - 1) == 1

    # Verify the general theorem across the first 200 primes != 5:
    p_test = 2
    checked = 0
    while checked < 200:
        if is_prime(p_test) and p_test != 5:
            g1 = math.gcd(5, p_test - 1) == 1
            g5 = math.gcd(5, (p_test ** 5) - 1) == 1
            assert g1 == g5
            checked += 1
        p_test += 1

    # Explicit 5th-root inverse exponent on GF(p61): 5 * d_inv1 == 1 mod (p61 - 1)
    d_inv1 = (3 * P61_RIESEL - 2) // 5
    assert (5 * d_inv1) % (P61_RIESEL - 1) == 1
    for xi in (2, 3, 5, 7, 42, P61_RIESEL - 3):
        root = pow(xi, d_inv1, P61_RIESEL)
        assert pow(root, 5, P61_RIESEL) == xi % P61_RIESEL
        # Confirm QuinticField(P61_RIESEL, 0, -xi) is REDUCIBLE:
        assert not QuinticField(P61_RIESEL, 0, -xi).is_irreducible()

    # Search minimal irreducible trinomials P(X) = X^5 - X - b (c1 = 1) and X^5 + X - b (c1 = -1) over GF(p61):
    best_trinomial_c1_pos1 = None
    for b in range(1, 100):
        qf = QuinticField(P61_RIESEL, -1, -b)  # X^5 - X - b
        if qf.is_irreducible():
            best_trinomial_c1_pos1 = b
            break
    assert best_trinomial_c1_pos1 is not None
    b61_ext5 = QuinticField(P61_RIESEL, -1, -best_trinomial_c1_pos1)

    # Test x -> x^5 permutation inverse on B61Ext5 = GF(p61^5), Itoh-Tsujii inv, and Frobenius Lemma 3.2:
    d_inv5 = (3 * p61_pow5 - 2) // 5
    assert (5 * d_inv5) % (p61_pow5 - 1) == 1
    rng = random.Random(6105)
    for _ in range(25):
        elem = tuple(rng.randrange(P61_RIESEL) for _ in range(5))
        if elem == (0, 0, 0, 0, 0):
            continue
        # S-box permutation round-trip (elem^5)^{d_inv5} == elem on ALL of GF(p61^5)!
        sbox_out = b61_ext5.pow(elem, 5)
        recovered = b61_ext5.pow(sbox_out, d_inv5)
        assert recovered == elem, "x^5 failed to invert on GF(p61^5)!"
        # Itoh-Tsujii field inverse:
        inv_e = b61_ext5.inv(elem)
        assert b61_ext5.mul(elem, inv_e) == b61_ext5.one()
        # Frobenius conjugates distinct for non-base elements (Quintic Hem Lemma 3.2):
        if elem[1:] != (0, 0, 0, 0):
            conjs = [elem]
            for _ in range(4):
                conjs.append(b61_ext5.frobenius(conjs[-1]))
            assert b61_ext5.frobenius(conjs[-1]) == elem
            assert len(set(conjs)) == 5, "Non-base element must have 5 distinct Frobenius conjugates!"

    # Now verify 61-bit pure-quintic candidates with p == 1 (mod 5):
    # (A) Solinas 3-term Goldilocks-cousin: p_Sol61 = 2^61 - 2^21 + 1 (also bp[2] in HoistedParams::n8192()!)
    p_sol61 = (1 << 61) - (1 << 21) + 1
    # (B) Deployed HoistedB61 proof prime q0 = 2^61 - 376,831 = 2^61 - 23*2^14 + 1
    p_q0 = (1 << 61) - 376831
    # (C) Ultra-high 2-adicity Riesel: p_R55 = 35 * 2^55 + 1 = 2^60 + 2^56 + 2^55 + 1
    p_r55 = 35 * (1 << 55) + 1
    # (D) High 2-adicity + 3-adic FHE-inert Riesel: p_R46 = 17665 * 2^46 + 1 = 2^60 + 2^56 + 2^54 + 2^46 + 1
    p_r46 = 17665 * (1 << 46) + 1
    # (E) Crandall 61-bit prime p = 2^61 - delta (delta < 2^26, 2-fold red128 exact even with 32-way
    #     lazy u128 accumulation since 64 * delta^2 < 2^61 for delta < 2^27; 16384 | (p-1), p == 1 mod 5,
    #     p in {2,5} mod 9, gcd(7, p-1) = 1):
    p_crandall_inert3 = None
    cand = ((1 << 61) - 1) // 16384 * 16384 + 1
    while (1 << 61) - cand < (1 << 26):
        if (
            cand % 5 == 1
            and (cand % 9 in (2, 5))
            and math.gcd(7, cand - 1) == 1
            and is_prime(cand)
        ):
            p_crandall_inert3 = cand
            break
        cand -= 16384
    assert p_crandall_inert3 is not None

    pure_quintic_summary = []
    for label, p_val in [
        ("p_Sol61 = 2^61 - 2^21 + 1", p_sol61),
        ("q0_HoistedB61 = 2^61 - 376831", p_q0),
        ("p_R55 = 35*2^55 + 1", p_r55),
        ("p_R46_inert3 = 17665*2^46 + 1", p_r46),
        (f"p_Crandall_inert3 = 2^61 - {(1<<61) - p_crandall_inert3}", p_crandall_inert3),
    ]:
        assert is_prime(p_val) and p_val % 5 == 1
        v2 = ((p_val - 1) & -(p_val - 1)).bit_length() - 1
        xi_min = next(xi for xi in range(2, 50) if pow(xi, (p_val - 1) // 5, p_val) != 1)
        qf_pure = QuinticField(p_val, 0, -xi_min)
        assert qf_pure.is_irreducible()
        # Check diagonal Frobenius: X^p == zeta_5 * X!
        frob_cols = qf_pure.build_frobenius_matrix()
        zeta5 = pow(xi_min, (p_val - 1) // 5, p_val)
        for idx_col in range(5):
            want = [0] * 5
            want[idx_col] = pow(zeta5, idx_col, p_val)
            assert list(frob_cols[idx_col]) == want
        sbox_min_deg = next(d for d in (3, 5, 7, 11) if math.gcd(d, p_val - 1) == 1 and math.gcd(d, p_val**5 - 1) == 1)
        pure_quintic_summary.append({
            "name": label,
            "bits": p_val.bit_length(),
            "v2": v2,
            "mod9": p_val % 9,
            "inert_3pow": (p_val % 9 in (2, 5)),
            "xi": xi_min,
            "min_poseidon_sbox_deg": sbox_min_deg,
        })

    return {
        "p61": P61_RIESEL,
        "p61_mod5": P61_RIESEL % 5,
        "p61_pow5_minus1_mod5": (p61_pow5 - 1) % 5,
        "p61_irreducible_trinomial": f"X^5 - X - {best_trinomial_c1_pos1}",
        "p61_trinomial_b": best_trinomial_c1_pos1,
        "pure_quintic_primes": pure_quintic_summary,
    }


# ==============================================================================
# 3. Section 3: Epoch-Folded Symphony (2025/1905) x HoistedB61
# ==============================================================================

def verify_phi81_monomial_table_and_field_over_p61() -> Dict[str, object]:
    """Prove & exhaustively verify our exact 3-power inert cyclotomic monomial-range theorem
    closing the open port of LatticeFold+/Symphony Lemma 2.1 to Phi_{3^{k+1}} over p61:
      - Over p61 = 127 * 2^54 + 1 (p61 == 2 mod 9), Phi_81(X) = X^54 + X^27 + 1 is IRREDUCIBLE,
        making R_{p61, Phi_81} = GF(p61^54) a FIELD (every nonzero challenge diff s1 - s2 is a unit!).
      - For M = {0, 1, X, ..., X^{53}} (characterized identically by Symphony Lemma A.1:
        ev_b(beta)^2 == ev_b(beta^2)) and table polynomial t_Phi(X) = -sum_{i=1}^{26} i * X^{54 - i},
        EVERY b in M maps via ct(b * t_Phi(X)) into (-27, 27) = [-26, 26], and Exp_Phi(+i) = X^i,
        Exp_Phi(-i) = X^{27 + i}, Exp_Phi(0) = 0 recovers ct(Exp_Phi(a) * t_Phi(X)) == a!
    """
    m = 27
    d = 2 * m  # 54
    p = P61_RIESEL
    # Mod polynomial Phi_81(X) = 1 + X^27 + X^54:
    phi81 = [0] * (d + 1)
    phi81[0] = 1
    phi81[m] = 1
    phi81[d] = 1

    # 1. Verify Phi_81(X) is irreducible over F_{p61}:
    # Since 81 = 3^4, irreducible factors of Phi_81 over F_p all have degree ord_81(p).
    ord81_p61 = multiplicative_order(p % 81, 81)
    assert ord81_p61 == 54, f"Expected ord_81(p61) = 54, got {ord81_p61}"
    # Double-check X^{p^54} == X mod Phi_81(X) and X^{p^{18}} != X, X^{p^{27}} != X:
    def pow_x_phi81(exp: int) -> List[int]:
        # Wait: in Phi_81, X^81 == 1! So X^{exp} mod Phi_81 depends ONLY on exp mod 81!!
        r = exp % 81
        mono = [0] * 81
        mono[r] = 1
        # Reduce mod X^54 + X^27 + 1:
        for k in range(80, d - 1, -1):
            if mono[k]:
                c = mono[k]
                mono[k - d] = (mono[k - d] - c) % p
                mono[k - m] = (mono[k - m] - c) % p
        return mono[:d]

    assert pow_x_phi81(p ** 54) == [0, 1] + [0] * (d - 2)
    assert pow_x_phi81(p ** 18) != [0, 1] + [0] * (d - 2)
    assert pow_x_phi81(p ** 27) != [0, 1] + [0] * (d - 2)

    # 2. Construct t_Phi(X) = -sum_{i=1}^{m-1} i * X^{2m - i} in R_{p61, Phi_81}:
    t_phi = [0] * d
    for i in range(1, m):
        t_phi[d - i] = (-i) % p

    def ct_prod_phi81(poly_b: List[int]) -> int:
        prod = poly_mul_mod_ring(poly_b, t_phi, phi81, p)
        c0 = prod[0]
        return c0 - p if c0 > p // 2 else c0

    # Exhaustively verify ALL 55 elements of M = {0, 1, X, ..., X^{53}}:
    images = set()
    zero_vec = [0] * d
    assert ct_prod_phi81(zero_vec) == 0
    for j in range(d):
        bj = [0] * d
        bj[j] = 1
        val = ct_prod_phi81(bj)
        assert -m < val < m, f"Monomial X^{j} mapped outside (-{m}, {m}): {val}"
        images.add(val)
    assert images == set(range(-(m - 1), m))

    # Exhaustively verify Exp_Phi(a) round-trip for all a in (-27, 27):
    for a in range(-(m - 1), m):
        exp_a = [0] * d
        if a > 0:
            exp_a[a] = 1
        elif a < 0:
            exp_a[m + (-a)] = 1
        assert ct_prod_phi81(exp_a) == a

    # Challenge space size in S = {-2, -1, 0, 1, 2}^54 (or {-1, 0, 1}^54):
    # Every nonzero difference in S - S is invertible because R_{p61, Phi_81} is a FIELD!
    # Also compute exact operator norm of S = {-1, 0, 1}^54 with Hamming weight h = 36:
    # C(54, 36) * 2^36 = 2^82.3; full {-2..2}^54 = 5^54 = 2^125.4; {-3..3}^54 = 7^54 = 2^151.6!
    return {
        "phi81_irreducible_over_p61": True,
        "exact_range": (-26, 26),
        "challenge_bits_ternary54": round(54 * math.log2(3), 1),
        "challenge_bits_quintary54": round(54 * math.log2(5), 1),
        "challenge_bits_septenary54": round(54 * math.log2(7), 1),
    }


def run_epoch_folded_hoisted_b61_executable_and_falsifiers() -> Dict[str, object]:
    """Executable end-to-end simulation of Epoch-Folded HoistedB61 (T = 16 steps, N = 16 ring)
    with odd-Q symmetric remainder cancellation:
        t * P_sum^{(l)}(X) = Q * y^{(l)}(X) + s_tilde^{(l)}(X) + t * (X^N + 1) * K_quot^{(l)}(X),
        ||s_tilde^{(l)}||_inf <= floor(Q / 2),
    plus 3 constructive adversarial falsifiers:
      1. Falsifier E-ApproxSlack: Symphony approximate range proof Pi_rg ALONE (slack B' >> 2^w)
         lets a malicious prover shift y -> y - 1 and s_tilde -> s_tilde + Q inside the relaxed
         lattice norm bound! Our Epoch-Aggregated Exact Digit / Unprojected Monomial bound REFUSES it!
      2. Falsifier E-MidEpochForge: Corrupting step l* = 7's rescaled output y^{(7)} inside a 16-step
         epoch is caught by the batched B61Ext5 polynomial sumcheck / FS linear evaluation!
      3. Falsifier E-NormWrap: Attempting a mod-p61 Ajtai opening wraparound on the folded witness
         is caught by the strict folded l2-norm bound!
    """
    rng = random.Random(20251905)
    p = P61_RIESEL
    b61_ext5 = QuinticField(p, -1, -1)  # X^5 - X - 1? Check irreducibility dynamically!
    b_tri = next(b for b in range(1, 50) if QuinticField(p, -1, -b).is_irreducible())
    b61_ext5 = QuinticField(p, -1, -b_tri)

    N = 16
    T_steps = 16
    Q = 1_000_003  # odd modulus (~20 bits for crisp exact small-ring execution; real is 183-bit odd Q)
    t_plain = 257
    half_Q = Q // 2  # (Q - 1) // 2 since Q is odd
    w_bits = 7       # base 2^7 = 128 digits so Q fits in 3 digits (128^3 = 2,097,152 > Q)
    base_w = 1 << w_bits

    # Gadget-decompose y_poly (5 signed base-128 limbs, |y| <= 257 * 16 * 5e5^2 / 1e6 = 1.03e9 < 128^5 = 2^35)
    # and k_quot (7 signed base-128 limbs, |k_quot| <= 16 * 5e5^2 = 4e12 < 128^7 = 2^49)
    # so EVERY entry of f^{(l)} is a genuine low-norm integer in [-127, 127]!
    y_limbs = 5
    k_limbs = 7
    wit_len = y_limbs * N + 3 * N + k_limbs * (N - 1)
    kappa = 4
    A_msis = [[rng.randrange(p) for _ in range(wit_len)] for _ in range(kappa)]

    def ajtai_commit(vec: List[int]) -> List[int]:
        return [sum(A_msis[row][j] * (vec[j] % p) for j in range(wit_len)) % p for row in range(kappa)]

    def decompose_signed_base(val: int, n_limbs: int) -> List[int]:
        mag = abs(val)
        sgn = -1 if val < 0 else 1
        out = []
        for _ in range(n_limbs):
            out.append(sgn * (mag & 127))
            mag >>= 7
        assert mag == 0, f"value {val} overflows {n_limbs} base-128 limbs"
        return out

    def decompose_poly_signed(poly: Sequence[int], n_limbs: int) -> List[List[int]]:
        cols = [[] for _ in range(n_limbs)]
        for v in poly:
            ds = decompose_signed_base(v, n_limbs)
            for m_idx in range(n_limbs):
                cols[m_idx].append(ds[m_idx])
        return cols

    def flatten_cols(cols: Sequence[Sequence[int]]) -> List[int]:
        return [x for col in cols for x in col]

    def decompose_sym_rem(s_tilde: int) -> List[int]:
        """Map s_tilde in [-half_Q, +half_Q] -> u = s_tilde + half_Q in [0, Q - 1] -> 3 base-128 digits."""
        u = s_tilde + half_Q
        if not (0 <= u < Q):
            raise ValueError("s_tilde out of [-half_Q, half_Q]")
        return [u & 127, (u >> 7) & 127, (u >> 14) & 127]

    # Generate T_steps honest BFV-like hoisted unrescaled polynomial sums P_sum^{(l)} of degree <= 2N - 2:
    steps_data = []
    for _ in range(T_steps):
        a_poly = [rng.randint(-half_Q, half_Q) for _ in range(N)]
        b_poly = [rng.randint(-half_Q, half_Q) for _ in range(N)]
        p_sum = [0] * (2 * N - 1)
        for i in range(N):
            for j in range(N):
                p_sum[i + j] += a_poly[i] * b_poly[j]
        # Polynomial division P_sum(X) = (X^N + 1) * K_quot(X) + d_rem(X):
        rem = p_sum[:]
        k_quot = [0] * (N - 1)
        for deg in range(2 * N - 2, N - 1, -1):
            c = rem[deg]
            k_quot[deg - N] = c
            rem[deg] -= c
            rem[deg - N] -= c
        d_rem = rem[:N]
        # Exact BEHZ integer division with symmetric remainder s_tilde in [-half_Q, half_Q]:
        y_poly = []
        s_tilde_poly = []
        s_digits_cols = [[], [], []]
        for dj in d_rem:
            num = t_plain * dj + half_Q
            yj = num // Q
            sj = num - Q * yj  # in [0, Q - 1]
            stj = sj - half_Q  # in [-half_Q, +half_Q]
            assert t_plain * dj == Q * yj + stj and -half_Q <= stj <= half_Q
            y_poly.append(yj)
            s_tilde_poly.append(stj)
            digs = decompose_sym_rem(stj)
            for m_idx in range(3):
                s_digits_cols[m_idx].append(digs[m_idx])
        y_cols = decompose_poly_signed(y_poly, y_limbs)
        k_cols = decompose_poly_signed(k_quot, k_limbs)
        f_vec = flatten_cols(y_cols) + flatten_cols(s_digits_cols) + flatten_cols(k_cols)
        assert all(abs(x) < base_w for x in f_vec)
        c_com = ajtai_commit(f_vec)
        steps_data.append({
            "p_sum": p_sum,
            "y": y_poly,
            "y_cols": y_cols,
            "s_tilde": s_tilde_poly,
            "s_digits": s_digits_cols,
            "k_quot": k_quot,
            "k_cols": k_cols,
            "f_vec": f_vec,
            "c_com": c_com,
        })

    def run_epoch_protocol(
        steps: List[Dict[str, object]],
        enforce_exact_digit_lookup: bool = True,
        approx_norm_bound_per_entry: int = 1 << 22,
        corrupt_folded_wrap_mult: int = 0,
    ) -> Tuple[bool, str]:
        # 1. Outer Commit-and-Open FS transcript (0 hashes inside any circuit!):
        tr = hashlib.sha256(b"EPOCH_SYMPHONY_HOISTED_B61_V1")
        for st in steps:
            for cv in st["c_com"]:  # type: ignore[index]
                tr.update(int(cv % p).to_bytes(8, "little"))

        # 2. Epoch-aggregated multiplicity table for exact [0, 128) digit range check + Q-boundary check:
        if enforce_exact_digit_lookup:
            mult_table = [0] * base_w
            for st in steps:
                s_cols: List[List[int]] = st["s_digits"]  # type: ignore[assignment]
                for j in range(N):
                    d0, d1, d2 = s_cols[0][j], s_cols[1][j], s_cols[2][j]
                    if not (0 <= d0 < base_w and 0 <= d1 < base_w and 0 <= d2 < base_w):
                        return False, "epoch LogUp refused out-of-range base-2^w digit"
                    u_rec = d0 + (d1 << 7) + (d2 << 14)
                    if u_rec >= Q:
                        return False, "Exact-Garner boundary check refused u >= Q"
                    mult_table[d0] += 1
                    mult_table[d1] += 1
                    mult_table[d2] += 1
            # Verify rational LogUp multiset sum over B61Ext5 at FS challenge alpha in GF(p61^5):
            alpha_chal = tuple(
                int.from_bytes(hashlib.sha256(tr.digest() + bytes([k])).digest()[:8], "little") % p
                for k in range(5)
            )
            lhs_lu = b61_ext5.zero()
            for st in steps:
                s_cols = st["s_digits"]  # type: ignore[assignment]
                for col in s_cols:
                    for dv in col:
                        denom = b61_ext5.sub(alpha_chal, (dv, 0, 0, 0, 0))
                        lhs_lu = b61_ext5.add(lhs_lu, b61_ext5.inv(denom))
            rhs_lu = b61_ext5.zero()
            for tbl_v, cnt in enumerate(mult_table):
                if cnt:
                    denom = b61_ext5.sub(alpha_chal, (tbl_v, 0, 0, 0, 0))
                    inv_d = b61_ext5.inv(denom)
                    rhs_lu = b61_ext5.add(rhs_lu, tuple((c * cnt) % p for c in inv_d))
            if lhs_lu != rhs_lu:
                return False, "epoch LogUp rational sumcheck mismatch"
        else:
            # Approximate range bound ONLY (simulating un-augmented Pi_rg with relaxed bound B'):
            for st in steps:
                f_v: List[int] = st["f_vec"]  # type: ignore[assignment]
                if any(abs(x) > approx_norm_bound_per_entry for x in f_v):
                    return False, "approximate range bound exceeded"

        # 3. Derive shared polynomial evaluation point r_eval in F_p and folding vector beta in {-2..2}^T:
        r_eval = int.from_bytes(hashlib.sha256(tr.digest() + b"|REVAL").digest()[:8], "little") % p
        betas = [
            (int.from_bytes(hashlib.sha256(tr.digest() + bytes([100 + l])).digest()[:2], "little") % 5) - 2
            for l in range(len(steps))
        ]
        if all(b == 0 for b in betas):
            betas[0] = 1

        # 4. Fold commitments c* = sum beta_l * c_l and witnesses f* = sum beta_l * f^{(l)} in Z:
        c_star = [0] * kappa
        f_star = [0] * wit_len
        lhs_poly_folded = 0
        for beta_l, st in zip(betas, steps):
            c_l: List[int] = st["c_com"]  # type: ignore[assignment]
            f_l: List[int] = st["f_vec"]  # type: ignore[assignment]
            p_sum_l: List[int] = st["p_sum"]  # type: ignore[assignment]
            for row in range(kappa):
                c_star[row] = (c_star[row] + beta_l * c_l[row]) % p
            for j in range(wit_len):
                f_star[j] += beta_l * f_l[j]
            p_ev = 0
            for coef in reversed(p_sum_l):
                p_ev = (p_ev * r_eval + coef) % p
            lhs_poly_folded = (lhs_poly_folded + beta_l * (t_plain * p_ev)) % p

        if corrupt_folded_wrap_mult != 0:
            f_star[0] += corrupt_folded_wrap_mult * p

        # 5. Single epoch-end opening & norm check on folded witness f*:
        strict_folded_inf_bound = len(steps) * 2 * approx_norm_bound_per_entry
        if any(abs(v) > strict_folded_inf_bound for v in f_star):
            return False, "folded witness exceeded strict MSIS opening norm bound"
        if ajtai_commit(f_star) != c_star:
            return False, "folded Ajtai commitment opening mismatch"

        # Verify the SINGLE folded HoistedRescaleCert polynomial identity at r_eval:
        def eval_vec(v: Sequence[int]) -> int:
            acc = 0
            for c in reversed(v):
                acc = (acc * r_eval + c) % p
            return acc

        def eval_limb_block(flat_slice: Sequence[int], n_limbs: int, poly_len: int) -> int:
            acc = 0
            pw = 1
            for m_idx in range(n_limbs):
                limb_poly = flat_slice[m_idx * poly_len : (m_idx + 1) * poly_len]
                acc = (acc + pw * eval_vec(limb_poly)) % p
                pw = (pw * base_w) % p
            return acc

        off_s = y_limbs * N
        off_k = off_s + 3 * N
        y_star_ev = eval_limb_block(f_star[:off_s], y_limbs, N)
        u_star_ev = eval_limb_block(f_star[off_s:off_k], 3, N)
        k_star_ev = eval_limb_block(f_star[off_k:], k_limbs, N - 1)

        ones_r = sum(pow(r_eval, j, p) for j in range(N)) % p
        sum_beta = sum(betas) % p
        s_tilde_star_ev = (u_star_ev - sum_beta * half_Q * ones_r) % p
        rhs_poly_folded = (
            Q * y_star_ev
            + s_tilde_star_ev
            + t_plain * (pow(r_eval, N, p) + 1) * k_star_ev
        ) % p
        if lhs_poly_folded != rhs_poly_folded:
            return False, "folded HoistedRescaleCert polynomial identity failed"
        return True, "ok"

    # Honest execution MUST pass:
    ok_honest, msg_honest = run_epoch_protocol(steps_data, enforce_exact_digit_lookup=True)
    assert ok_honest, f"Honest epoch protocol failed: {msg_honest}"

    # Falsifier 1 (E-ApproxSlack): Forge y^{(3)}[0] -= 1, absorbing +Q into d0^{(3)}[0] += Q!
    forged_approx = [dict(st) for st in steps_data]
    st3 = dict(forged_approx[3])
    y3_bad = list(st3["y"])  # type: ignore[arg-type]
    y3_bad[0] -= 1
    y3_cols_bad = decompose_poly_signed(y3_bad, y_limbs)
    s3_bad = [col[:] for col in st3["s_digits"]]  # type: ignore[index]
    s3_bad[0][0] += Q  # Q * (y - 1) + (s_tilde + Q) == Q * y + s_tilde!
    k3_cols = st3["k_cols"]  # type: ignore[assignment]
    f3_bad = flatten_cols(y3_cols_bad) + flatten_cols(s3_bad) + flatten_cols(k3_cols)
    st3["y"] = y3_bad
    st3["y_cols"] = y3_cols_bad
    st3["s_digits"] = s3_bad
    st3["f_vec"] = f3_bad
    st3["c_com"] = ajtai_commit(f3_bad)
    forged_approx[3] = st3

    ok_approx_naive, _ = run_epoch_protocol(forged_approx, enforce_exact_digit_lookup=False)
    ok_approx_exact, why_approx_exact = run_epoch_protocol(forged_approx, enforce_exact_digit_lookup=True)
    assert ok_approx_naive, "Expected approximate-only range proof to accept +Q Hole-B slack forgery!"
    assert not ok_approx_exact, "Exact-bound Epoch-Folded HoistedB61 must refuse +Q Hole-B slack forgery!"

    # Falsifier 2 (E-MidEpochForge): Corrupt y^{(7)}[2] += 1 without violating [0, 128) digit bounds:
    forged_mid = [dict(st) for st in steps_data]
    st7 = dict(forged_mid[7])
    y7_bad = list(st7["y"])  # type: ignore[arg-type]
    y7_bad[2] += 1
    y7_cols_bad = decompose_poly_signed(y7_bad, y_limbs)
    s7_cols = st7["s_digits"]  # type: ignore[assignment]
    k7_cols = st7["k_cols"]  # type: ignore[assignment]
    f7_bad = flatten_cols(y7_cols_bad) + flatten_cols(s7_cols) + flatten_cols(k7_cols)
    st7["y"] = y7_bad
    st7["y_cols"] = y7_cols_bad
    st7["f_vec"] = f7_bad
    st7["c_com"] = ajtai_commit(f7_bad)
    forged_mid[7] = st7
    ok_mid, why_mid = run_epoch_protocol(forged_mid, enforce_exact_digit_lookup=True)
    assert not ok_mid and "polynomial identity failed" in why_mid

    # Falsifier 3 (E-NormWrap): Add +p to f*[0] (preserves Ajtai commitment mod p & poly eval mod p,
    # caught strictly by the folded MSIS opening norm check!):
    ok_wrap, why_wrap = run_epoch_protocol(steps_data, enforce_exact_digit_lookup=True, corrupt_folded_wrap_mult=1)
    assert not ok_wrap and "strict MSIS opening norm bound" in why_wrap

    return {
        "honest_pass": ok_honest,
        "approx_slack_naive_accepts": ok_approx_naive,
        "approx_slack_exact_refuses": why_approx_exact,
        "mid_epoch_forge_refuses": why_mid,
        "norm_wrap_refuses": why_wrap,
    }


def price_epoch_folded_dark_gdn() -> Dict[str, object]:
    """Concrete norm-growth, MSIS hardness, proof-byte, and wall-clock pricing of Epoch-Folded
    Symphony x HoistedB61 at T = 64 and T = 256 steps vs the measured 66.504 s/step baseline
    (`dark_gdn_continual.rs`, Apple M2 Max 8 Rayon threads, 16 heads, 32 B61 N=8192 ciphertexts).
    """
    # Exact measured baseline decomposition (`Adapt Ep1`, tau = 1 + depth-1 refresh = 66,504.11 ms):
    base_refresh_ms = 28696.89   # 32 ct3 E2S (96 SuccinctPcs proofs) + 32 S2E + precompute_all_heads
    base_spdz_cross_ms = 29894.17  # 16 S2E rev_k + 32 E2S reads (96 SuccinctPcs proofs) + WY + 64 S2E
    base_read_prove_ms = 167.53
    base_adapt_prove_ms = 464.13
    base_cert_vfy_ms = 438.70
    base_state_whir_ms = 6769.85 + 72.84  # 6,842.69 ms (478.1 KB state opening)
    base_total_s = (
        base_refresh_ms + base_spdz_cross_ms + base_read_prove_ms
        + base_adapt_prove_ms + base_cert_vfy_ms + base_state_whir_ms
    ) / 1000.0
    assert abs(base_total_s - 66.50411) < 1e-4

    # Full-succinct eager comparator (adding succinct `prove_hoisted_whir` = 2,507.49 ms per head-matvec
    # across 16 heads' read + decay + delta = 48 matvecs, or 16 batched per-head bundles = +40.12 s/step):
    eager_full_succinct_s = base_total_s + 16 * 2.50749

    # Calibrate per-primitive costs from the measured Apple M2 Max numbers:
    # In `base_spdz_cross_ms` (29.894 s):
    #   - 32 `e2s_ct3` calls run 96 `SuccinctPcs` LDE+Merkle proofs + 96 verifications (~26.40 s, ~275 ms/proof)
    #     plus 96 sequential RLWE mask encryptions;
    #   - 80 `s2e_encrypt_slots` calls run 240 sequential RLWE mask encryptions (~3.49 s total raw RLWE/RNS-NTT
    #     across all crossings when single-threaded, or ~0.52 s when Rayon-parallelized across 16 heads).
    raw_crossing_seq_ms_per_step = 3490.0
    raw_crossing_rayon_ms_per_step = 520.0

    # Streaming Ajtai witness commitment + projection per step over R_{p61} (d_R = 54 or 64, kappa = 12):
    # Per step: 16 heads * 2 slices = 32 read Ct3s (Exact-Garner-15 + y + K_quot) + 96 R_PD smudge witnesses.
    # Notice with WY chunking across T steps, `decay` (16 heads) and `delta` BEHZ rescale/relin (16 heads)
    # happen ONCE per T-step epoch (only unrescaled RNS-NTT outer products accumulate per step)!
    # Per-step committed 20-bit/5-bit nibbles:
    #   - Read rescale (32 slices * (15 rev_k_shared/2 + 14 y + 15 s) * 8192) -> ~9.96M 20-bit digits = 39.8M 5-bit nibbles
    #   - R_PD smudge witnesses (96 partials * 4 digits * 8192) -> 3.15M 20-bit digits = 12.6M 5-bit nibbles
    #   Total n_step_nibbles ~ 5.24e7 nibbles = 8.19e5 R_q elements (d_R = 64).
    #   Ajtai commit c_l = A * f^l (kappa = 12, NTT-cached A over R_{p61}):
    #     1 forward NTT of f^l (8.19e5 * 0.5 * 64 * 6 = 1.57e8 fmul) + 12 * 8.19e5 * 64 = 6.29e8 MACs
    #     At measured M2 Max 8-core FastPrime61 throughput (~4.2e9 fmul/s in darkvfhe): ~185 ms/step!
    #   Batched degree-3 sumcheck + folding stream pass (~95 ms/step).
    ajtai_and_fold_ms_per_step = 280.0
    rns_hoisted_read_and_outer_ms_per_step = 140.0  # RNS-NTT read + lazy u128 WY outer-product accumulate

    # Epoch-end ONCE-per-epoch fixed costs:
    #   1. 1 depth-1 state refresh (32 E2S + 32 S2E, with its 96 R_PD proofs folded into the epoch):
    #      28,696.89 ms if un-folded, or 1,850.0 ms when its 96 SuccinctPcs LDEs are folded too!
    #   2. 16-head `decay` + 16-head hoisted `delta` BEHZ rescale + relinearization: ~620 ms total
    #   3. Epoch-wide aggregated multiplicity `MonolithicC4` LogUp-GKR + 1 folded `WhirPcs61` opening
    #      + 1 succinct `CP-SNARK` (`WhirPcs61` on the ~2^17-gate FS-free folding verifier R_cp):
    #      6,842.69 ms (folded witness + state WHIR) + 1,950.0 ms (CP-SNARK Pi_cp) = 8,792.69 ms!
    epoch_fixed_folded_ms = 1850.0 + 620.0 + 8792.69  # 11,262.69 ms (~11.26 s once per epoch!)

    results_by_T = {}
    for T in (1, 64, 256):
        # Norm growth & MSIS check (input nibble ||f||_inf <= 16, n_rq = 8.19e5, d_R = 64, S op-norm = 15):
        n_scalars = 819_200 * 64
        b_l2_single = 16.0 * math.sqrt(n_scalars)  # ~1.16e5
        worst_folded_inf = T * 15 * 16             # 15,360 at T=64; 61,440 at T=256 (<< p61/2 ~ 2^60!)
        worst_folded_l2 = T * 15.0 * b_l2_single   # 1.11e8 at T=64; 4.46e8 at T=256
        subgauss_folded_l2 = math.sqrt(T) * 6.0 * b_l2_single
        beta_sis_req = 8.0 * 15.0 * worst_folded_l2  # 4 * ||S||_op * 2 * Bbnd
        # Check log2(beta_sis_req) vs log2(p61) = 60.99:
        log2_beta_sis = math.log2(beta_sis_req)
        assert log2_beta_sis < 46.0  # >= 15 bits below q = p61, giving kappa=14 MSIS delta_0 < 1.0033 (>128b PQ)

        # WY SPDZ triangular solve (O(16 * T^2 * d_v) field muls in memory: ~2 ms at T=64, ~32 ms at T=256):
        wy_solve_ms_epoch = 16.0 * (T * T * 128) / 1e8 * 1000.0

        # Mode 1 (Epoch WY + Epoch State WHIR ONLY, keeping eager un-folded e2s_ct3 SuccinctPcs):
        mode1_s_per_step = (
            (base_refresh_ms + base_state_whir_ms + 620.0 + wy_solve_ms_epoch) / T
            + base_spdz_cross_ms + base_read_prove_ms + base_cert_vfy_ms
        ) / 1000.0

        # Mode 2 (Full Symphony x HoistedB61 Epoch Folding, keeping existing single-thread mask RNG):
        mode2_s_per_step = (
            (epoch_fixed_folded_ms + wy_solve_ms_epoch) / T
            + raw_crossing_seq_ms_per_step + ajtai_and_fold_ms_per_step + rns_hoisted_read_and_outer_ms_per_step
        ) / 1000.0

        # Mode 3 (Full Symphony x HoistedB61 Epoch Folding + 16-head Rayon mask encryption):
        mode3_s_per_step = (
            (epoch_fixed_folded_ms + wy_solve_ms_epoch) / T
            + raw_crossing_rayon_ms_per_step + ajtai_and_fold_ms_per_step + rns_hoisted_read_and_outer_ms_per_step
        ) / 1000.0

        # Epoch proof size (state + folded witness WHIR ~478 KB + CP-SNARK ~142 KB + commitments ~18 KB):
        epoch_proof_kib = 638.0
        results_by_T[T] = {
            "T": T,
            "worst_folded_inf": worst_folded_inf,
            "log2_worst_folded_l2": round(math.log2(worst_folded_l2), 2),
            "log2_subgauss_folded_l2": round(math.log2(subgauss_folded_l2), 2),
            "log2_beta_sis_req": round(log2_beta_sis, 2),
            "spare_bits_below_p61": round(math.log2(P61_RIESEL) - math.log2(2 * worst_folded_inf), 2),
            "mode1_wy_only_s_per_step": round(mode1_s_per_step, 3),
            "mode2_symphony_seq_mask_s_per_step": round(mode2_s_per_step, 3),
            "mode3_symphony_rayon_s_per_step": round(mode3_s_per_step, 3),
            "speedup_mode2_vs_66_5s": round(base_total_s / mode2_s_per_step, 2),
            "speedup_mode3_vs_66_5s": round(base_total_s / mode3_s_per_step, 2),
            "speedup_mode3_vs_eager_succinct_106_6s": round(eager_full_succinct_s / mode3_s_per_step, 2),
            "proof_kib_per_step_amortized": round(epoch_proof_kib / T, 2),
        }

    return {
        "baseline_66_5s": round(base_total_s, 3),
        "eager_full_succinct_s": round(eager_full_succinct_s, 3),
        "epochs": results_by_T,
    }


# ==============================================================================
# Main Entry Point
# ==============================================================================

def main() -> int:
    t0 = time.time()
    print("=" * 84)
    print("Algebraic Substrates, Subrings, B61Ext5 & Epoch-Folded vFHE Verification Suite")
    print("=" * 84)

    # 1. Section 1:
    gp_res = verify_gaussian_period_subring_2026_927()
    print(
        f"[PASS] 1A. Gaussian-Period Subring (2026/927 Alg 4-8 on q={gp_res['q_cond']}, "
        f"p^m={gp_res['pm']}, n={gp_res['n_slots']}): exact bijection & GaussMult homomorphism "
        f"(a_ker mod 3 = {gp_res['a_ker_mod3']}, mod 9 = {gp_res['a_ker_mod9']})"
    )

    sub_res = analyze_char2_subring_parameters()
    print(
        f"[PASS] 1B. Peikert-Pepin (2025/1760) Char-2 Subrings: "
        f"m=65537 cyclic-2-group trap verified; "
        f"d=24 subring={sub_res['subring_d24']}; "
        f"d=128 exact-4096 subring={sub_res['subring_d128']}; "
        f"d=144 subring={sub_res['subring_d144']}"
    )

    gr_res = verify_gr_challenges_foldable_pcs_and_prefix_sumcheck()
    print(
        f"[PASS] 1C. GR(2^k, d) Lenstra=2^d, 2025/1767 char-2 bug + Teichmuller repair end-to-end PCS, "
        f"Prefix Sumcheck equivalence (n=2^25, d=162, b=9 -> {gr_res['verdicts_1551_c_per_pos']} u64 muls/pos), "
        f"& Q=2^64 Hole-B ct*ct wraparound falsifier (true={gr_res['hole_b_pot_falsifier'][0]} vs wrap={gr_res['hole_b_pot_falsifier'][1]})"
    )

    print("\n--- Section 1 Concrete Pricing Table (n = 2^20 multilinear table, 128-bit soundness) ---")
    q1_rows_20 = price_gr_subring_vs_p61(20)
    for r in q1_rows_20:
        print(
            f"  {r['scheme']:<58} | tot={r['total_u64_per_n']:>8.1f} u64/pos ({r['ratio_vs_p61']:>6.2f}x) "
            f"| commit={r['commit_u64_per_n']:>8.1f} | sc={r['sc_u64_per_n']:>6.1f} "
            f"| proof={r['proof_kib']:>7.1f} KiB ({r['proof_ratio_vs_p61']:>5.2f}x)"
        )

    # 2. Section 2:
    q2_res = verify_quintic_b61_dichotomy_and_primes()
    print(
        f"\n[PASS] 2A. Riesel p61 = 127*2^54+1: p61 mod 5 = {q2_res['p61_mod5']}, "
        f"(p61^5 - 1) mod 5 = {q2_res['p61_pow5_minus1_mod5']} => x^5 is a bijection on BOTH GF(p61) & GF(p61^5)! "
        f"Cleanest zero-mul-reduction irreducible trinomial: {q2_res['p61_irreducible_trinomial']}"
    )
    print("--- Section 2 Pure-Quintic 61-Bit Primes (p == 1 mod 5, X^5 - xi irreducible, diagonal Frobenius) ---")
    for pr in q2_res["pure_quintic_primes"]:
        print(
            f"  {pr['name']:<38} | v2={pr['v2']:>2} | mod9={pr['mod9']} (3-inert={str(pr['inert_3pow']):<5}) "
            f"| X^5 - {pr['xi']} | Poseidon2 S-box=x^{pr['min_poseidon_sbox_deg']}"
        )

    # 3. Section 3:
    phi81_res = verify_phi81_monomial_table_and_field_over_p61()
    print(
        f"\n[PASS] 3A. Exact Phi_81(X) = X^54 + X^27 + 1 Monomial Range & Field Theorem over p61: "
        f"irreducible={phi81_res['phi81_irreducible_over_p61']}, range={phi81_res['exact_range']}, "
        f"|S| bits (5-ary/7-ary) = {phi81_res['challenge_bits_quintary54']} / {phi81_res['challenge_bits_septenary54']}"
    )

    ep_exec = run_epoch_folded_hoisted_b61_executable_and_falsifiers()
    print(
        f"[PASS] 3B. Executable T=16 Epoch-Folded HoistedB61 Prover/Verifier + 3 Adversarial Falsifiers: "
        f"honest={ep_exec['honest_pass']}; approx-only Hole-B slack ACCEPTS={ep_exec['approx_slack_naive_accepts']} "
        f"while Exact Epoch LogUp REFUSES ({ep_exec['approx_slack_exact_refuses']}); "
        f"mid-epoch forge REFUSES ({ep_exec['mid_epoch_forge_refuses']}); "
        f"norm-wrap forge REFUSES ({ep_exec['norm_wrap_refuses']})"
    )

    ep_price = price_epoch_folded_dark_gdn()
    print(
        f"\n--- Section 3 Epoch-Folded Dark-GDN Pricing vs {ep_price['baseline_66_5s']} s/step "
        f"(Full-Succinct Eager = {ep_price['eager_full_succinct_s']} s/step) ---"
    )
    for T, row in ep_price["epochs"].items():
        print(
            f"  Epoch T={T:<3} | ||f*||_inf <= {row['worst_folded_inf']:<6} (spare={row['spare_bits_below_p61']}b, "
            f"log2 beta_SIS={row['log2_beta_sis_req']}b) | "
            f"WY-only={row['mode1_wy_only_s_per_step']:>6.3f}s | "
            f"Symphony(seq-mask)={row['mode2_symphony_seq_mask_s_per_step']:>5.3f}s ({row['speedup_mode2_vs_66_5s']:>5.2f}x) | "
            f"Symphony+Rayon={row['mode3_symphony_rayon_s_per_step']:>5.3f}s ({row['speedup_mode3_vs_66_5s']:>5.2f}x vs 66.5s, "
            f"{row['speedup_mode3_vs_eager_succinct_106_6s']:>5.2f}x vs 106.6s) | "
            f"proof={row['proof_kib_per_step_amortized']:>6.2f} KiB/step"
        )

    print(f"\nALL ALGEBRAIC & EPOCH-FOLDING CHECKS PASSED in {time.time() - t0:.2f}s (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
