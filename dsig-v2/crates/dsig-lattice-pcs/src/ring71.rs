//! `R = Z_{p61}[X] / Phi_71(X)`, `Phi_71 = 1 + X + ... + X^70`: a cyclotomic ring of degree 70
//! that is a field modulo `p61`.
//!
//! `p61` has multiplicative order 70 modulo 71, so `Phi_71` is irreducible over `F_{p61}` and
//! `R_q = F_{p61^70}`. Every nonzero element is invertible, so a polynomial identity of degree `d`
//! over `R_q` checked at one challenge drawn from a set `C` of distinct elements errs with
//! probability at most `d / |C|`, with no assumption on how the challenge distributes over NTT
//! slots (there is one slot). This is the ring of every OuterLab71 commitment and opening; the
//! earlier split ring `X^64 + 1` (64 linear slots) survives only as test code (`ring64.rs`).
//!
//! **Representation.** [`Ring71Coeff`] is the power basis `c_0 + c_1 X + ... + c_69 X^69`.
//! Products are computed modulo `X^71 - 1` (a cyclic convolution) and then reduced by
//! `X^70 = -(1 + X + ... + X^69)`: `c_i = h_i - h_70`. In this basis
//! `||a b||_inf <= 2 ||a||_1 ||b||_inf` (expansion factor 2).
//!
//! **Arithmetic.** A sum of products of reduced elements has degree at most 138. It is exact on
//! any evaluation domain whose vanishing polynomial has degree at least 139; `p61 - 1 = 2^54 127`,
//! so the smallest two-adic one is the 144-slot CRT domain of `(X^128 - 1)(X^16 - C)`
//! ([`CRT71_LEN`], [`crt_forward`], [`crt_reduce`]). [`Ring71Ntt`] is the evaluation of a reduced
//! element there; [`Ring71Acc`] is the evaluation of a sum of products, reduced once by
//! [`Ring71Acc::reduce`]. Matrix-vector products therefore cost 144 pointwise multiply-accumulates
//! per entry and one reduction per output. That the circuit is the product of the field for all
//! inputs is `Dsig.Crypto.Ring71Crt.crt71_mul`, checked by the kernel on the data of
//! `lean/Dsig/Crypto/Ring71CrtData.lean`, which `tests::crt_certificate_is_the_lean_data` pins
//! to these two maps.
//!
//! Zero-allocator throughout: every table is a compile-time constant and every buffer a fixed
//! array; only [`Ring71Coeff::inverse`] (extended Euclid) and [`decompose_balanced71`] need `alloc`.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::transcript::WordChannel;

/// Degree of `Phi_71`: coefficients per ring element.
pub const DEG71: usize = 70;
/// `71`: the cyclotomic index.
pub const IDX71: usize = 71;
/// Slots of the evaluation domain: [`CRT71_LEN`].
pub const NTT71_LEN: usize = CRT71_LEN;
/// Bitpacked wire width: `70 * 61 = 4270` bits, 534 bytes (the two top bits are zero).
pub const RING71_WIRE_BYTES: usize = 534;
/// `(p61 - 1) / 2`.
const HALF_P: u64 = (P - 1) / 2;

/// Centered representative in `(-p61/2, p61/2]`.
#[inline(always)]
pub const fn centered_fp(x: Fp) -> i64 {
    let v = x.value();
    if v <= HALF_P { v as i64 } else { -((P - v) as i64) }
}

/// Residue of any `i64`.
#[inline(always)]
pub const fn fp_from_signed(x: i64) -> Fp {
    let m = Fp::new(x.unsigned_abs());
    if x >= 0 { m } else { Fp::ZERO.sub_c(m) }
}

/// Residue of `x` with `|x| < p61`: no modular reduction needed.
#[inline(always)]
pub fn fp_from_small(x: i64) -> Fp {
    let m = x.unsigned_abs();
    debug_assert!(m < P);
    Fp::from_canonical(if x >= 0 { m } else { P - m }).expect("|x| < p")
}

/// Valid digit widths are 2 through 62. A one-bit radix cannot carry
/// negative inputs to zero, and the positive radix must fit an i64.
/// One balanced base-`2^bits` digit: `(d, (cur - d) >> bits)` with `d in (-2^(bits-1), 2^(bits-1)]`.
#[inline(always)]
pub const fn digit_pow2(cur: i64, bits: u32) -> (i64, i64) {
    assert!(bits >= 2 && bits <= 62, "balanced digit width must be 2..=62");
    let base = 1i64 << bits;
    let mut rem = cur & (base - 1);
    if rem > (base >> 1) {
        rem -= base;
    }
    (rem, (cur >> bits) + (rem < 0) as i64)
}

/// Requires `2 <= bits <= 62`, as in [`digit_pow2`].
/// Fewest balanced base-`2^bits` digits covering every centered `Fp61` residue in `[-(p-1)/2, (p-1)/2]`,
/// together with the exact worst-case squared sum of a single coefficient's digits.
pub const fn exact_decomp_params(bits: u32) -> (usize, u128) {
    assert!(bits >= 2 && bits <= 62, "balanced digit width must be 2..=62");
    let half_p = HALF_P as u128;
    let base = 1u128 << bits;
    let digit_max = (base >> 1) - 1;
    let mut d = 1usize;
    // Evaluate the geometric series incrementally. The closed-form numerator
    // can exceed u128 even when the coverage itself fits (e.g. bits = 60).
    let mut coverage = digit_max;
    while coverage < half_p {
        coverage = coverage * base + digit_max;
        d += 1;
    }
    let half = 1u128 << (bits - 1);
    let low_sq = (d as u128 - 1) * half * half;
    let shift = 1u128 << (bits as usize * (d - 1));
    let rem_max = half_p.div_ceil(shift);
    let top = if rem_max < half { rem_max } else { half };
    (d, low_sq + top * top)
}

/// Decompose a `Ring71Coeff` into `out.len()` balanced base-`2^bits` digits.
pub fn decompose_balanced71_into(elem: &Ring71Coeff, bits: u32, out: &mut [Ring71Coeff]) {
    assert!((2..=62).contains(&bits), "balanced digit width must be 2..=62");
    let limbs = out.len();
    for slot in out.iter_mut() {
        *slot = Ring71Coeff::ZERO;
    }
    for (k, &v) in elem.0.iter().enumerate() {
        let mut cur = centered_fp(v);
        for d in out.iter_mut() {
            let (dig, next) = digit_pow2(cur, bits);
            d.0[k] = fp_from_small(dig);
            cur = next;
        }
        debug_assert_eq!(cur, 0, "coefficient exceeds {limbs} digits of base 2^{bits}");
    }
}

/// Decompose a `Ring71Coeff` into `limbs` balanced base-`2^bits` digits.
#[cfg(feature = "alloc")]
pub fn decompose_balanced71(elem: &Ring71Coeff, bits: u32, limbs: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; limbs];
    decompose_balanced71_into(elem, bits, &mut out);
    out
}

/// Power-basis element of `Z_{p61}[X] / Phi_71(X)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Coeff(pub [Fp; DEG71]);

/// Evaluation of a reduced element (degree at most 69) on the CRT domain ([`crt_forward`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Ntt(pub [Fp; NTT71_LEN]);

/// Evaluation of a sum of products of reduced elements (degree at most 138), not yet reduced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Acc(pub [Fp; NTT71_LEN]);

pub const TWO_P: u64 = P << 1;

#[inline(always)]
pub const fn shoup_precomp(w: u64) -> u64 {
    (((w as u128) << 64) / (P as u128)) as u64
}

/// Exact high half of a 64×64 product. On SBPFv3 a u128 product
/// otherwise calls __multi3 and spills both halves at every butterfly.
/// With B=2^32 each inner sum is at most (B-1)^2+B-1 < B^2.
/// The outer sum is floor(x*y / B^2), so also fits a u64.
#[cfg(any(target_os = "solana", test))]
#[inline(always)]
pub(crate) const fn mul_high_limbs(x: u64, y: u64) -> u64 {
    let (a, b) = (x >> 32, x as u32 as u64);
    let (c, d) = (y >> 32, y as u32 as u64);
    let t = a * d + ((b * d) >> 32);
    let u = b * c + t as u32 as u64;
    a * c + (t >> 32) + (u >> 32)
}

/// Lazy Shoup product `x * w mod P` in `[0, 2 * P)` for any `x < 4 * P < 2^63` and `w < P`.
#[inline(always)]
pub const fn shoup_mul_lazy(x: u64, w: u64, w_shoup: u64) -> u64 {
    #[cfg(target_os = "solana")]
    let q = mul_high_limbs(x, w_shoup);
    #[cfg(not(target_os = "solana"))]
    let q = ((x as u128 * w_shoup as u128) >> 64) as u64;
    x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(P))
}

/// Canonical Shoup product `x * w mod P` in `[0, P)` for any `x < 4 * P < 2^63` and `w < P`.
#[inline(always)]
pub const fn shoup_mul_exact(x: u64, w: u64, w_shoup: u64) -> u64 {
    let r = shoup_mul_lazy(x, w, w_shoup);
    if r >= P { r - P } else { r }
}

struct Tables {
    /// Twiddles of stage `s` (butterfly span `2^(s+1)`): `w_{2^(s+1)}^j`, `j < 2^s`.
    stages: [[u64; 64]; 7],
    stages_shoup: [[u64; 64]; 7],
    /// The same for the inverse transform.
    inv_stages: [[u64; 64]; 7],
    inv_stages_shoup: [[u64; 64]; 7],
    bitrev128: [u8; CRT71_LO],
    bitrev16: [u8; CRT71_HI],
}

/// Stage twiddles and their Shoup precomputations, forward (`inverse = false`) or inverse.
const fn make_stages(inverse: bool) -> ([[u64; 64]; 7], [[u64; 64]; 7]) {
    let mut out = [[1u64; 64]; 7];
    let mut shoup = [[shoup_precomp(1); 64]; 7];
    let mut s = 0;
    while s < 7 {
        let w = Fp::two_adic_generator(s + 1);
        let w = if inverse { w.inverse() } else { w };
        let mut cur = Fp::ONE;
        let mut j = 0;
        while j < (1usize << s) {
            let v = cur.value();
            out[s][j] = v;
            shoup[s][j] = shoup_precomp(v);
            cur = cur.mul_c(w);
            j += 1;
        }
        s += 1;
    }
    (out, shoup)
}

const STAGES: ([[u64; 64]; 7], [[u64; 64]; 7]) = make_stages(false);
const INV_STAGES: ([[u64; 64]; 7], [[u64; 64]; 7]) = make_stages(true);

const BITREV128: [u8; CRT71_LO] = {
    let mut t = [0u8; CRT71_LO];
    let mut i = 0;
    while i < CRT71_LO {
        t[i] = (i.reverse_bits() >> (usize::BITS - 7)) as u8;
        i += 1;
    }
    t
};

const BITREV16: [u8; CRT71_HI] = {
    let mut t = [0u8; CRT71_HI];
    let mut i = 0;
    while i < CRT71_HI {
        t[i] = (i.reverse_bits() >> (usize::BITS - 4)) as u8;
        i += 1;
    }
    t
};

/// The NTT tables, computed at compile time.
const TABLES: Tables = Tables {
    stages: STAGES.0,
    stages_shoup: STAGES.1,
    inv_stages: INV_STAGES.0,
    inv_stages_shoup: INV_STAGES.1,
    bitrev128: BITREV128,
    bitrev16: BITREV16,
};

impl Ring71Coeff {
    pub const ZERO: Self = Self([Fp::ZERO; DEG71]);

    pub fn one() -> Self {
        let mut c = [Fp::ZERO; DEG71];
        c[0] = Fp::ONE;
        Self(c)
    }

    pub fn from_signed(coeffs: &[i64; DEG71]) -> Self {
        Self(coeffs.map(fp_from_signed))
    }

    /// Coefficients lifted to `(-p/2, p/2]`.
    pub fn centered(&self) -> [i64; DEG71] {
        self.0.map(centered_fp)
    }

    pub fn norm_inf(&self) -> u64 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs()).max().unwrap_or(0)
    }

    pub fn norm_l1(&self) -> u128 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs() as u128).sum()
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }

    pub fn to_ntt(&self) -> Ring71Ntt {
        Ring71Ntt(crt_forward(&self.0))
    }

    /// The product, by schoolbook convolution modulo `X^71 - 1` and reduction by `Phi_71`.
    /// Reference for the evaluation path.
    pub fn mul_schoolbook(&self, rhs: &Self) -> Self {
        let mut h = [Fp::ZERO; IDX71];
        for i in 0..DEG71 {
            for j in 0..DEG71 {
                h[(i + j) % IDX71] += self.0[i] * rhs.0[j];
            }
        }
        reduce_cyclic(&h)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        self.to_ntt().mul(&rhs.to_ntt()).reduce()
    }

    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&c| c == Fp::ZERO)
    }

    /// The inverse in the field `F_{p61}[X] / Phi_71`, by the extended Euclidean algorithm over
    /// `F_{p61}[X]`; `None` for zero.
    #[cfg(feature = "alloc")]
    pub fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        // Invariant: s_i * a = r_i (mod Phi_71). Start from (r0, s0) = (Phi_71, 0), (r1, s1) = (a, 1).
        let mut r0: Vec<Fp> = vec![Fp::ONE; IDX71];
        let mut r1: Vec<Fp> = trim(self.0.to_vec());
        let mut s0: Vec<Fp> = Vec::new();
        let mut s1: Vec<Fp> = vec![Fp::ONE];
        while !r1.is_empty() {
            let (q, r) = poly_divmod(&r0, &r1);
            let s2 = poly_sub(&s0, &poly_mul(&q, &s1));
            r0 = core::mem::replace(&mut r1, r);
            s0 = core::mem::replace(&mut s1, s2);
        }
        // `r0` is a nonzero constant because `Phi_71` is irreducible and `a != 0`.
        if r0.len() != 1 {
            return None;
        }
        let c = r0[0].inverse();
        let mut h = [Fp::ZERO; IDX71];
        // Reduce `s0 * c` modulo `X^71 - 1`, then by `Phi_71`.
        for (i, &v) in s0.iter().enumerate() {
            h[i % IDX71] += v * c;
        }
        Some(reduce_cyclic(&h))
    }

    /// 61-bit little-endian packing of the 70 coefficients.
    pub fn to_wire_bytes(&self) -> [u8; RING71_WIRE_BYTES] {
        let mut out = [0u8; RING71_WIRE_BYTES];
        let mut acc = 0u128;
        let mut bits = 0u32;
        let mut pos = 0usize;
        for c in &self.0 {
            acc |= (c.value() as u128) << bits;
            bits += 61;
            while bits >= 64 {
                out[pos..pos + 8].copy_from_slice(&(acc as u64).to_le_bytes());
                pos += 8;
                acc >>= 64;
                bits -= 64;
            }
        }
        while bits > 0 {
            out[pos] = acc as u8;
            pos += 1;
            acc >>= 8;
            bits = bits.saturating_sub(8);
        }
        debug_assert_eq!(pos, RING71_WIRE_BYTES);
        out
    }

    /// Inverse of [`Self::to_wire_bytes`]; `None` for a coefficient `>= p` or a nonzero pad bit.
    pub fn from_wire_bytes(bytes: &[u8; RING71_WIRE_BYTES]) -> Option<Self> {
        if bytes[RING71_WIRE_BYTES - 1] >> 6 != 0 {
            return None;
        }
        const MASK61: u128 = (1u128 << 61) - 1;
        let mut out = [Fp::ZERO; DEG71];
        let mut acc = 0u128;
        let mut bits = 0u32;
        let mut pos = 0usize;
        for slot in &mut out {
            while bits < 61 {
                if pos + 8 <= RING71_WIRE_BYTES && bits <= 64 {
                    let w = u64::from_le_bytes(bytes[pos..pos + 8].try_into().unwrap());
                    acc |= (w as u128) << bits;
                    pos += 8;
                    bits += 64;
                } else {
                    acc |= (bytes[pos] as u128) << bits;
                    pos += 1;
                    bits += 8;
                }
            }
            let v = (acc & MASK61) as u64;
            *slot = Fp::from_canonical(v)?;
            acc >>= 61;
            bits -= 61;
        }
        if acc != 0 {
            return None;
        }
        Some(Self(out))
    }

    /// `Tr_{R / F_p}(self) = 71 c_0 - sum_{k=0..69} c_k`.
    #[inline]
    pub fn trace(&self) -> Fp {
        let mut sum = 0u128;
        for &c in &self.0 {
            sum += c.value() as u128;
        }
        self.0[0] * Fp::new(71) - Fp::from_u128(sum)
    }

    /// The unique element `c` such that `Tr(c * s) = sum_{i < 70} w[i] * s[i]` for every `s`.
    pub fn coeff_dual(w: &[Fp; DEG71]) -> Self {
        let (inv, inv_sh) = inv71_shoup();
        let mut lift = [Fp::ZERO; IDX71];
        let mut total = 0u128;
        for (i, &wi) in w.iter().enumerate() {
            lift[(IDX71 - i) % IDX71] += wi;
            total += wi.value() as u128;
        }
        lift[1] -= Fp::from_u128(total);
        let top = lift[DEG71].value();
        Self(core::array::from_fn(|k| {
            let d = lift[k].value() + P - top; // in [1, 2P) < 4P
            Fp::from_canonical(shoup_mul_exact(d, inv, inv_sh)).unwrap()
        }))
    }

    /// The conjugation automorphism `sigma_{-1}: X -> X^{-1} = X^70` on power-basis coefficients:
    /// `X^i -> X^{71 - i}` for `1 <= i <= 69`, and the image of `X^1` is `X^70 = -(1 + X + ... + X^69)`, so
    /// `out_0 = x_0 - x_1`, `out_1 = -x_1`, `out_k = x_{71 - k} - x_1` (`2 <= k <= 69`).
    /// `Tr(x * sigma_{-1}(y)) = 71 <x, y> - S(x) S(y)` (`Dsig.Crypto.Phi71LnpLiteZk.phi71_trace_conj_identity`).
    pub fn conj(&self) -> Self {
        let x1 = self.0[1];
        Self(core::array::from_fn(|k| match k {
            0 => self.0[0] - x1,
            1 => Fp::ZERO - x1,
            _ => self.0[IDX71 - k] - x1,
        }))
    }

    /// `S(x) = sum_{k < 70} x_k`, the power-basis coefficient sum.
    pub fn coeff_sum(&self) -> Fp {
        Fp::from_u128(self.0.iter().map(|c| c.value() as u128).sum())
    }

    /// The constant element `a * 1`.
    pub fn constant(a: Fp) -> Self {
        let mut c = [Fp::ZERO; DEG71];
        c[0] = a;
        Self(c)
    }

    /// `s * self` for a scalar `s in F_p`.
    pub fn scale(&self, s: Fp) -> Self {
        Self(self.0.map(|x| x * s))
    }

    /// [`Self::coeff_dual`] specialized to 64 nonzero weights (`w[64..70] == 0`).
    pub fn coeff_dual_64(w: &[Fp; 64]) -> Self {
        let (inv, inv_sh) = inv71_shoup();
        let mut lift = [Fp::ZERO; IDX71];
        let mut total = 0u128;
        for (i, &wi) in w.iter().enumerate() {
            lift[(IDX71 - i) % IDX71] += wi;
            total += wi.value() as u128;
        }
        lift[1] -= Fp::from_u128(total);
        let top = lift[DEG71].value();
        Self(core::array::from_fn(|k| {
            let d = lift[k].value() + P - top;
            Fp::from_canonical(shoup_mul_exact(d, inv, inv_sh)).unwrap()
        }))
    }
}

/// `(71^-1 mod p61, shoup_precomp(71^-1))`, computed at compile time.
const INV71_SHOUP: (u64, u64) = {
    let v = Fp::new(71).inverse().value();
    (v, shoup_precomp(v))
};

#[inline(always)]
fn inv71_shoup() -> (u64, u64) {
    INV71_SHOUP
}

/// Slots of the CRT evaluation domain on the subgroup of order 128.
pub const CRT71_LO: usize = 128;
/// Slots on the coset `G <w_16>`, `G = w_2048`.
pub const CRT71_HI: usize = 16;
/// `128 + 16 = 144` slots: the modulus `M = (X^128 - 1)(X^16 - C)`, `C = G^16 = w_128`, has
/// degree 144, above the degree 138 of any sum of products of reduced elements. The two factors
/// are coprime because a common root `r` would give `C^8 = r^128 = 1`, and `C^8 = w_16 != 1`.
/// The bilinear complexity of multiplication in `F_{p^70}` is `2 * 70 - 1 = 139`, so no
/// evaluation-based product of reduced elements has fewer than 139 slots; a single power-of-two
/// NTT would need 256.
pub const CRT71_LEN: usize = CRT71_LO + CRT71_HI;

struct CrtTables {
    /// `G^j`, `j < 16`.
    g_pow: [u64; CRT71_HI],
    g_pow_shoup: [u64; CRT71_HI],
    /// `G^-j / (16 (C^8 - 1))`, `j < 16`: the coset interpolation and the CRT factor in one.
    g_inv_pow: [u64; CRT71_HI],
    g_inv_pow_shoup: [u64; CRT71_HI],
    /// `C^k`, `k < 8`.
    c_pow: [Fp; 8],
    /// `1 / 128`.
    inv_lo: u64,
    inv_lo_shoup: u64,
    /// `1 / (C^8 - 1)`.
    inv_c8m1: u64,
    inv_c8m1_shoup: u64,
}

/// The CRT tables, computed at compile time.
const CRT_TABLES: CrtTables = {
    let g = Fp::two_adic_generator(11);
    let c = g.pow(CRT71_HI as u64);
    let c8m1 = c.pow(8).sub_c(Fp::ONE);
    assert!(c8m1.value() != 0, "X^128 - 1 and X^16 - C must be coprime");
    let inv_c8m1 = c8m1.inverse();
    let ginv = g.inverse();
    let inv_hi = Fp::new(CRT71_HI as u64).inverse();
    let mut g_pow = [0u64; CRT71_HI];
    let mut g_pow_shoup = [0u64; CRT71_HI];
    let mut g_inv_pow = [0u64; CRT71_HI];
    let mut g_inv_pow_shoup = [0u64; CRT71_HI];
    let mut j = 0;
    while j < CRT71_HI {
        let gp = g.pow(j as u64).value();
        g_pow[j] = gp;
        g_pow_shoup[j] = shoup_precomp(gp);
        let gip = ginv.pow(j as u64).mul_c(inv_hi).mul_c(inv_c8m1).value();
        g_inv_pow[j] = gip;
        g_inv_pow_shoup[j] = shoup_precomp(gip);
        j += 1;
    }
    let mut c_pow = [Fp::ONE; 8];
    let mut k = 1;
    while k < 8 {
        c_pow[k] = c_pow[k - 1].mul_c(c);
        k += 1;
    }
    let inv_lo = Fp::new(CRT71_LO as u64).inverse().value();
    let inv_c8m1_v = inv_c8m1.value();
    CrtTables {
        g_pow,
        g_pow_shoup,
        g_inv_pow,
        g_inv_pow_shoup,
        c_pow,
        inv_lo,
        inv_lo_shoup: shoup_precomp(inv_lo),
        inv_c8m1: inv_c8m1_v,
        inv_c8m1_shoup: shoup_precomp(inv_c8m1_v),
    }
};

/// Harvey lazy radix-2 NTT on `128` pre-bit-reversed elements in `[0, P)`.
/// Leaves every output in `[0, 4 * P) < 2^63` (exact modulo `P`).
#[inline(always)]
fn ntt_128_lazy(a: &mut [u64; CRT71_LO], stages: &[[u64; 64]; 7], stages_shoup: &[[u64; 64]; 7]) {
    // Stage 0 (half = 1, twiddle = 1): inputs in [0, P), outputs in [0, 3P) < 4P.
    for base in (0..CRT71_LO).step_by(2) {
        let u = a[base];
        let v = a[base + 1];
        a[base] = u + v;
        a[base + 1] = u + TWO_P - v;
    }
    // Stages 1..7: Harvey lazy butterflies maintaining [0, 4P) invariant.
    for s in 1..7 {
        let half = 1usize << s;
        let step = half << 1;
        let tw = &stages[s];
        let tw_sh = &stages_shoup[s];
        for base in (0..CRT71_LO).step_by(step) {
            let mut u0 = a[base];
            let mut v0 = a[base + half];
            if u0 >= TWO_P {
                u0 -= TWO_P;
            }
            if v0 >= TWO_P {
                v0 -= TWO_P;
            }
            a[base] = u0 + v0;
            a[base + half] = u0 + TWO_P - v0;
            for j in 1..half {
                let mut u = a[base + j];
                if u >= TWO_P {
                    u -= TWO_P;
                }
                let v = shoup_mul_lazy(a[base + j + half], tw[j], tw_sh[j]);
                a[base + j] = u + v;
                a[base + j + half] = u + TWO_P - v;
            }
        }
    }
}

/// Harvey lazy radix-2 NTT on `16` pre-bit-reversed elements in `[0, P)`.
/// Leaves every output in `[0, 4 * P) < 2^63` (exact modulo `P`).
#[inline(always)]
fn ntt_16_lazy(a: &mut [u64; CRT71_HI], stages: &[[u64; 64]; 7], stages_shoup: &[[u64; 64]; 7]) {
    for base in (0..CRT71_HI).step_by(2) {
        let u = a[base];
        let v = a[base + 1];
        a[base] = u + v;
        a[base + 1] = u + TWO_P - v;
    }
    for s in 1..4 {
        let half = 1usize << s;
        let step = half << 1;
        let tw = &stages[s];
        let tw_sh = &stages_shoup[s];
        for base in (0..CRT71_HI).step_by(step) {
            let mut u0 = a[base];
            let mut v0 = a[base + half];
            if u0 >= TWO_P {
                u0 -= TWO_P;
            }
            if v0 >= TWO_P {
                v0 -= TWO_P;
            }
            a[base] = u0 + v0;
            a[base + half] = u0 + TWO_P - v0;
            for j in 1..half {
                let mut u = a[base + j];
                if u >= TWO_P {
                    u -= TWO_P;
                }
                let v = shoup_mul_lazy(a[base + j + half], tw[j], tw_sh[j]);
                a[base + j] = u + v;
                a[base + j + half] = u + TWO_P - v;
            }
        }
    }
}

#[inline(always)]
pub const fn canon_4p(mut x: u64) -> Fp {
    if x >= TWO_P {
        x -= TWO_P;
    }
    if x >= P {
        x -= P;
    }
    match Fp::from_canonical(x) {
        Some(v) => v,
        None => unreachable!(),
    }
}

/// The evaluation of a reduced element on the CRT domain: slots `0..128` are `a(w_128^i)`,
/// slots `128..144` are `a(G w_16^i)`.
pub fn crt_forward(a: &[Fp; DEG71]) -> [Fp; CRT71_LEN] {
    let t = &TABLES;
    let ct = &CRT_TABLES;
    // Place only the 70 nonzero coefficients directly into bit-reversed positions (zero swaps).
    let mut lo = [0u64; CRT71_LO];
    for i in 0..DEG71 {
        lo[t.bitrev128[i] as usize] = a[i].value();
    }
    ntt_128_lazy(&mut lo, &t.stages, &t.stages_shoup);

    let mut hi = [0u64; CRT71_HI];
    // `a(G Y)` modulo `Y^16 - 1`: coefficient `16k + j` contributes `C^k G^j a_{16k+j}` to `Y^j`.
    let (c1, c2, c3, c4) = (
        ct.c_pow[1].value() as u128,
        ct.c_pow[2].value() as u128,
        ct.c_pow[3].value() as u128,
        ct.c_pow[4].value() as u128,
    );
    for j in 0..6 {
        let acc = a[j].value() as u128
            + a[16 + j].value() as u128 * c1
            + a[32 + j].value() as u128 * c2
            + a[48 + j].value() as u128 * c3
            + a[64 + j].value() as u128 * c4;
        hi[t.bitrev16[j] as usize] =
            shoup_mul_exact(Fp::from_u128(acc).value(), ct.g_pow[j], ct.g_pow_shoup[j]);
    }
    for j in 6..CRT71_HI {
        let acc = a[j].value() as u128
            + a[16 + j].value() as u128 * c1
            + a[32 + j].value() as u128 * c2
            + a[48 + j].value() as u128 * c3;
        hi[t.bitrev16[j] as usize] =
            shoup_mul_exact(Fp::from_u128(acc).value(), ct.g_pow[j], ct.g_pow_shoup[j]);
    }
    ntt_16_lazy(&mut hi, &t.stages, &t.stages_shoup);

    let mut out = [Fp::ZERO; CRT71_LEN];
    for i in 0..CRT71_LO {
        out[i] = canon_4p(lo[i]);
    }
    for i in 0..CRT71_HI {
        out[CRT71_LO + i] = canon_4p(hi[i]);
    }
    out
}

/// The unique polynomial `h` of degree below 144 with the evaluations `v` on the CRT domain,
/// reduced modulo `X^71 - 1` and by `Phi_71`. Exact for any sum of products of reduced elements.
///
/// `r1 = h mod (X^128 - 1)` and `r2 = h mod (X^16 - C)` are the two interpolations. Since
/// `X^128 = C^8` modulo `X^16 - C`, `h = r1 + (X^128 - 1) t` with
/// `t = (r2 - (r1 mod (X^16 - C))) / (C^8 - 1)`.
pub fn crt_reduce(v: &[Fp; CRT71_LEN]) -> Ring71Coeff {
    let tb = &TABLES;
    let ct = &CRT_TABLES;
    let mut r1_raw = [0u64; CRT71_LO];
    for i in 0..CRT71_LO {
        r1_raw[tb.bitrev128[i] as usize] = v[i].value();
    }
    ntt_128_lazy(&mut r1_raw, &tb.inv_stages, &tb.inv_stages_shoup);
    let mut r1 = [Fp::ZERO; CRT71_LO];
    for i in 0..CRT71_LO {
        r1[i] = Fp::from_canonical(shoup_mul_exact(r1_raw[i], ct.inv_lo, ct.inv_lo_shoup)).unwrap();
    }

    let mut u_raw = [0u64; CRT71_HI];
    for i in 0..CRT71_HI {
        u_raw[tb.bitrev16[i] as usize] = v[CRT71_LO + i].value();
    }
    ntt_16_lazy(&mut u_raw, &tb.inv_stages, &tb.inv_stages_shoup);

    // `t_j = r2_j / (C^8 - 1) - sum_k C^k r1_{16k+j} / (C^8 - 1)`.
    let mut t = [Fp::ZERO; CRT71_HI];
    for j in 0..CRT71_HI {
        let mut s = r1[j].value() as u128;
        for k in 1..8 {
            s += ct.c_pow[k].value() as u128 * r1[CRT71_HI * k + j].value() as u128;
        }
        let lhs = Fp::from_canonical(shoup_mul_exact(u_raw[j], ct.g_inv_pow[j], ct.g_inv_pow_shoup[j])).unwrap();
        let rhs = Fp::from_canonical(shoup_mul_exact(Fp::from_u128(s).value(), ct.inv_c8m1, ct.inv_c8m1_shoup)).unwrap();
        t[j] = lhs - rhs;
    }
    // `h = r1 + X^128 t - t`, folded modulo `X^71 - 1`.
    let mut h = [Fp::ZERO; IDX71];
    h[..IDX71].copy_from_slice(&r1[..IDX71]);
    for k in IDX71..CRT71_LO {
        h[k - IDX71] += r1[k];
    }
    for j in 0..CRT71_HI {
        let x = t[j];
        h[j] -= x;
        let hi_idx = CRT71_LO + j - IDX71;
        h[if hi_idx >= IDX71 { hi_idx - IDX71 } else { hi_idx }] += x;
    }
    reduce_cyclic(&h)
}

/// `h` modulo `X^71 - 1` (71 coefficients) reduced by `Phi_71`: `c_i = h_i - h_70`.
#[inline]
pub(crate) fn reduce_cyclic(h: &[Fp; IDX71]) -> Ring71Coeff {
    let top = h[DEG71];
    Ring71Coeff(core::array::from_fn(|i| h[i] - top))
}

#[cfg(feature = "alloc")]
fn trim(mut v: Vec<Fp>) -> Vec<Fp> {
    while v.last() == Some(&Fp::ZERO) {
        v.pop();
    }
    v
}

#[cfg(feature = "alloc")]
fn poly_mul(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Fp::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    trim(out)
}

#[cfg(feature = "alloc")]
fn poly_sub(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    let n = a.len().max(b.len());
    trim((0..n).map(|i| a.get(i).copied().unwrap_or(Fp::ZERO) - b.get(i).copied().unwrap_or(Fp::ZERO)).collect())
}

/// `a = q b + r` with `deg r < deg b`; `b` nonzero and trimmed.
#[cfg(feature = "alloc")]
fn poly_divmod(a: &[Fp], b: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
    let mut r = trim(a.to_vec());
    let lead_inv = b.last().expect("nonzero divisor").inverse();
    let mut q = vec![Fp::ZERO; r.len().saturating_sub(b.len()) + 1];
    while r.len() >= b.len() && !r.is_empty() {
        let shift = r.len() - b.len();
        let c = *r.last().unwrap() * lead_inv;
        q[shift] = c;
        for (i, &y) in b.iter().enumerate() {
            r[shift + i] -= c * y;
        }
        r = trim(r);
    }
    (trim(q), r)
}

impl Ring71Ntt {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a += *b;
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }

    pub fn sub_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a -= *b;
        }
    }

    pub fn scale_fp(&self, s: Fp) -> Self {
        Self(self.0.map(|x| x * s))
    }

    /// The product of two reduced elements, not yet reduced.
    pub fn mul(&self, rhs: &Self) -> Ring71Acc {
        Ring71Acc(core::array::from_fn(|i| self.0[i] * rhs.0[i]))
    }

    pub fn to_coeff(&self) -> Ring71Coeff {
        Ring71Acc(self.0).reduce()
    }
}

impl Ring71Acc {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a += *b;
        }
    }

    /// Interpolation on the CRT domain, then reduction modulo `X^71 - 1` and by `Phi_71`. Exact
    /// for any sum of products of reduced elements: their degree is at most 138, below 144.
    pub fn reduce(&self) -> Ring71Coeff {
        crt_reduce(&self.0)
    }
}

/// `sum_i a_i b_i` over reduced elements, unreduced CRT accumulator (caller reduces once).
pub fn dot71_acc(a: &[Ring71Ntt], b: &[Ring71Ntt]) -> Ring71Acc {
    assert_eq!(a.len(), b.len());
    let mut acc = [0u128; NTT71_LEN];
    let mut out = Ring71Acc::ZERO;
    for (k, (x, y)) in a.iter().zip(b).enumerate() {
        for s in 0..NTT71_LEN {
            acc[s] += x.0[s].value() as u128 * y.0[s].value() as u128;
        }
        // Each product is below `p^2 < 2^122`; folding every 32 keeps the sum below `2^127`.
        if k % 32 == 31 {
            for s in 0..NTT71_LEN {
                out.0[s] += Fp::from_u128(acc[s]);
                acc[s] = 0;
            }
        }
    }
    for s in 0..NTT71_LEN {
        out.0[s] += Fp::from_u128(acc[s]);
    }
    out
}

/// `sum_i a_i b_i` over reduced elements, reduced once.
pub fn dot71(a: &[Ring71Ntt], b: &[Ring71Ntt]) -> Ring71Coeff {
    dot71_acc(a, b).reduce()
}

/// The low `bits` bits of one drawn word (`0 < bits < 64`): `Transcript::challenge_index` on any
/// [`WordChannel`].
#[inline]
fn draw_bits<T: WordChannel>(tr: &mut T, bits: usize) -> usize {
    debug_assert!(bits > 0 && bits < 64);
    (tr.draw_word() & ((1u64 << bits) - 1)) as usize
}

/// A challenge with exactly `weight` nonzero coefficients, each in `{-2, -1, 1, 2}`, uniform over
/// the `C(70, weight) 4^weight` such elements. Positions are drawn without replacement (7 bits,
/// rejected above 69 or repeated), values from 2 bits each.
pub fn sample_challenge71<T: WordChannel>(tr: &mut T, domain: &[u8], label: &[u8], weight: usize) -> Ring71Coeff {
    assert!(weight <= DEG71);
    tr.absorb_bytes(domain, label);
    let mut coeffs = [0i64; DEG71];
    let mut placed = 0;
    while placed < weight {
        let pos = draw_bits(tr, 7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        let v = draw_bits(tr, 2) as i64;
        coeffs[pos] = [1, -1, 2, -2][v as usize];
        placed += 1;
    }
    Ring71Coeff::from_signed(&coeffs)
}

/// Optimal short challenge set `C_{28, 9}` over `Phi_71`:
/// `28` coefficients in `{-1, +1}` and `9` in `{-2, +2}`.
/// `|C| = C(70, 28) * C(42, 9) * 2^37 = 2^130.327`, exact `||c||_1 = 46`, `||c||_2^2 = 64`.
/// - Degree-1 tier fold error: `1 / |C| = 2^-130.33 < 2^-128`.
/// - Degree-2 quadratic fold error: `2 / |C| = 2^-129.33 < 2^-128`.
///
/// NOTE: `CHAL71_L1 = 46` is the cyclic (`X^71 - 1`) `l_1` norm of `c`, NOT the power-basis
/// `l_2 -> l_2` operator norm modulo `Phi_71(X) = 1 + X + ... + X^70`. For all `Phi_71` `l_2`
/// norm bounds use [`CHAL71_OP2_CEIL`].
pub const CHAL71_T1: usize = 28;
pub const CHAL71_T2: usize = 9;
pub const CHAL71_L1: u64 = (CHAL71_T1 + 2 * CHAL71_T2) as u64;
pub const CHAL71_L2_SQ: u64 = (CHAL71_T1 + 4 * CHAL71_T2) as u64;
/// Proven worst-case `l_2 -> l_2` operator-norm ceiling for power-basis multiplication by any
/// `c in C_{28, 9}` in `Z[X] / Phi_71(X)`:
/// reducing `h = c * u (mod X^71 - 1)` by `Phi_71` gives `w_i = h_i - h_70` (`0 <= i < 70`), so
/// `||w||_2 <= ||h_{0..69}||_2 + sqrt(70) * |h_70| <= (||c||_1 + sqrt(70) * ||c||_2) * ||u||_2`
/// `= (46 + 8 * sqrt(70)) * ||u||_2 <= 112.933 * ||u||_2 < 113 * ||u||_2`
/// (in exact integers: `70 * 64 = 4480 <= 4489 = 67^2`, giving `46 + 67 = 113`; mechanized in
/// `Dsig.Crypto.OuterLabSound.mulPhi71_sq_le_113`).
pub const CHAL71_OP2_CEIL: u64 = 113;
/// Optimal short challenge set `C_{30, 11}` over `Phi_71` for [`SecurityTier::Standard128`]:
/// `30` coefficients in `{-1, +1}` and `11` in `{-2, +2}`.
/// `|C_{30, 11}| = C(70, 30) * C(40, 11) * 2^41 = 2^137.692`, exact `||c||_1 = 52`, `||c||_2^2 = 74`.
/// - Degree-2 per-round fold error with `CHAL71_STD128_MAX_TRIALS = 32` accepted nonces:
///   `32 * 2 / |C_{30, 11}| = 2^-131.692`.
/// - The full `Standard128` union bound (Tier-0 row fold over `C_243`, every `OuterLab` round's
///   fold, JL, trace and batching terms) is [`slb_soundness_terms`]; its covered envelope
///   ([`SlbSoundnessConfig::WORST`]) totals `< 2^-128.64`.
pub const CHAL71_STD128_T1: usize = 30;
pub const CHAL71_STD128_T2: usize = 11;
pub const CHAL71_STD128_L1: u64 = (CHAL71_STD128_T1 + 2 * CHAL71_STD128_T2) as u64;
pub const CHAL71_STD128_L2_SQ: u64 = (CHAL71_STD128_T1 + 4 * CHAL71_STD128_T2) as u64;
/// Proven worst-case `l_2 -> l_2` operator-norm ceiling for power-basis multiplication by any
/// `c in C_{30, 11}` in `Z[X] / Phi_71(X)`:
/// `||c||_1 + sqrt(70) * ||c||_2 = 52 + sqrt(70 * 74) = 52 + sqrt(5180) <= 52 + 72 = 124`
/// (in exact integers: `70 * 74 = 5180 <= 5184 = 72^2`, giving `52 + 72 = 124`).
pub const CHAL71_STD128_OP2_CEIL: u64 = 124;

/// Maximum `[HKKTW26]` (`ePrint 2026/016`) aborting-RO rejection-sampling trials per fold step
/// (`6` bits of challenge-grinding loss): every `Everyday80` fold (`2 * 64 / |C_{28, 9}| = 2^-123.33`
/// degree-2) and the Tier-0 `C_243` row fold of both tiers (`64 / C(162, 46) = 2^-129.60`).
pub const CHAL71_MAX_TRIALS: u8 = 64;
/// `Standard128` `OuterLab` fold trials (`5` bits of grinding loss):
/// `2 * 32 / |C_{30, 11}| = 2^-131.69` per degree-2 round.
pub const CHAL71_STD128_MAX_TRIALS: u8 = 32;

/// Sample uniformly from `C_{t1, t2}` (`t1` entries in `{-1, +1}`, `t2` entries in `{-2, +2}`).
pub fn sample_chal71_split<T: WordChannel>(
    tr: &mut T,
    domain: &[u8],
    label: &[u8],
    t1: usize,
    t2: usize,
) -> Ring71Coeff {
    assert!(t1 + t2 <= DEG71);
    tr.absorb_bytes(domain, label);
    let mut coeffs = [0i64; DEG71];
    let mut placed = 0;
    while placed < t1 {
        let pos = draw_bits(tr, 7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        coeffs[pos] = if draw_bits(tr, 1) == 0 { 1 } else { -1 };
        placed += 1;
    }
    let mut placed2 = 0;
    while placed2 < t2 {
        let pos = draw_bits(tr, 7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        coeffs[pos] = if draw_bits(tr, 1) == 0 { 2 } else { -2 };
        placed2 += 1;
    }
    Ring71Coeff::from_signed(&coeffs)
}

/// Sample uniformly from `C_{28, 9}` (`28` entries in `{-1, +1}`, `9` entries in `{-2, +2}`).
pub fn sample_chal71_28_9<T: WordChannel>(tr: &mut T, domain: &[u8], label: &[u8]) -> Ring71Coeff {
    sample_chal71_split(tr, domain, label, CHAL71_T1, CHAL71_T2)
}

/// Sample uniformly from `C_{30, 11}` (`30` entries in `{-1, +1}`, `11` entries in `{-2, +2}`),
/// the [`SecurityTier::Standard128`] fold challenge set (`2 * 32 / |C_{30, 11}| = 2^-131.69` per round).
pub fn sample_chal71_30_11<T: WordChannel>(tr: &mut T, domain: &[u8], label: &[u8]) -> Ring71Coeff {
    sample_chal71_split(tr, domain, label, CHAL71_STD128_T1, CHAL71_STD128_T2)
}

/// Sample uniformly from the tier-appropriate `Ring71` short challenge set (`C_{28, 9}` for
/// `Everyday80`, `C_{30, 11}` for `Standard128`).
pub fn sample_chal71_for_tier<T: WordChannel>(
    tr: &mut T,
    domain: &[u8],
    label: &[u8],
    tier: SecurityTier,
) -> Ring71Coeff {
    let (t1, t2) = tier.chal71_split_params();
    sample_chal71_split(tr, domain, label, t1, t2)
}

/// `log2(C(70, t1) * C(70 - t1, t2) * 2^(t1 + t2))`.
#[cfg(feature = "std")]
pub fn chal71_split_set_log2(t1: usize, t2: usize) -> f64 {
    let binom = |n: usize, k: usize| -> f64 {
        let mut c = 1.0f64;
        for i in 0..k {
            c *= (n - i) as f64 / (i + 1) as f64;
        }
        c
    };
    (binom(DEG71, t1) * binom(DEG71 - t1, t2)).log2() + (t1 + t2) as f64
}

/// Challenge weight of the OuterLab71 tier folds: `|C| = C(70, 32) 4^32 ~ 2^130.2`.
pub const TIER_WEIGHT71: usize = 32;
/// Challenge weight of the LaBRADOR fold: `|C| = C(70, 34) 4^34 ~ 2^134.6`.
pub const FOLD_WEIGHT71: usize = 34;

/// A uniform element (70 independent uniform coefficients), for batching linear constraints.
pub fn sample_uniform71<T: WordChannel>(tr: &mut T, label: &[u8]) -> Ring71Coeff {
    tr.absorb_bytes(b"ring71/uniform", label);
    Ring71Coeff(core::array::from_fn(|_| tr.challenge::<Fp>()))
}

/// A uniform degree-2 element `g[0] + g[1] X + g[2] X^2` in `GF(p61^70)`:
/// `|S_3| = p61^3 ~ 2^182.97`, giving `<= 2^-182.97` batching error while multiplying any
/// `Ring71Coeff` directly in coefficient domain without an NTT.
pub fn sample_deg2_71<T: WordChannel>(tr: &mut T, domain: &[u8], label: &[u8]) -> [Fp; 3] {
    tr.absorb_bytes(domain, label);
    [tr.challenge::<Fp>(), tr.challenge::<Fp>(), tr.challenge::<Fp>()]
}

/// Accumulate `(g[0] + g[1] X + g[2] X^2) * c (mod Phi_71)` into `acc` (exact in `u128` for up
/// to `20` terms since each term adds `< 3 p^2 < 2^124`).
#[inline]
pub fn add_mul_deg2_acc(acc: &mut [u128; DEG71], c: &Ring71Coeff, g: &[Fp; 3]) {
    let g0 = g[0].value() as u128;
    let g1 = g[1].value() as u128;
    let g2 = g[2].value() as u128;
    let shift = (Fp::ZERO - g[1] * c.0[DEG71 - 1] - g[2] * c.0[DEG71 - 2]).value() as u128;
    acc[0] += g0 * c.0[0].value() as u128 + g2 * c.0[DEG71 - 1].value() as u128 + shift;
    acc[1] += g0 * c.0[1].value() as u128 + g1 * c.0[0].value() as u128 + shift;
    for k in 2..DEG71 {
        acc[k] += g0 * c.0[k].value() as u128
            + g1 * c.0[k - 1].value() as u128
            + g2 * c.0[k - 2].value() as u128
            + shift;
    }
}

/// Multiply `c` by `g[0] + g[1] X + g[2] X^2` modulo `Phi_71(X)` directly in coefficient domain.
#[inline]
pub fn mul_deg2_71(c: &Ring71Coeff, g: &[Fp; 3]) -> Ring71Coeff {
    let mut acc = [0u128; DEG71];
    add_mul_deg2_acc(&mut acc, c, g);
    Ring71Coeff(acc.map(Fp::from_u128))
}

/// `log2 (C(70, w) 4^w)`: the size of the challenge set of weight `w`.
#[cfg(feature = "std")]
pub fn challenge_set_log2(weight: usize) -> f64 {
    let mut c = 1.0f64;
    for i in 0..weight {
        c *= (DEG71 - i) as f64 / (i + 1) as f64;
    }
    c.log2() + 2.0 * weight as f64
}

/// Canonical-embedding geometry factor for `Phi_71` (`71^(1/70) < 1.0629`).
pub const PHI71_SIS_GEOMETRY_SQ: (u128, u128) = (10_629, 10_000);

/// `ceil(8 * log2(x))` for `x >= 1`, strictly conservative (`ret >= 8 * log2(x)`).
pub const fn ceil_log2_x8(x: u128) -> u128 {
    if x <= 1 {
        return 0;
    }
    // `floor(2^(30 + f / 8))` for f = 0..=8.
    const POW30_8: [u128; 9] = [
        1_073_741_824,
        1_170_935_903,
        1_276_926_165,
        1_392_512_008,
        1_518_500_249,
        1_655_950_055,
        1_805_841_522,
        1_969_301_135,
        2_147_483_648,
    ];
    let e = 127 - x.leading_zeros();
    // Upper-bounded fixed-point `x * 2^(30 - e)`.
    let scaled = if e <= 30 {
        x << (30 - e)
    } else {
        let sh = e - 30;
        let rem_mask = (1u128 << sh) - 1;
        (x >> sh) + if (x & rem_mask) != 0 { 1 } else { 0 }
    };
    let mut f = 0usize;
    while f < 8 && scaled > POW30_8[f] {
        f += 1;
    }
    (e as u128) * 8 + f as u128
}

/// Scale squared lift norm `beta_sq` by `71^(1/70)` (rounded up) for the `Phi_71` canonical-embedding
/// lattice volume criterion.
pub const fn geometry_scaled_71(beta_sq: u128) -> Option<u128> {
    let Some(prod) = beta_sq.checked_mul(PHI71_SIS_GEOMETRY_SQ.0) else {
        return None;
    };
    Some(prod.div_ceil(PHI71_SIS_GEOMETRY_SQ.1))
}

/// Security tier governing BKZ Core-SVP Module-SIS rank sizing and QROM soundness budgets.
///
/// * [`SecurityTier::Everyday80`] (first-class default): `delta_0 <= 1.0045` (`beta_BKZ = 335` ->
///   `97.8`-bit classical BDGL16 / `86.1`-bit quantum CL21 Core-SVP, strictly `>= 80`-bit quantum;
///   Chen 2013 and `Dsig.Crypto.TailExtraction.ring71_tier_core_svp_bits`), with `C_{28, 9}` fold
///   challenges (`CHAL71_OP2_CEIL = 113`).
/// * [`SecurityTier::Standard128`] (post-quantum / QROM-128 reference): `delta_0 <= 1.003409`
///   (`beta_BKZ = 499` -> `145.7`-bit classical BDGL16 / `128.2`-bit quantum CL21 Core-SVP), with
///   `C_{30, 11}` fold challenges (`CHAL71_STD128_OP2_CEIL = 124`, `32` trials:
///   `2 * 32 / |C_{30, 11}| = 2^-131.69` per round), two independent JL projections per round, and a
///   complete union bound [`slb_soundness_terms`] below `2^-128`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SecurityTier {
    #[default]
    Everyday80 = 0,
    Standard128 = 1,
}

impl SecurityTier {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    /// `(t1, t2)` split parameters of this tier's `Ring71` challenge set `C_{t1, t2}`.
    pub const fn chal71_split_params(self) -> (usize, usize) {
        match self {
            Self::Everyday80 => (CHAL71_T1, CHAL71_T2),
            Self::Standard128 => (CHAL71_STD128_T1, CHAL71_STD128_T2),
        }
    }

    /// Exact cyclic `l_1` norm `||c||_1` of this tier's `Ring71` fold challenges.
    pub const fn chal71_l1(self) -> u64 {
        match self {
            Self::Everyday80 => CHAL71_L1,
            Self::Standard128 => CHAL71_STD128_L1,
        }
    }

    /// Exact squared `l_2` norm `||c||_2^2` of this tier's `Ring71` fold challenges.
    pub const fn chal71_l2_sq(self) -> u64 {
        match self {
            Self::Everyday80 => CHAL71_L2_SQ,
            Self::Standard128 => CHAL71_STD128_L2_SQ,
        }
    }

    /// Proven worst-case `Phi_71` power-basis `l_2 -> l_2` operator-norm ceiling for this tier.
    pub const fn chal71_op2_ceil(self) -> u64 {
        match self {
            Self::Everyday80 => CHAL71_OP2_CEIL,
            Self::Standard128 => CHAL71_STD128_OP2_CEIL,
        }
    }

    /// Conservative integer lower bound on `10^7 * log2(delta_0_max)`:
    /// * `Everyday80`: `log2(1.0045) = 0.00647759... >= 64_775 / 10^7` (`beta_BKZ = 335`).
    /// * `Standard128`: `log2(1.0034089) = 0.00490961... >= 49_096 / 10^7` (`beta_BKZ = 499`).
    pub const fn max_delta0_log2_x10m(self) -> u128 {
        match self {
            Self::Everyday80 => 64_775,
            Self::Standard128 => 49_096,
        }
    }

    /// Maximum root-Hermite factor `delta_0` targeted by this tier.
    pub const fn max_delta0_f64(self) -> f64 {
        match self {
            Self::Everyday80 => 1.0045,
            Self::Standard128 => 1.003409,
        }
    }

    /// Minimum BKZ blocksize `beta` certified by this tier's `delta_0` ceiling (Chen 2013).
    pub const fn bkz_blocksize(self) -> u32 {
        match self {
            Self::Everyday80 => 335,
            Self::Standard128 => 499,
        }
    }

    /// Classical BDGL16 Core-SVP bits (`0.292 * beta`), scaled by 10.
    pub const fn classical_core_svp_bits_x10(self) -> u32 {
        match self {
            Self::Everyday80 => 978,
            Self::Standard128 => 1457,
        }
    }

    /// Quantum Chailloux-Loyer '21 Core-SVP bits (`0.257 * beta`), scaled by 10.
    pub const fn quantum_core_svp_bits_x10(self) -> u32 {
        match self {
            Self::Everyday80 => 861,
            Self::Standard128 => 1282,
        }
    }

    /// `[HKKTW26]` challenge-selection trials accepted per `OuterLab` fold (`fold_nonce < trials`):
    /// [`CHAL71_MAX_TRIALS`] for `Everyday80`, [`CHAL71_STD128_MAX_TRIALS`] for `Standard128`.
    pub const fn fold_max_trials(self) -> u8 {
        match self {
            Self::Everyday80 => CHAL71_MAX_TRIALS,
            Self::Standard128 => CHAL71_STD128_MAX_TRIALS,
        }
    }

    /// Independent `JL_ROWS`-row projections per `OuterLab` round, each checked against the
    /// single-projection bound: `1` for `Everyday80`, `2` for `Standard128`.
    pub const fn jl_reps(self) -> usize {
        match self {
            Self::Everyday80 => 1,
            Self::Standard128 => 2,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Union-bound soundness accounting of the `SLB1` / `SLBZ` pipelines.

/// Accounting unit: every term below is an upper bound in multiples of `2^-160`.
pub const SOUNDNESS_UNIT_LOG2: u32 = 160;
/// `2^-128` in accounting units: a configuration meets `Standard128` iff its total is strictly below.
pub const SOUNDNESS_BUDGET_UNITS_128: u128 = 1u128 << (SOUNDNESS_UNIT_LOG2 - 128);
/// Per-projection error of the modular JL lemma ([BS23, Lemma 2.2], from [GHL21]) as cited:
/// `Pr[||Pi w mod q||_2^2 < 30 ||w||_2^2] <= 2^-128` for one `256`-row projection.
pub const JL_LEMMA_ERROR_LOG2: u32 = 128;
/// Ceiling on the Tier-0 `R_243` Module-SIS rank `kappa_0` covered by the round-0 trace term.
pub const SLB_KAPPA0_MAX: usize = 32;
/// Ceiling on the hypercube dimension `bit_vars` covered by the binary-field terms.
pub const SLB_BIT_VARS_MAX: usize = 26;
/// Ceiling on `OuterLab` rounds covered by the accounting (every schedule of
/// `OuterLabPlan::build_for_tier` has at most `4` rounds).
pub const OUTER_LAB_ROUNDS_MAX: usize = 4;

/// Little-endian 256-bit unsigned integer for exact challenge-set cardinalities.
type Big256 = [u64; 4];

const fn big_mul_small(a: Big256, m: u64) -> Big256 {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    let mut i = 0;
    while i < 4 {
        let v = a[i] as u128 * m as u128 + carry;
        out[i] = v as u64;
        carry = v >> 64;
        i += 1;
    }
    assert!(carry == 0, "Big256 overflow");
    out
}

const fn big_div_small(a: Big256, d: u64) -> Big256 {
    let mut out = [0u64; 4];
    let mut rem = 0u128;
    let mut i = 4;
    while i > 0 {
        i -= 1;
        let cur = (rem << 64) | a[i] as u128;
        out[i] = (cur / d as u128) as u64;
        rem = cur % d as u128;
    }
    out
}

/// Exact `C(n, k)` (`C(n, i + 1) = C(n, i) (n - i) / (i + 1)` is exact at every step).
const fn big_binom(n: u64, k: u64) -> Big256 {
    let mut c: Big256 = [1, 0, 0, 0];
    let mut i = 0;
    while i < k {
        c = big_div_small(big_mul_small(c, n - i), i + 1);
        i += 1;
    }
    c
}

/// `floor(a / 2^64)`, which must fit in `u128`.
const fn big_shr64(a: Big256) -> u128 {
    assert!(a[3] == 0, "Big256 >> 64 exceeds u128");
    ((a[2] as u128) << 64) | a[1] as u128
}

/// `floor(|C_{t1, t2}| / 2^64)` with `|C_{t1, t2}| = C(70, t1) C(70 - t1, t2) 2^(t1 + t2)` exactly.
pub const fn chal71_split_card_shr64(t1: usize, t2: usize) -> u128 {
    let inner = big_binom((DEG71 - t1) as u64, t2 as u64);
    assert!(inner[1] == 0 && inner[2] == 0 && inner[3] == 0);
    let mut c = big_mul_small(big_binom(DEG71 as u64, t1 as u64), inner[0]);
    let mut e = 0;
    while e < t1 + t2 {
        c = big_mul_small(c, 2);
        e += 1;
    }
    big_shr64(c)
}

/// `floor(|C_243| / 2^64)` with `|C_243| = C(162, 46)` (weight-46 balanced row-fold challenges).
pub const fn chal243_card_shr64() -> u128 {
    big_shr64(big_binom(162, 46))
}

/// `ceil(num * 2^160 / card) <= ceil(num * 2^96 / floor(card / 2^64))` units for `num / card`.
const fn units_over_card(num: u128, card_shr64: u128) -> u128 {
    assert!(num < (1u128 << 31));
    (num << 96).div_ceil(card_shr64)
}

/// Structural parameters of one `SLB1` (non-ZK) opening that the soundness terms depend on.
/// For `SLBZ` v2 (`LNP-Lite` + `OuterLab` tail), see [`SlbzV2SoundnessConfig`] and
/// [`slbz_v2_lnp_lite_soundness_terms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbSoundnessConfig {
    /// `OuterLab` rounds `k` of the Tier-1 plan.
    pub outer_rounds: usize,
    /// Hypercube dimension `N` (`GF(2^320)` batching sumcheck rounds; `N - 7` ring-switch rounds).
    pub bit_vars: usize,
    /// Tier-0 `R_243` Module-SIS rank `kappa_0` (`3 kappa_0` CRT relations in round 0's trace).
    pub kappa_0: usize,
}

impl SlbSoundnessConfig {
    /// The largest `SLB1` configuration the accounting covers; every term is monotone in each field.
    pub const WORST: Self =
        Self { outer_rounds: OUTER_LAB_ROUNDS_MAX, bit_vars: SLB_BIT_VARS_MAX, kappa_0: SLB_KAPPA0_MAX };
}

/// Every soundness-error term of an `SLB1` (non-ZK) opening, each an upper bound in units of
/// `2^-160` (see [`slb_soundness_terms`] for the derivation of each term).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbSoundnessTerms {
    pub row_fold: u128,
    pub outer_fold: u128,
    pub jl: u128,
    pub trace_round0: u128,
    pub trace_later: u128,
    pub gamma: u128,
    pub alpha: u128,
    pub gf320_batch: u128,
    pub ring_switch: u128,
}

impl SlbSoundnessTerms {
    pub const fn total(&self) -> u128 {
        self.row_fold
            + self.outer_fold
            + self.jl
            + self.trace_round0
            + self.trace_later
            + self.gamma
            + self.alpha
            + self.gf320_batch
            + self.ring_switch
    }
}

/// Union bound over every soundness-error event of an `SLB1` (non-ZK) opening at `tier`, in units
/// of `2^-160` (each term rounded up; `p = 2^61 - 2^54 + 1 >= 2^60`):
///
/// * `row_fold`: Tier-0 row fold, `T_rf / |C_243|` with `T_rf = CHAL71_MAX_TRIALS = 64` accepted
///   `row_fold_nonce` values and `|C_243| = C(162, 46)`.
/// * `outer_fold`: every `OuterLab` round's degree-2 fold over `tier`'s `C_{t1, t2}` with
///   `tier.fold_max_trials()` nonces: `k * 2 * T / |C_{t1, t2}|`.
/// * `jl`: every round's JL bound fails only if all `tier.jl_reps()` independent projections fail:
///   `k * (2^-128)^reps`.
/// * `trace_round0`: round 0's `JL_COPIES = 3` independent copies of the trace + Tier-0 CRT +
///   parity check: `((3 kappa_0 + 162) / p)^3`.
/// * `trace_later`: rounds `1..k`, three independent `F_p` trace equations: `(k - 1) / p^3`.
/// * `gamma`: every round batches its trace rings with `g_t` from a set of size `p^3`: `k / p^3`.
/// * `alpha`: every round's uniform `GF(p^70)` power batching of `< 2^64` relations: `k 2^64 / p^70`.
/// * `gf320_batch`: `GF(2^320)` claim batching (`< 2^64` claims) and `N` degree-2 rounds:
///   `(2^64 + 2N) / 2^320`.
/// * `ring_switch`: `GF(2^162)` `lambda` combination of `320` transposed limbs (degree `319`) and
///   `N - 7` degree-2 rounds: `(319 + 2 (N - 7)) / 2^162`.
pub const fn slb_soundness_terms(tier: SecurityTier, cfg: SlbSoundnessConfig) -> SlbSoundnessTerms {
    let k = cfg.outer_rounds as u128;
    let n = cfg.bit_vars as u128;
    assert!(k >= 1 && n >= 7);
    let t_rf = CHAL71_MAX_TRIALS as u128;
    let (t1, t2) = tier.chal71_split_params();
    let reps = tier.jl_reps() as u32;
    let row_fold = units_over_card(t_rf, chal243_card_shr64());
    let outer_fold = units_over_card(k * 2 * tier.fold_max_trials() as u128, chal71_split_card_shr64(t1, t2));
    let jl_bits = JL_LEMMA_ERROR_LOG2 * reps;
    let jl_per_round = if jl_bits >= SOUNDNESS_UNIT_LOG2 { 1 } else { 1u128 << (SOUNDNESS_UNIT_LOG2 - jl_bits) };
    let d0 = 3 * cfg.kappa_0 as u128 + 162;
    // `p^3 >= 2^180`: `D^3 / p^3 <= D^3 2^-180 = D^3 2^-20` units.
    let trace_round0 = (d0 * d0 * d0).div_ceil(1 << 20);
    let trace_later = k - 1;
    let gamma = k;
    let alpha = k;
    let gf320_batch = 1;
    let rs_deg = 319 + 2 * (n - 7);
    SlbSoundnessTerms {
        row_fold,
        outer_fold,
        jl: k * jl_per_round,
        trace_round0,
        trace_later,
        gamma,
        alpha,
        gf320_batch,
        ring_switch: rs_deg.div_ceil(4),
    }
}

/// `true` iff the union bound of [`slb_soundness_terms`] is strictly below `2^-128`.
pub const fn slb_soundness_below_2_128(tier: SecurityTier, cfg: SlbSoundnessConfig) -> bool {
    slb_soundness_terms(tier, cfg).total() < SOUNDNESS_BUDGET_UNITS_128
}

/// The covered `SLB1` `Standard128` envelope meets `2^-128` (checked at compile time).
const _: () = assert!(slb_soundness_below_2_128(SecurityTier::Standard128, SlbSoundnessConfig::WORST));

/// Maximum `LNP-Lite` `OuterLab` tail rounds covered by the `SLBZ` v2 soundness envelope.
pub const SLBZ_V2_TAIL_ROUNDS_MAX: usize = 6;
/// Maximum coprocessor mask queries covered by the `SLBZ` v2 soundness envelope.
pub const SLBZ_V2_MASK_QUERIES_MAX: usize = 1 << 20;

/// Structural parameters of one `SLBZ` v2 (`LNP-Lite` + `OuterLab` tail) opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbzV2SoundnessConfig {
    /// Rounds `k_tail` of `LnpLiteShape::tail_plan`.
    pub tail_rounds: usize,
    /// Hypercube dimension `N` (`GF(2^320)` masked batching + `N - 7` ring-switch rounds).
    pub bit_vars: usize,
    /// Tier-0 `R_243` Module-SIS rank `kappa_0` (`3 kappa_0` CRT + `162` parity trace relations).
    pub kappa_0: usize,
    /// Number of independent `F_p` trace masks in `LnpLiteShape::lambda` (`3` for `Standard128`, `2` for `Everyday80`).
    pub lambda: usize,
    /// Number of coprocessor `MaskBank` sparse queries batched via `(chi_mask, eta_mask)`.
    pub mask_queries: usize,
}

impl SlbzV2SoundnessConfig {
    /// Worst-case `SLBZ` v2 `Standard128` envelope; every term is monotone in each field (except `lambda`, which is antitone).
    pub const WORST_STD128: Self = Self {
        tail_rounds: SLBZ_V2_TAIL_ROUNDS_MAX,
        bit_vars: SLB_BIT_VARS_MAX,
        kappa_0: SLB_KAPPA0_MAX,
        lambda: 3,
        mask_queries: SLBZ_V2_MASK_QUERIES_MAX,
    };
}

/// Every soundness-error term of an `SLBZ` v2 (`LNP-Lite` + `OuterLab` tail) opening, each an
/// exact upper bound in units of `2^-160`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbzV2SoundnessTerms {
    /// Front-end Tier-0 row fold: 1 challenge draw (0 nonce grinding) conditioned on the public
    /// spectral-norm set `C_tuple` (`Pr[C_tuple] >= 1/2`), giving `<= 2 / |C_243|`.
    pub row_fold: u128,
    /// Front-end `kappa_1, mu_1, mu_2` combination over `GF(2^162)`: `320 / 2^162`.
    pub row_fold_zk_comb: u128,
    /// Masked `GF(2^320)` claim batching (`(2^64 + 2N + 2) / 2^320`).
    pub gf320_batch: u128,
    /// Coprocessor `MaskBank` batching over `GF(2^320)`: `(mask_queries + 1) / 2^320`.
    pub mask_batch: u128,
    /// Masked `GF(2^162)` ring-switch (`(319 + 2(N - 7) + 2) / 2^162`).
    pub ring_switch: u128,
    /// `zk_w1_statement`: `JL_COPIES = 3` independent CRT+parity trace checks (`((3 kappa_0 + 162) / p)^3`)
    /// plus `alpha0` linear commitment batching (`1 / p^70`).
    pub crt_parity_traces: u128,
    /// `LNP-Lite` masked degree-2 opening challenge `c in C_{t1, t2}`: `2 / |C_{t1, t2}|`.
    pub lnp_opening_chal: u128,
    /// `LNP-Lite` Step 1 modular JL (`reps` independent projections): `(2^-128)^reps`.
    pub lnp_step1_jl: u128,
    /// `LNP-Lite` Step 2 shifted `l_inf` projection (`256` rows): `2^-256`.
    pub lnp_step2_proj: u128,
    /// `LNP-Lite` trace aggregation (`lambda` independent `F_p` trace masks): `p^(-lambda)`.
    pub lnp_trace_agg: u128,
    /// `LNP-Lite` `nu` relation batching over `GF(p^70)`: `1 / p^70`.
    pub lnp_nu_batch: u128,
    /// `LNP-Lite` tail `rho` batching over `GF(p^70)`: `1 / p^70`.
    pub tail_rho_batch: u128,
    /// `LNP-Lite` `tail_plan` `OuterLab` fold rounds: `k_tail * 2 * T / |C_{t1, t2}|`.
    pub tail_outer_fold: u128,
    /// `LNP-Lite` `tail_plan` `OuterLab` JL rounds: `k_tail * (2^-128)^reps`.
    pub tail_jl: u128,
    /// `LNP-Lite` `tail_plan` per-round trace (`p^-3`), `gamma` (`p^-3`), and `alpha` (`p^-70`).
    pub tail_trace_gamma_alpha: u128,
}

impl SlbzV2SoundnessTerms {
    pub const fn total(&self) -> u128 {
        self.row_fold
            + self.row_fold_zk_comb
            + self.gf320_batch
            + self.mask_batch
            + self.ring_switch
            + self.crt_parity_traces
            + self.lnp_opening_chal
            + self.lnp_step1_jl
            + self.lnp_step2_proj
            + self.lnp_trace_agg
            + self.lnp_nu_batch
            + self.tail_rho_batch
            + self.tail_outer_fold
            + self.tail_jl
            + self.tail_trace_gamma_alpha
    }
}

/// Exact union bound over every soundness-error event of an `SLBZ` v2 (`LNP-Lite` + `OuterLab` tail)
/// opening at `tier`, in units of `2^-160` (each term rounded up).
pub const fn slbz_v2_lnp_lite_soundness_terms(
    tier: SecurityTier,
    cfg: SlbzV2SoundnessConfig,
) -> SlbzV2SoundnessTerms {
    let k_tail = cfg.tail_rounds as u128;
    let n = cfg.bit_vars as u128;
    assert!(k_tail >= 1 && n >= 7 && cfg.lambda >= 1);
    let (t1, t2) = tier.chal71_split_params();
    let card_c71_shr64 = chal71_split_card_shr64(t1, t2);
    let reps = tier.jl_reps() as u32;
    let jl_bits = JL_LEMMA_ERROR_LOG2 * reps;
    let jl_unit = if jl_bits >= SOUNDNESS_UNIT_LOG2 { 1 } else { 1u128 << (SOUNDNESS_UNIT_LOG2 - jl_bits) };

    // Front-end: 1 draw (0 nonce grinding), conditioned on public spectral set (`Pr >= 1/2`): `<= 2 / |C_243|`.
    let row_fold = units_over_card(2, chal243_card_shr64());
    // `320 / 2^162 = 80 * 2^-160`.
    let row_fold_zk_comb = 320u128.div_ceil(4);
    let gf320_batch = 1;
    // `(mask_queries + 1) / 2^320 <= 1` unit of `2^-160` for every `usize` (`mask_queries < 2^64`).
    let _ = cfg.mask_queries;
    let mask_batch = 1u128;
    let rs_deg = 319 + 2 * (n - 7) + 2;
    let ring_switch = rs_deg.div_ceil(4);

    // `zk_w1_statement`: `((3 * kappa_0 + 162) / p)^3` (`p >= 2^60`) + `1 / p^70` (`alpha0`).
    let d0 = 3 * cfg.kappa_0 as u128 + 162;
    let crt_parity_traces = (d0 * d0 * d0).div_ceil(1 << 20) + 1;

    // `LNP-Lite` terms.
    let lnp_opening_chal = units_over_card(2, card_c71_shr64);
    let lnp_step1_jl = jl_unit;
    let lnp_step2_proj = 1; // `2^-256 < 2^-160`
    // Exact `ceil(2^160 / p^lambda)`:
    // - `lambda >= 3`: `p^3 > 2^182 > 2^160`, so `1` unit;
    // - `lambda == 2`: `p^2 ~ 2^121.98`, `floor(p^2 / 2^64)` -> `ceil(2^96 / floor(p^2 / 2^64))` (~`2^38.02` units > `2^32`!);
    // - `lambda == 1`: `p ~ 2^60.99`, `ceil(2^160 / p) > 2^99`.
    let lnp_trace_agg = if cfg.lambda >= 3 {
        1
    } else if cfg.lambda == 2 {
        let p_sq_shr64 = ((P as u128) * (P as u128)) >> 64;
        (1u128 << 96).div_ceil(p_sq_shr64)
    } else {
        1u128 << 100
    };
    let lnp_nu_batch = 1;
    let tail_rho_batch = 1;

    // `LNP-Lite` `OuterLab` tail terms.
    let tail_outer_fold = units_over_card(k_tail * 2 * tier.fold_max_trials() as u128, card_c71_shr64);
    let tail_jl = k_tail * jl_unit;
    let tail_trace_gamma_alpha = 3 * k_tail;

    SlbzV2SoundnessTerms {
        row_fold,
        row_fold_zk_comb,
        gf320_batch,
        mask_batch,
        ring_switch,
        crt_parity_traces,
        lnp_opening_chal,
        lnp_step1_jl,
        lnp_step2_proj,
        lnp_trace_agg,
        lnp_nu_batch,
        tail_rho_batch,
        tail_outer_fold,
        tail_jl,
        tail_trace_gamma_alpha,
    }
}

/// `true` iff the exact `SLBZ` v2 `LNP-Lite` union bound is strictly below `2^-128`.
pub const fn slbz_v2_soundness_below_2_128(tier: SecurityTier, cfg: SlbzV2SoundnessConfig) -> bool {
    slbz_v2_lnp_lite_soundness_terms(tier, cfg).total() < SOUNDNESS_BUDGET_UNITS_128
}

/// The covered `SLBZ` v2 `Standard128` envelope meets `2^-128` (checked at compile time).
const _: () = assert!(slbz_v2_soundness_below_2_128(
    SecurityTier::Standard128,
    SlbzV2SoundnessConfig::WORST_STD128
));

/// Least Module-SIS rank `kappa >= min_rank` over `Z_{p61}[X] / Phi_71(X)` at which the
/// geometry-adjusted lift norm `sqrt(beta_sq * 71^(1/70))` satisfies `tier`'s Core-SVP
/// root-Hermite bound (`delta_0 <= 1.0045` for `Everyday80`, `delta_0 <= 1.003409` for `Standard128`).
///
/// Uses a conservative 1/16-bit integer upper bound on `log2(beta)` and `log2(p61) >= 60.98`:
/// never returns a rank below the real-valued Core-SVP criterion.
pub const fn sis_rank_ring71_for_tier(beta_sq: u128, min_rank: usize, tier: SecurityTier) -> usize {
    let geo_sq = match geometry_scaled_71(beta_sq) {
        Some(v) => v,
        None => u128::MAX,
    };
    let lb8 = ceil_log2_x8(if geo_sq < 1 { 1 } else { geo_sq });
    // `log2(beta) <= lb8 / 16`, so `(log2 beta)^2 <= lb8^2 / 256`.
    let num = lb8 * lb8 * 100 * 10_000_000;
    let den = 256 * 4 * DEG71 as u128 * 6098 * tier.max_delta0_log2_x10m();
    let k = num.div_ceil(den) as usize;
    if k > min_rank { k } else { min_rank }
}

/// Least Module-SIS rank `kappa >= min_rank` over `Z_{p61}[X] / Phi_71(X)` for the default
/// [`SecurityTier::Everyday80`] profile (`delta_0 <= 1.0045`, `beta = 335` -> `97.8b` cl /
/// `86.1b` qu Core-SVP). Use [`sis_rank_ring71_for_tier`] with [`SecurityTier::Standard128`] for
/// `delta_0 <= 1.003409` (`beta = 499` -> `128.2b` quantum CL21 Core-SVP).
pub const fn sis_rank_ring71(beta_sq: u128, min_rank: usize) -> usize {
    sis_rank_ring71_for_tier(beta_sq, min_rank, SecurityTier::Everyday80)
}

/// Least Module-SIS rank `kappa >= min_rank` over a power-of-two cyclotomic ring
/// `Z_q[X] / (X^degree + 1)` (canonical-embedding geometry factor = `1`, orthogonal scaling)
/// achieving `tier`'s BKZ Core-SVP bound (`delta_0 <= 1.0045` for `Everyday80`,
/// `delta_0 <= 1.003409` for `Standard128`). `log2_q_x100` is a conservative lower bound on
/// `100 * log2(q)` (e.g., `4499` for `q_45 = 2^45 - 591`, `4899` for `q_49 = 2^49 - 2911`).
pub const fn sis_rank_pow2_for_tier(
    beta_sq: u128,
    degree: usize,
    log2_q_x100: u128,
    min_rank: usize,
    tier: SecurityTier,
) -> usize {
    let lb8 = ceil_log2_x8(if beta_sq < 1 { 1 } else { beta_sq });
    let num = lb8 * lb8 * 100 * 10_000_000;
    let den = 256 * 4 * degree as u128 * log2_q_x100 * tier.max_delta0_log2_x10m();
    let k = num.div_ceil(den) as usize;
    if k > min_rank { k } else { min_rank }
}

/// Exact floating-point root-Hermite factor `delta_0` for `Z_q[X] / (X^degree + 1)` at lift norm
/// `sqrt(beta_sq)` and Module-SIS rank `kappa`.
#[cfg(feature = "std")]
pub fn root_hermite_delta0_pow2(beta_sq: u128, kappa: usize, degree: usize, q: u64) -> f64 {
    let beta = (beta_sq as f64).sqrt();
    let lb = beta.max(1.0).log2();
    2.0f64.powf((lb * lb) / (4.0 * kappa as f64 * degree as f64 * (q as f64).log2()))
}

/// Exact floating-point root-Hermite factor `delta_0` for `Phi_71` at lift norm `sqrt(beta_sq)`
/// and Module-SIS rank `kappa` (including the `71^(1/140)` canonical-embedding geometry factor).
#[cfg(feature = "std")]
pub fn root_hermite_delta0_ring71(beta_sq: u128, kappa: usize) -> f64 {
    let geo = 71.0f64.powf(1.0 / 140.0);
    let beta = (beta_sq as f64).sqrt() * geo;
    let lb = beta.max(1.0).log2();
    2.0f64.powf((lb * lb) / (4.0 * kappa as f64 * DEG71 as f64 * (P as f64).log2()))
}

const _: () = assert!(P % IDX71 as u64 != 1);

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;

    #[test]
    fn balanced_digit_extrema_reconstruct_for_all_supported_widths() {
        for bits in 2..=62 {
            let (digits, bound) = exact_decomp_params(bits);
            let half = 1i64 << (bits - 1);
            for x in [-(HALF_P as i64), HALF_P as i64, -half, half, half + 1, -1, 0] {
                if x.unsigned_abs() > HALF_P as u64 { continue; }
                let mut cur = x;
                let mut norm = 0;
                let mut decoded = 0i128;
                for i in 0..digits {
                    let (d, next) = digit_pow2(cur, bits);
                    decoded += (d as i128) << (i * bits as usize);
                    norm += (d as i128 * d as i128) as u128;
                    cur = next;
                }
                assert_eq!((cur, decoded), (0, x as i128));
                assert!(norm <= bound);
            }
        }
    }

    #[test]
    #[should_panic(expected = "balanced digit width")]
    fn reject_nonterminating_binary_decomposition() {
        let _ = exact_decomp_params(1);
    }

    fn random(rng: &mut SplitMix64) -> Ring71Coeff {
        Ring71Coeff(core::array::from_fn(|_| rng.fp()))
    }

    fn short(rng: &mut SplitMix64, bound: i64) -> Ring71Coeff {
        Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound))
    }

    #[test]
    fn sbf_high_half_and_shoup_match_wide_products() {
        let boundary = [0, 1, u32::MAX as u64, 1 << 32, P - 1, P, 2 * P, 4 * P - 1,
                        1 << 63, u64::MAX - 1, u64::MAX];
        let check = |x: u64, y: u64| {
            assert_eq!(mul_high_limbs(x, y), ((x as u128 * y as u128) >> 64) as u64);
            let (x, w) = (x % (4 * P), y % P);
            let q = mul_high_limbs(x, shoup_precomp(w));
            let v = x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(P));
            assert!(v < TWO_P);
            assert_eq!(v % P, ((x as u128 * w as u128) % P as u128) as u64);
        };
        for x in boundary {
            for y in boundary { check(x, y); }
        }
        let mut rng = SplitMix64::new(0x7171_5bf);
        for _ in 0..65536 { check(rng.next_u64(), rng.next_u64()); }
    }

    #[test]
    fn order_of_p61_mod_71_is_70() {
        let mut x = 1u64;
        let p = P % IDX71 as u64;
        for k in 1..=70u64 {
            x = x * p % IDX71 as u64;
            assert_eq!(x == 1, k == 70, "p61^{k} mod 71");
        }
    }

    #[test]
    fn ntt_product_matches_schoolbook_and_ring_laws_hold() {
        let mut rng = SplitMix64::new(71);
        for _ in 0..40 {
            let (a, b, c) = (random(&mut rng), random(&mut rng), random(&mut rng));
            assert_eq!(a.mul(&b), a.mul_schoolbook(&b));
            assert_eq!(a.mul(&b), b.mul(&a));
            assert_eq!(a.mul(&b).mul(&c), a.mul(&b.mul(&c)));
            assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
            assert_eq!(a.mul(&Ring71Coeff::one()), a);
            assert_eq!(a.to_ntt().to_coeff(), a);
        }
        // `X^71 = 1` and `1 + X + ... + X^70 = 0` in the ring.
        let mut x = [Fp::ZERO; DEG71];
        x[1] = Fp::ONE;
        let x = Ring71Coeff(x);
        let mut pw = Ring71Coeff::one();
        let mut sum = Ring71Coeff::ZERO;
        for _ in 0..IDX71 {
            sum = sum.add(&pw);
            pw = pw.mul(&x);
        }
        assert_eq!(pw, Ring71Coeff::one());
        assert!(sum.is_zero());
    }

    fn crt_mul(a: &Ring71Coeff, b: &Ring71Coeff) -> Ring71Coeff {
        let (x, y) = (crt_forward(&a.0), crt_forward(&b.0));
        crt_reduce(&core::array::from_fn(|i| x[i] * y[i]))
    }

    #[test]
    fn crt_product_matches_schoolbook() {
        let mut rng = SplitMix64::new(171);
        for _ in 0..40 {
            let (a, b) = (random(&mut rng), random(&mut rng));
            assert_eq!(crt_mul(&a, &b), a.mul_schoolbook(&b));
            assert_eq!(crt_reduce(&crt_forward(&a.0)), a);
        }
        // The extreme degrees: `X^69 * X^69 = X^138` and the all-ones element squared.
        let mut x69 = [Fp::ZERO; DEG71];
        x69[69] = Fp::ONE;
        let x69 = Ring71Coeff(x69);
        assert_eq!(crt_mul(&x69, &x69), x69.mul_schoolbook(&x69));
        let ones = Ring71Coeff([Fp::ONE; DEG71]);
        assert_eq!(crt_mul(&ones, &ones), ones.mul_schoolbook(&ones));
        let neg = Ring71Coeff([-Fp::ONE; DEG71]);
        assert_eq!(crt_mul(&neg, &ones), neg.mul_schoolbook(&ones));
    }

    #[test]
    fn crt_sum_of_products_reduces_once() {
        let mut rng = SplitMix64::new(172);
        let mut acc = [Fp::ZERO; CRT71_LEN];
        let mut want = Ring71Coeff::ZERO;
        for _ in 0..100 {
            let (a, b) = (random(&mut rng), random(&mut rng));
            let (x, y) = (crt_forward(&a.0), crt_forward(&b.0));
            for i in 0..CRT71_LEN {
                acc[i] += x[i] * y[i];
            }
            want = want.add(&a.mul_schoolbook(&b));
        }
        assert_eq!(crt_reduce(&acc), want);
    }

    /// The coset slots carry the product's top: with them zeroed (only `X^128 - 1`, degree
    /// 128 < 139), the product `X^69 * X^69 = X^138` wraps to `X^10` and is reduced wrongly.
    #[test]
    fn crt_without_the_coset_slots_gets_x69_squared_wrong() {
        let mut x69 = [Fp::ZERO; DEG71];
        x69[69] = Fp::ONE;
        let x = crt_forward(&x69);
        let mut prod: [Fp; CRT71_LEN] = core::array::from_fn(|i| x[i] * x[i]);
        let right = crt_reduce(&prod);
        assert_eq!(right, Ring71Coeff(x69).mul_schoolbook(&Ring71Coeff(x69)));
        for s in &mut prod[CRT71_LO..] {
            *s = Fp::ZERO;
        }
        assert_ne!(crt_reduce(&prod), right);
    }

    /// The certificate `lean/Dsig/Crypto/Ring71CrtData.lean` checked by `Dsig.Crypto.Ring71Crt`:
    /// the points `x_s = crt_forward(X)[s]` and the columns `col_s = crt_reduce(e_s)`.
    fn crt_certificate() -> (Vec<u64>, Vec<[u64; DEG71]>) {
        let mut x = [Fp::ZERO; DEG71];
        x[1] = Fp::ONE;
        let pts: Vec<Fp> = crt_forward(&x).to_vec();
        // The slot order the module documents: `w_128^s`, then `w_2048 w_16^(s - 128)`.
        let (w128, w16, g) = (Fp::two_adic_generator(7), Fp::two_adic_generator(4), Fp::two_adic_generator(11));
        for s in 0..CRT71_LEN {
            let want = if s < CRT71_LO { w128.pow(s as u64) } else { g * w16.pow((s - CRT71_LO) as u64) };
            assert_eq!(pts[s], want, "slot {s}");
        }
        // The forward map is the evaluation at the points: on the basis `X^i`, slot `s` is `x_s^i`.
        for i in 0..DEG71 {
            let mut e = [Fp::ZERO; DEG71];
            e[i] = Fp::ONE;
            let v = crt_forward(&e);
            for s in 0..CRT71_LEN {
                assert_eq!(v[s], pts[s].pow(i as u64), "crt_forward(X^{i})[{s}]");
            }
        }
        let cols = (0..CRT71_LEN)
            .map(|s| {
                let mut e = [Fp::ZERO; CRT71_LEN];
                e[s] = Fp::ONE;
                crt_reduce(&e).0.map(|c| c.value())
            })
            .collect();
        (pts.iter().map(|p| p.value()).collect(), cols)
    }

    fn crt_certificate_lean() -> String {
        let (pts, cols) = crt_certificate();
        let join = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        let mut out = String::from(
            "/-!\n# `Dsig.Crypto.Ring71CrtData` — the 144-slot evaluation circuit of `ring71.rs`\n\n\
             Generated by `ring71::tests::crt_certificate_is_the_lean_data` \
             (`RING71_CRT_WRITE=1` rewrites it).\n\
             `crt71Pts[s] = crt_forward(X)[s]`; `crt71Cols[s] = crt_reduce(e_s)`, 70 coefficients.\n-/\n\n\
             namespace Dsig.BinField\n\n",
        );
        out += &format!("def crt71Pts : List Nat := [{}]\n\n", join(&pts));
        // One definition per column: a single 144 x 70 literal nests past the elaborator's
        // recursion depth.
        for (s, c) in cols.iter().enumerate() {
            out += &format!("def crt71Col{s} : List Nat := [{}]\n", join(c));
        }
        let names: Vec<String> = (0..cols.len()).map(|s| format!("crt71Col{s}")).collect();
        out += &format!("\ndef crt71Cols : List (List Nat) := [{}", names.join(", "));
        out += "]\n\nend Dsig.BinField\n";
        out
    }

    /// Pins `crt_forward` and `crt_reduce` to the data the Lean kernel checks. Both maps are
    /// `F_p`-linear (compositions of NTTs, scalings and sums), so their values on a basis
    /// determine them: `crt_forward` on `X^i` (in `crt_certificate`) and `crt_reduce` on `e_s`.
    #[test]
    fn crt_certificate_is_the_lean_data() {
        let want = crt_certificate_lean();
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Crypto/Ring71CrtData.lean");
        if std::env::var_os("RING71_CRT_WRITE").is_some() {
            std::fs::write(path, &want).unwrap();
        }
        let have = std::fs::read_to_string(path).expect("lean/Dsig/Crypto/Ring71CrtData.lean");
        assert!(have == want, "Ring71CrtData.lean differs from crt_forward / crt_reduce; RING71_CRT_WRITE=1 regenerates");
    }

    #[test]
    fn dot_matches_the_sum_of_products() {
        let mut rng = SplitMix64::new(72);
        let a: Vec<Ring71Coeff> = (0..100).map(|_| random(&mut rng)).collect();
        let b: Vec<Ring71Coeff> = (0..100).map(|_| random(&mut rng)).collect();
        let want = a.iter().zip(&b).fold(Ring71Coeff::ZERO, |acc, (x, y)| acc.add(&x.mul_schoolbook(y)));
        let an: Vec<Ring71Ntt> = a.iter().map(Ring71Coeff::to_ntt).collect();
        let bn: Vec<Ring71Ntt> = b.iter().map(Ring71Coeff::to_ntt).collect();
        assert_eq!(dot71(&an, &bn), want);
    }

    #[test]
    fn expansion_factor_two() {
        let mut rng = SplitMix64::new(73);
        let mut tr = Transcript::new(b"ring71-test");
        for i in 0..200u32 {
            let c = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), TIER_WEIGHT71);
            let u = short(&mut rng, 2047);
            let prod = c.mul(&u);
            assert!(prod.norm_inf() as u128 <= 2 * c.norm_l1() * u.norm_inf() as u128);
        }
    }

    #[test]
    fn every_nonzero_element_is_invertible() {
        let mut rng = SplitMix64::new(74);
        for _ in 0..20 {
            let a = random(&mut rng);
            assert_eq!(a.mul(&a.inverse().unwrap()), Ring71Coeff::one());
        }
        // Differences of distinct challenges are units, as in any field.
        let mut tr = Transcript::new(b"ring71-test");
        for i in 0..20u32 {
            let c1 = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), FOLD_WEIGHT71);
            let c2 = sample_challenge71(&mut tr, b"t", &(i + 100).to_le_bytes(), FOLD_WEIGHT71);
            let d = c1.sub(&c2);
            assert!(!d.is_zero());
            assert_eq!(d.mul(&d.inverse().unwrap()), Ring71Coeff::one());
        }
        assert!(Ring71Coeff::ZERO.inverse().is_none());
    }

    #[test]
    fn challenges_have_the_stated_shape_and_set_sizes() {
        let mut tr = Transcript::new(b"ring71-test");
        for (w, min_bits) in [(TIER_WEIGHT71, 130.0), (FOLD_WEIGHT71, 134.5)] {
            assert!(challenge_set_log2(w) >= min_bits, "{} < {min_bits}", challenge_set_log2(w));
            for i in 0..50u32 {
                let c = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), w);
                let cs = c.centered();
                assert_eq!(cs.iter().filter(|&&v| v != 0).count(), w);
                assert!(cs.iter().all(|&v| v.abs() <= 2));
            }
        }
    }

    #[test]
    fn wire_roundtrip_and_non_canonical_encodings() {
        let mut rng = SplitMix64::new(75);
        let a = random(&mut rng);
        let w = a.to_wire_bytes();
        assert_eq!(Ring71Coeff::from_wire_bytes(&w), Some(a));
        let mut pad = w;
        pad[RING71_WIRE_BYTES - 1] |= 0x80;
        assert!(Ring71Coeff::from_wire_bytes(&pad).is_none());
        let mut big = [0u8; RING71_WIRE_BYTES];
        big[..8].copy_from_slice(&((1u64 << 61) - 1).to_le_bytes());
        assert!(Ring71Coeff::from_wire_bytes(&big).is_none());
    }

    /// The shipped ring has fold challenges whose difference is a zero divisor; this ring does not.
    ///
    /// `D` has 18 coefficients `+-1` and vanishes at one NTT slot of `X^64 + 1` modulo `p61` (found by
    /// lattice reduction of `{d : d(r) = 0}` for a primitive 128th root `r`, a lattice of
    /// determinant `p61` in dimension 64, so it has vectors of length about 2). Splitting its
    /// support between two weight-16 `+-1` challenges `x` and `x'` with seven common coefficients
    /// gives two valid `LaBRADOR` fold challenges of the shipped ring (`sample_fold_challenge`'s
    /// set: 16 coefficients `+-1`, units) with `x - x' = D` a zero divisor. A two-transcript
    /// extractor that divides by `x - x'` fails for that pair, and an error supported on that slot
    /// is invisible to it. In `Z_p61[X] / Phi_71` every difference of distinct challenges is a unit
    /// (`every_nonzero_element_is_invertible`; `Dsig.Crypto.Phi71Field` for the field itself).
    #[test]
    fn regression_the_shipped_ring_has_challenge_pairs_with_a_zero_divisor_difference() {
        use crate::ring64::{RING_DIM, Ring64Coeff};
        const D: [i64; RING_DIM] = [0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0];
        let support: Vec<usize> = (0..RING_DIM).filter(|&k| D[k] != 0).collect();
        let free: Vec<usize> = (0..RING_DIM).filter(|&k| D[k] == 0).collect();
        assert_eq!(support.len(), 18);
        let (mut x, mut y) = ([0i64; RING_DIM], [0i64; RING_DIM]);
        for (n, &k) in support.iter().enumerate() {
            if n % 2 == 0 { x[k] = D[k] } else { y[k] = -D[k] }
        }
        for &k in &free[..7] {
            x[k] = 1;
            y[k] = 1;
        }
        let (xr, yr) = (Ring64Coeff::from_signed(x), Ring64Coeff::from_signed(y));
        for c in [&xr, &yr] {
            assert_eq!(c.norm_l1(), 16, "weight-16 +-1 challenge");
            assert_eq!(c.norm_inf(), 1);
            assert!(c.to_ntt().is_unit(), "in the unit-filtered challenge set");
        }
        let diff = xr.to_ntt().sub(&yr.to_ntt());
        assert_eq!(diff.to_coeff(), Ring64Coeff::from_signed(D));
        assert!(!diff.is_unit(), "x - x' is a zero divisor");
        assert!(diff.0.iter().any(|&s| s == Fp::ZERO));
        assert_ne!(xr, yr);

        // One such pair in Phi_71: two weight-16 elements differ by a unit, as every pair does in a field.
        let mut a = [0i64; DEG71];
        let mut b = [0i64; DEG71];
        for k in 0..16 {
            a[k] = 1;
            b[k + 9] = 1;
        }
        let d71 = Ring71Coeff::from_signed(&a).sub(&Ring71Coeff::from_signed(&b));
        assert_eq!(d71.mul(&d71.inverse().unwrap()), Ring71Coeff::one());
    }

    #[test]
    fn mul_deg2_matches_schoolbook() {
        let mut rng = SplitMix64::new(0x5eed_d271);
        for _ in 0..100 {
            let c = Ring71Coeff(core::array::from_fn(|_| rng.fp()));
            let g = [rng.fp(), rng.fp(), rng.fp()];
            let mut g_full = [Fp::ZERO; DEG71];
            g_full[..3].copy_from_slice(&g);
            assert_eq!(mul_deg2_71(&c, &g), c.mul_schoolbook(&Ring71Coeff(g_full)));
        }
    }

    #[test]
    fn phi71_operator_norm_exceeds_l1_and_respects_op2_ceil() {
        // Exact integer proof check: 70 * ||c||_2^2 = 4480 <= 67^2, and 46 + 67 = 113.
        let red_ceil = CHAL71_OP2_CEIL - CHAL71_L1;
        assert_eq!(CHAL71_OP2_CEIL, 113);
        assert!(DEG71 as u64 * CHAL71_L2_SQ <= red_ceil * red_ceil);

        // For every random c in C_{28, 9}, aligning u_j = c_{70 - j} (j = 1..69) maximizes h_70,
        // demonstrating ||c * u mod Phi_71||_2 > 46 * ||u||_2 while strictly <= 113 * ||u||_2.
        let mut tr = Transcript::new(b"phi71-op2-test");
        for i in 0..32u32 {
            let c = sample_chal71_28_9(&mut tr, b"chal", &i.to_le_bytes());
            let cs = c.centered();
            let mut us = [0i64; DEG71];
            for j in 1..DEG71 {
                us[j] = cs[IDX71 - 1 - j];
            }
            let u = Ring71Coeff::from_signed(&us);
            let prod = c.mul(&u).centered();
            let u_sq: u128 = us.iter().map(|&v| (v * v) as u128).sum();
            let p_sq: u128 = prod.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
            assert!(
                p_sq > (CHAL71_L1 as u128) * (CHAL71_L1 as u128) * u_sq,
                "expected Phi_71 reduction to exceed cyclic L1=46 bound on challenge {i}"
            );
            assert!(
                p_sq <= (CHAL71_OP2_CEIL as u128) * (CHAL71_OP2_CEIL as u128) * u_sq,
                "Phi_71 product exceeded proven operator-norm ceiling 113 on challenge {i}"
            );
        }

        // Standard128 `C_{30, 11}`: exact integer check `70 * 74 = 5180 <= 72^2`, `52 + 72 = 124`.
        let red_std = CHAL71_STD128_OP2_CEIL - CHAL71_STD128_L1;
        assert_eq!(CHAL71_STD128_OP2_CEIL, 124);
        assert!(DEG71 as u64 * CHAL71_STD128_L2_SQ <= red_std * red_std);
        let log2_c_std = chal71_split_set_log2(CHAL71_STD128_T1, CHAL71_STD128_T2);
        assert!(log2_c_std > 137.6, "expected |C_{{30,11}}| > 2^137.6, got 2^{log2_c_std:.3}");
        assert_eq!(SecurityTier::Everyday80.bkz_blocksize(), 335);
        assert_eq!(SecurityTier::Everyday80.classical_core_svp_bits_x10(), 978);
        assert_eq!(SecurityTier::Everyday80.quantum_core_svp_bits_x10(), 861);
        for i in 0..32u32 {
            let c = sample_chal71_for_tier(&mut tr, b"chal-std128", &i.to_le_bytes(), SecurityTier::Standard128);
            let cs = c.centered();
            let mut n1 = 0usize;
            let mut n2 = 0usize;
            for &v in &cs {
                match v.abs() {
                    0 => {}
                    1 => n1 += 1,
                    2 => n2 += 1,
                    other => panic!("unexpected challenge coeff {other}"),
                }
            }
            assert_eq!((n1, n2), (CHAL71_STD128_T1, CHAL71_STD128_T2));
            let mut us = [0i64; DEG71];
            for j in 1..DEG71 {
                us[j] = cs[IDX71 - 1 - j];
            }
            let u = Ring71Coeff::from_signed(&us);
            let prod = c.mul(&u).centered();
            let u_sq: u128 = us.iter().map(|&v| (v * v) as u128).sum();
            let p_sq: u128 = prod.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
            assert!(p_sq <= (CHAL71_STD128_OP2_CEIL as u128) * (CHAL71_STD128_OP2_CEIL as u128) * u_sq);
        }
    }

    #[test]
    fn standard128_slb_union_bound_is_complete_and_below_2_minus_128() {
        // `floor(C(162, 46) / 2^64)` with `C(162, 46) = 65_861_204_304_078_999_596_003_272_585_035_025_125_600`,
        // `floor(|C_{30, 11}| / 2^64)` with `|C_{30, 11}| = 281_371_589_999_889_004_028_792_350_965_777_448_304_640`.
        let c243: u128 = 3_570_343_039_449_705_327_013;
        assert_eq!(chal243_card_shr64(), c243);
        let c30_11: u128 = 15_253_184_457_679_014_623_780;
        assert_eq!(chal71_split_card_shr64(CHAL71_STD128_T1, CHAL71_STD128_T2), c30_11);
        // Floating-point cross-check of the 2^64-truncated cardinalities.
        assert!(((chal243_card_shr64() as f64).log2() + 64.0 - 135.5966).abs() < 1e-3);
        let log2_c_std = chal71_split_set_log2(CHAL71_STD128_T1, CHAL71_STD128_T2);
        assert!(((c30_11 as f64).log2() + 64.0 - log2_c_std).abs() < 1e-3);

        let worst = slb_soundness_terms(SecurityTier::Standard128, SlbSoundnessConfig::WORST);
        assert_eq!(
            worst,
            SlbSoundnessTerms {
                row_fold: 1_420_200_341,
                outer_fold: 1_329_716_406,
                jl: 4,
                trace_round0: 17,
                trace_later: 3,
                gamma: 4,
                alpha: 4,
                gf320_batch: 1,
                ring_switch: 90,
            }
        );
        // `2_749_916_870 * 2^-160 = 2^-128.643 < 2^-128`.
        assert_eq!(worst.total(), 2_749_916_870);
        assert!(worst.total() < SOUNDNESS_BUDGET_UNITS_128);
        for k in 1..=OUTER_LAB_ROUNDS_MAX {
            for bit_vars in 7..=SLB_BIT_VARS_MAX {
                let cfg = SlbSoundnessConfig { outer_rounds: k, bit_vars, kappa_0: SLB_KAPPA0_MAX };
                let t = slb_soundness_terms(SecurityTier::Standard128, cfg);
                assert!(t.total() <= worst.total() && slb_soundness_below_2_128(SecurityTier::Standard128, cfg));
            }
        }
        // One JL projection per round (cited error `2^-128` each) breaks the budget; 64 `OuterLab`
        // fold trials would leave `4_079_633_275` units (`2^-128.074`), so `Standard128` uses 32.
        assert!(!slb_soundness_below_2_128(SecurityTier::Everyday80, SlbSoundnessConfig::WORST));
        let one_jl = worst.total() - worst.jl + OUTER_LAB_ROUNDS_MAX as u128 * (1u128 << 32);
        assert!(one_jl >= SOUNDNESS_BUDGET_UNITS_128);
        let trials_64 = worst.total() - worst.outer_fold
            + ((OUTER_LAB_ROUNDS_MAX as u128 * 2 * 64) << 96).div_ceil(c30_11);
        assert_eq!(trials_64, 4_079_633_275);
        assert_eq!(SecurityTier::Standard128.fold_max_trials(), 32);
        assert_eq!(SecurityTier::Standard128.jl_reps(), 2);
        assert_eq!(SecurityTier::Everyday80.fold_max_trials(), CHAL71_MAX_TRIALS);
        assert_eq!(SecurityTier::Everyday80.jl_reps(), 1);

        // Exact `SLBZ` v2 (`LNP-Lite` + `OuterLab` tail) union bound (`C-08`).
        let worst_v2 = slbz_v2_lnp_lite_soundness_terms(
            SecurityTier::Standard128,
            SlbzV2SoundnessConfig::WORST_STD128,
        );
        assert!(worst_v2.total() < SOUNDNESS_BUDGET_UNITS_128);
        assert!(worst_v2.lnp_opening_chal > 0 && worst_v2.tail_outer_fold > 0);
        // Everyday80 (`lambda = 2` -> `p^-2 ~ 2^-122`, plus 1-rep JL `2^-128`) MUST exceed `2^-128`.
        let ev80_v2 = slbz_v2_lnp_lite_soundness_terms(
            SecurityTier::Everyday80,
            SlbzV2SoundnessConfig { lambda: 2, ..SlbzV2SoundnessConfig::WORST_STD128 },
        );
        assert!(ev80_v2.lnp_trace_agg > SOUNDNESS_BUDGET_UNITS_128);
        assert!(!slbz_v2_soundness_below_2_128(
            SecurityTier::Everyday80,
            SlbzV2SoundnessConfig { lambda: 2, ..SlbzV2SoundnessConfig::WORST_STD128 },
        ));
    }

    #[test]
    fn ring71_conj_is_involutive_field_automorphism_with_trace_identity() {
        let mut rng = SplitMix64::new(0x71_c0_01);
        let rand = |rng: &mut SplitMix64| Ring71Coeff(core::array::from_fn(|_| rng.fp()));
        // `Tr(X^k) = 70` for `k = 0` and `-1` otherwise (the field trace character of `Q(zeta_71)`).
        for k in 0..DEG71 {
            let mut m = Ring71Coeff::ZERO;
            m.0[k] = Fp::ONE;
            assert_eq!(m.trace(), if k == 0 { Fp::new(70) } else { Fp::ZERO - Fp::ONE });
        }
        let x_pow = |e: usize| {
            let mut x = Ring71Coeff::ZERO;
            x.0[1] = Fp::ONE;
            let mut acc = Ring71Coeff::one();
            for _ in 0..e {
                acc = acc.mul_schoolbook(&x);
            }
            acc
        };
        // `sigma_{-1}(X) = X^70 = X^{-1}`.
        let mut x = Ring71Coeff::ZERO;
        x.0[1] = Fp::ONE;
        assert_eq!(x.conj(), x_pow(70));
        assert_eq!(x.conj().mul(&x), Ring71Coeff::one());
        for _ in 0..32 {
            let a = rand(&mut rng);
            let b = rand(&mut rng);
            assert_eq!(a.conj().conj(), a);
            assert_eq!(a.mul(&b).conj(), a.conj().mul(&b.conj()));
            assert_eq!(a.add(&b).conj(), a.conj().add(&b.conj()));
            assert_eq!(a.conj().trace(), a.trace());
        }
        // `Tr(x sigma_{-1}(y)) = 71 <x, y> - S(x) S(y)` on short and on uniform inputs.
        for round in 0..64 {
            let (x, y) = if round % 2 == 0 {
                let s = |rng: &mut SplitMix64| {
                    Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() % 7) as i64 - 3))
                };
                (s(&mut rng), s(&mut rng))
            } else {
                (rand(&mut rng), rand(&mut rng))
            };
            let dot = (0..DEG71).fold(Fp::ZERO, |acc, k| acc + x.0[k] * y.0[k]);
            assert_eq!(x.mul(&y.conj()).trace(), Fp::new(71) * dot - x.coeff_sum() * y.coeff_sum());
        }
        // Binary check: for `b` in `{0, 1}^70`, with the packing `E` (here one sum, `E = S(b)`), its
        // conjugate, `e* = S(E)` constant and `f = -S(E) X`:
        // `Tr(b * 71 sigma(b)) + Tr(E sigma(E)) + Tr(e* f) = 71^2 <b, b> = 71^2 S(b)`; a coefficient 2 breaks it.
        for flip in [false, true] {
            let mut b = Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() & 1) as i64));
            if flip {
                b.0[5] = Fp::new(2);
            }
            let sb = b.coeff_sum();
            let e_pack = Ring71Coeff::constant(sb);
            let e_star = Ring71Coeff::constant(e_pack.coeff_sum());
            let mut f = Ring71Coeff::ZERO;
            f.0[1] = Fp::ZERO - e_pack.coeff_sum();
            let lhs = b.mul(&b.conj().scale(Fp::new(71))).trace()
                + e_pack.mul(&e_pack.conj()).trace()
                + e_star.mul(&f).trace();
            assert_eq!(lhs == Fp::new(71 * 71) * sb, !flip);
        }
    }
}
