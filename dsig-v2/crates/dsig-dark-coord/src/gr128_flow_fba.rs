//! Galois Ring `GR(2^128, 5)` Threshold `RLWE mod 2^128` 256-Tick Monotone-Curve Dark Batch
//! Clearing + Sqrt-Free Integer Fenchel Dual Optimality Certificate (`@farkas_cert`).
//!
//! # Architecture
//!
//! 1. **Galois Ring `GR(2^128, 5) = Z_{2^128}[Y] / (Y^5 + Y^2 + 1)` ([`Gr128_5`]):**
//!    - Over `Z_{2^128}`, ordinary integer differences `x_i - x_j` are even half the time (zero
//!      divisors), preventing Shamir interpolation without `N!` scaling.
//!    - Because `Y^5 + Y^2 + 1` is irreducible over `GF(2)`, `GR(2^128, 5) / (2) ~= GF(2^5)`.
//!    - Lifting the 31 nonzero elements of `GF(2^5)` via repeated Frobenius (`t |-> t^32`, 26
//!      iterations mod `2^128`) produces the 31 nonzero Teichmuller evaluation points
//!      `alpha_1, ..., alpha_31` satisfying `alpha_i^31 = 1` and `alpha_i - alpha_j != 0 (mod 2)`
//!      for all `i != j` (and `alpha_i - 0 != 0 (mod 2)`).
//!    - Every unit in `GR(2^128, 5)` is inverted exactly via 7-step Hensel-Newton lifting
//!      `u_{s+1} = u_s * (2 - a * u_s)` starting from `GF(2^5)^{-1}`, enabling arbitrary `(t, N)`
//!      Shamir secret sharing (`N <= 31`) over `Z_{2^128}` with zero `N!` scaling, plus an exact
//!      2-adic valuation-peeling Berlekamp-Welch decoder that detects and corrects both unit and
//!      zero-divisor (high-bit) Byzantine share corruptions.
//!
//! 2. **1-Step Threshold `RLWE mod 2^128` over `R = Z_{2^128}[X] / (X^4096 + 1)`:**
//!    - Zero commit-reveal: traders submit a single encrypted monotone step demand/supply curve
//!      with message scaling `Delta = 2^80` (exact 48-bit unsigned aggregate demand capacity) and
//!      a non-interactive post-quantum `GR(2^128, 5)` VOLE-in-the-Head well-formedness proof
//!      ([`OrderWellFormednessProof`]) proving `b_k in {0, 1}`, monotonicity, `v_k = b_k * amount`,
//!      `0 <= amount <= note_balance`, bounded RLWE randomness `(u, e0, e1)`, and ciphertext
//!      consistency — cryptographically rejecting negative-wrap `u128::MAX` / `2^48 - X` spoofing.
//!    - The pool homomorphically sums ciphertexts `C_batch = sum_i C^{(i)}` without ever viewing
//!      individual orders.
//!    - Active quorum `S` (`|S| = t`) converts its `GR(2^128, 5)` Shamir shares into additive shares
//!      `s_tilde_j = pi_0(lambda_{S, j} * s_j)` and adds independent sub-Gaussian smudging noise
//!      (`sigma >= 2^52`, default `2^56`) per partial decryption `d_j = c_1 * s_tilde_j + e_smudge_j`,
//!      statistically hiding `e_batch` (`< 2^-40` TV, `> 64`-bit Renyi security) while staying far
//!      below the `2^79` rounding threshold.
//!
//! 3. **Hybrid Uniform Clearing + Sqrt-Free Integer Fenchel `@farkas_cert` ([`IntegerFarkasCert`]):**
//!    - Clears the decrypted aggregate curves `(D_buy[0..B], D_sell[0..B])` together with optional
//!      constant-product AMM pools `(R1, R2, gamma = n_i / d_i)` at the unique canonical price tick.
//!    - Emits and verifies a purely integer Fenchel dual optimality certificate checking
//!      `n_i * s_i^2 <= d_i * nu1 * nu2 * R1 * R2` (or exact deadzone inequalities) with zero
//!      floating-point operations and zero `sqrt` calls in verification.

use crate::Error;
use dsig_field::rng::XofRng;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use std::ops::{Add, Mul, Neg, Sub};
use std::sync::OnceLock;

/// RLWE ring degree `n = 4096` (`R = Z_{2^128}[X] / (X^4096 + 1)`).
pub const RLWE_N: usize = 4096;
/// Message scaling shift `Delta_msg = 2^80` (leaves 80 bits below message for noise + smudging).
pub const DELTA_SHIFT: u32 = 80;
/// Message scaling factor `2^80`.
pub const DELTA_MSG: u128 = 1u128 << DELTA_SHIFT;
/// Rounding midpoint `Delta_msg / 2 = 2^79`.
pub const ROUND_HALF: u128 = 1u128 << (DELTA_SHIFT - 1);
/// Plaintext slot bit-width `128 - 80 = 48` bits (max exact aggregate demand `2^48 - 1`).
pub const MSG_BITS: u32 = 128 - DELTA_SHIFT;
/// Maximum supported price ticks per order curve (`B <= 256`).
pub const MAX_TICKS: usize = 256;
/// Maximum custodian committee size over `GR(2^128, 5)` (`|GF(2^5) \ {0}| = 31`).
pub const MAX_CUSTODIANS: usize = 31;
/// Bit-width of individual order amounts and note balance bounds (`< 2^36`, leaving 12 bits for
/// up to `4096` max-sized orders without approaching `2^48`).
pub const AMOUNT_RANGE_BITS: usize = 36;
/// Default maximum single-order amount (`2^32`).
pub const DEFAULT_MAX_ORDER_AMOUNT: u64 = 1u64 << 32;
/// Default smudging noise log2 standard deviation (`56` bits: exceeds `52`-bit Renyi threshold
/// and achieves `< 2^-40` full-vector TV statistical hiding while summing to `< 2^64 << 2^79`).
pub const DEFAULT_SMUDGE_SIGMA_BITS: u32 = 56;
/// Default number of parallel `GR(2^128, 5)` VOLE-in-the-Head repetitions (`16` => `2^-80` linear
/// soundness and `< 2^-54` quadratic soundness; configurable up to `24` for `2^-82` quadratic).
pub const DEFAULT_VOLE_REPS: usize = 16;

// ===============================================================================================
// Section 1: GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1) & Galois Ring GR(2^128, 5)
// ===============================================================================================

/// Multiplicative inverse table in `GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1)` (`0` maps to `0`).
const GF32_INV: [u8; 32] = [
    0, 1, 18, 28, 9, 23, 14, 12, 22, 4, 25, 16, 7, 15, 6, 13, 11, 24, 2, 29, 30, 26, 8, 5, 17, 10,
    21, 31, 3, 19, 20, 27,
];

/// Multiply two elements of `GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1)` represented as 5-bit words.
#[inline]
pub const fn gf32_mul(a: u8, b: u8) -> u8 {
    let a = (a & 31) as u16;
    let b = (b & 31) as u16;
    let mut r = 0u16;
    let mut i = 0u32;
    while i < 5 {
        if ((b >> i) & 1) != 0 {
            r ^= a << i;
        }
        i += 1;
    }
    let mut bit = 8u32;
    while bit >= 5 {
        if ((r >> bit) & 1) != 0 {
            r ^= 0b100101u16 << (bit - 5);
        }
        bit -= 1;
    }
    (r & 31) as u8
}

/// Invert a nonzero element of `GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1)`.
#[inline]
pub const fn gf32_inv(a: u8) -> Option<u8> {
    let idx = (a & 31) as usize;
    if idx == 0 {
        None
    } else {
        Some(GF32_INV[idx])
    }
}

/// Element of the Galois ring `GR(2^128, 5) = Z_{2^128}[Y] / (Y^5 + Y^2 + 1)`.
///
/// Stored as `[c0, c1, c2, c3, c4]` representing `c0 + c1*Y + c2*Y^2 + c3*Y^3 + c4*Y^4 (mod 2^128)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gr128_5(pub [u128; 5]);

impl Gr128_5 {
    pub const ZERO: Self = Self([0, 0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    pub const TWO: Self = Self([2, 0, 0, 0, 0]);
    pub const Y: Self = Self([0, 1, 0, 0, 0]);

    /// Embed a scalar `c in Z_{2^128}` as the constant polynomial `[c, 0, 0, 0, 0]`.
    #[inline]
    pub const fn from_u128(c: u128) -> Self {
        Self([c, 0, 0, 0, 0])
    }

    /// Extract the constant term `pi_0(x) = c0 in Z_{2^128}` (`Z_{2^128}`-linear projection).
    #[inline]
    pub const fn const_term(self) -> u128 {
        self.0[0]
    }

    /// Reduce modulo `2` to a 5-bit element of `GF(2^5)`.
    #[inline]
    pub const fn mod2_bits(self) -> u8 {
        ((self.0[0] & 1) as u8)
            | (((self.0[1] & 1) as u8) << 1)
            | (((self.0[2] & 1) as u8) << 2)
            | (((self.0[3] & 1) as u8) << 3)
            | (((self.0[4] & 1) as u8) << 4)
    }

    /// Canonical binary lift of a 5-bit `GF(2^5)` element into `{0, 1}^5 subset GR(2^128, 5)`.
    #[inline]
    pub const fn from_bits5(bits: u8) -> Self {
        Self([
            (bits & 1) as u128,
            ((bits >> 1) & 1) as u128,
            ((bits >> 2) & 1) as u128,
            ((bits >> 3) & 1) as u128,
            ((bits >> 4) & 1) as u128,
        ])
    }

    /// True iff `self` is an invertible unit in `GR(2^128, 5)` (`self mod 2 != 0`).
    #[inline]
    pub const fn is_unit(self) -> bool {
        self.mod2_bits() != 0
    }

    /// Minimum 2-adic valuation across the 5 limbs (`128` iff `self == ZERO`).
    #[inline]
    pub const fn valuation2(self) -> u32 {
        let or_all = self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4];
        or_all.trailing_zeros()
    }

    /// Right-shift all 5 limbs by `shift` bits (used in 2-adic valuation peeling).
    #[inline]
    pub const fn shr_limbs(self, shift: u32) -> Self {
        if shift >= 128 {
            Self::ZERO
        } else {
            Self([
                self.0[0] >> shift,
                self.0[1] >> shift,
                self.0[2] >> shift,
                self.0[3] >> shift,
                self.0[4] >> shift,
            ])
        }
    }

    /// Uniform random element of `GR(2^128, 5)` sampled from `rng`.
    pub fn random(rng: &mut XofRng) -> Self {
        let mut c = [0u128; 5];
        for limb in &mut c {
            let lo = rng.next_u64() as u128;
            let hi = rng.next_u64() as u128;
            *limb = lo | (hi << 64);
        }
        Self(c)
    }

    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        Self([
            self.0[0].wrapping_add(rhs.0[0]),
            self.0[1].wrapping_add(rhs.0[1]),
            self.0[2].wrapping_add(rhs.0[2]),
            self.0[3].wrapping_add(rhs.0[3]),
            self.0[4].wrapping_add(rhs.0[4]),
        ])
    }

    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        Self([
            self.0[0].wrapping_sub(rhs.0[0]),
            self.0[1].wrapping_sub(rhs.0[1]),
            self.0[2].wrapping_sub(rhs.0[2]),
            self.0[3].wrapping_sub(rhs.0[3]),
            self.0[4].wrapping_sub(rhs.0[4]),
        ])
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        Self([
            self.0[0].wrapping_neg(),
            self.0[1].wrapping_neg(),
            self.0[2].wrapping_neg(),
            self.0[3].wrapping_neg(),
            self.0[4].wrapping_neg(),
        ])
    }

    #[inline]
    pub const fn scale_u128(self, s: u128) -> Self {
        Self([
            self.0[0].wrapping_mul(s),
            self.0[1].wrapping_mul(s),
            self.0[2].wrapping_mul(s),
            self.0[3].wrapping_mul(s),
            self.0[4].wrapping_mul(s),
        ])
    }

    /// Exact multiplication in `Z_{2^128}[Y] / (Y^5 + Y^2 + 1)`.
    ///
    /// Exact reduction identities over `Z`:
    /// - `Y^5 = -Y^2 - 1`
    /// - `Y^6 = -Y^3 - Y`
    /// - `Y^7 = -Y^4 - Y^2`
    /// - `Y^8 = -Y^3 + Y^2 + 1`
    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;

        let c0 = a[0].wrapping_mul(b[0]);
        let c1 = a[0].wrapping_mul(b[1]).wrapping_add(a[1].wrapping_mul(b[0]));
        let c2 = a[0]
            .wrapping_mul(b[2])
            .wrapping_add(a[1].wrapping_mul(b[1]))
            .wrapping_add(a[2].wrapping_mul(b[0]));
        let c3 = a[0]
            .wrapping_mul(b[3])
            .wrapping_add(a[1].wrapping_mul(b[2]))
            .wrapping_add(a[2].wrapping_mul(b[1]))
            .wrapping_add(a[3].wrapping_mul(b[0]));
        let c4 = a[0]
            .wrapping_mul(b[4])
            .wrapping_add(a[1].wrapping_mul(b[3]))
            .wrapping_add(a[2].wrapping_mul(b[2]))
            .wrapping_add(a[3].wrapping_mul(b[1]))
            .wrapping_add(a[4].wrapping_mul(b[0]));
        let c5 = a[1]
            .wrapping_mul(b[4])
            .wrapping_add(a[2].wrapping_mul(b[3]))
            .wrapping_add(a[3].wrapping_mul(b[2]))
            .wrapping_add(a[4].wrapping_mul(b[1]));
        let c6 = a[2]
            .wrapping_mul(b[4])
            .wrapping_add(a[3].wrapping_mul(b[3]))
            .wrapping_add(a[4].wrapping_mul(b[2]));
        let c7 = a[3].wrapping_mul(b[4]).wrapping_add(a[4].wrapping_mul(b[3]));
        let c8 = a[4].wrapping_mul(b[4]);

        Self([
            c0.wrapping_sub(c5).wrapping_add(c8),
            c1.wrapping_sub(c6),
            c2.wrapping_sub(c5).wrapping_sub(c7).wrapping_add(c8),
            c3.wrapping_sub(c6).wrapping_sub(c8),
            c4.wrapping_sub(c7),
        ])
    }

    #[inline]
    pub const fn square(self) -> Self {
        self.mul_const(self)
    }

    /// Square-and-multiply exponentiation in `GR(2^128, 5)`.
    pub const fn pow(self, mut exp: u128) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) != 0 {
                acc = acc.mul_const(base);
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Exact multiplicative inverse in `GR(2^128, 5)` via 7-step Hensel-Newton lifting from
    /// `GF(2^5)^{-1}`: `u_{s+1} = u_s * (2 - self * u_s)`.
    ///
    /// Returns `None` iff `self` is a non-unit (`self mod 2 == 0`).
    pub const fn inv(self) -> Option<Self> {
        let bits = self.mod2_bits();
        if bits == 0 {
            return None;
        }
        let mut u = Self::from_bits5(GF32_INV[bits as usize]);
        let mut s = 0usize;
        while s < 7 {
            let au = self.mul_const(u);
            let factor = Self::TWO.sub_const(au);
            u = u.mul_const(factor);
            s += 1;
        }
        Some(u)
    }

    /// Multiply by `Y^d` (`d in 0..5`) in `GR(2^128, 5)`.
    #[inline]
    pub const fn mul_y_pow(self, d: usize) -> Self {
        let mut unit = [0u128; 5];
        unit[d] = 1;
        self.mul_const(Self(unit))
    }

    /// Serialize to 80 little-endian bytes.
    pub fn to_le_bytes(self) -> [u8; 80] {
        let mut out = [0u8; 80];
        for i in 0..5 {
            out[i * 16..(i + 1) * 16].copy_from_slice(&self.0[i].to_le_bytes());
        }
        out
    }

    /// The 32 canonical binary lifts `C_bin = {0, 1}^5 subset GR(2^128, 5)`.
    /// Every distinct pair has difference nonzero mod 2 and hence invertible in `GR(2^128, 5)`.
    pub fn canonical_binary_points() -> [Self; 32] {
        let mut out = [Self::ZERO; 32];
        for i in 0..32 {
            out[i] = Self::from_bits5(i as u8);
        }
        out
    }

    /// Compute the 31 nonzero Teichmuller representatives in `GR(2^128, 5)` by lifting `1..=31`
    /// through 26 iterations of Frobenius `t |-> t^32 (mod 2^128)`.
    ///
    /// Each iteration adds `+5` bits of 2-adic precision (`1 + 26*5 = 131 >= 128`), so every
    /// returned point satisfies `tau^32 == tau`, `tau^31 == 1`, `tau mod 2 != 0`, and all pairwise
    /// differences `tau_i - tau_j` (`i != j`) are invertible units in `GR(2^128, 5)`.
    pub fn teichmuller_points() -> &'static [Self; MAX_CUSTODIANS] {
        static TEICH: OnceLock<[Gr128_5; MAX_CUSTODIANS]> = OnceLock::new();
        TEICH.get_or_init(|| {
            let mut pts = [Gr128_5::ZERO; MAX_CUSTODIANS];
            for idx in 0..MAX_CUSTODIANS {
                let mut t = Gr128_5::from_bits5((idx + 1) as u8);
                for _ in 0..26 {
                    // t -> t^32 via 5 squarings
                    for _ in 0..5 {
                        t = t.square();
                    }
                }
                pts[idx] = t;
            }
            pts
        })
    }

    /// Lookup the Teichmuller evaluation point for 1-indexed custodian `id in 1..=31`.
    pub fn teichmuller_point(custodian_id: usize) -> Result<Self, Error> {
        if custodian_id == 0 || custodian_id > MAX_CUSTODIANS {
            return Err(Error::Admission);
        }
        Ok(Self::teichmuller_points()[custodian_id - 1])
    }
}

impl Add for Gr128_5 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}

impl Sub for Gr128_5 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}

impl Neg for Gr128_5 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        self.neg_const()
    }
}

impl Mul for Gr128_5 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}

// ===============================================================================================
// Section 2: (t, N) Shamir Secret Sharing & 2-Adic Berlekamp-Welch Decoder over GR(2^128, 5)
// ===============================================================================================

/// Single Shamir share over `GR(2^128, 5)` evaluated at `eval_point = alpha_{id}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gr128Share {
    pub id: usize,
    pub eval_point: Gr128_5,
    pub value: Gr128_5,
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*Z + ... + coeffs[d]*Z^d` at `x` via Horner's rule.
pub fn poly_eval_gr128(coeffs: &[Gr128_5], x: Gr128_5) -> Gr128_5 {
    let mut acc = Gr128_5::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

/// Compute exact Lagrange interpolation weights `L_j(x)` for `points[0..m]` in `GR(2^128, 5)`.
///
/// Fails with [`Error::Share`] if any two points collide mod 2 (so `alpha_j - alpha_k` is not a
/// unit in `GR(2^128, 5)`).
pub fn lagrange_coeffs_at(points: &[Gr128_5], x: Gr128_5) -> Result<Vec<Gr128_5>, Error> {
    if points.is_empty() {
        return Err(Error::Shape);
    }
    let m = points.len();
    let mut coeffs = Vec::with_capacity(m);
    for j in 0..m {
        let mut num = Gr128_5::ONE;
        let mut den = Gr128_5::ONE;
        for k in 0..m {
            if k == j {
                continue;
            }
            num = num * (x - points[k]);
            den = den * (points[j] - points[k]);
        }
        let den_inv = den.inv().ok_or(Error::Share)?;
        coeffs.push(num * den_inv);
    }
    Ok(coeffs)
}

/// Compute exact Lagrange interpolation weights at `Z = 0` with zero `N!` scaling.
pub fn lagrange_coeffs_at_zero(points: &[Gr128_5]) -> Result<Vec<Gr128_5>, Error> {
    lagrange_coeffs_at(points, Gr128_5::ZERO)
}

/// `(t, N)` Shamir secret sharing of a `GR(2^128, 5)` secret (`1 <= t <= N <= 31`) over the
/// Teichmuller points `alpha_1, ..., alpha_N`.
pub fn shamir_share_gr128(
    secret: Gr128_5,
    threshold: usize,
    num_parties: usize,
    rng: &mut XofRng,
) -> Result<Vec<Gr128Share>, Error> {
    if threshold == 0 || threshold > num_parties || num_parties > MAX_CUSTODIANS {
        return Err(Error::Shape);
    }
    let mut poly = Vec::with_capacity(threshold);
    poly.push(secret);
    for _ in 1..threshold {
        poly.push(Gr128_5::random(rng));
    }
    let pts = Gr128_5::teichmuller_points();
    let mut shares = Vec::with_capacity(num_parties);
    for i in 0..num_parties {
        let eval_point = pts[i];
        shares.push(Gr128Share {
            id: i + 1,
            eval_point,
            value: poly_eval_gr128(&poly, eval_point),
        });
    }
    Ok(shares)
}

/// `(t, N)` Shamir secret sharing of a `u128` scalar embedded in `GR(2^128, 5)`.
pub fn shamir_share_u128(
    secret: u128,
    threshold: usize,
    num_parties: usize,
    rng: &mut XofRng,
) -> Result<Vec<Gr128Share>, Error> {
    shamir_share_gr128(Gr128_5::from_u128(secret), threshold, num_parties, rng)
}

/// Reconstruct a `GR(2^128, 5)` secret from `>= threshold` shares with exact Lagrange interpolation
/// and corroborator consistency checking against all redundant shares (`len > threshold`).
pub fn shamir_reconstruct_gr128(
    shares: &[Gr128Share],
    threshold: usize,
) -> Result<Gr128_5, Error> {
    if threshold == 0 || shares.len() < threshold {
        return Err(Error::Share);
    }
    let base = &shares[..threshold];
    let base_pts: Vec<Gr128_5> = base.iter().map(|s| s.eval_point).collect();
    let lam0 = lagrange_coeffs_at_zero(&base_pts)?;
    let mut secret = Gr128_5::ZERO;
    for (s, &w) in base.iter().zip(&lam0) {
        secret = secret + w * s.value;
    }
    // Corroborator check: every additional share must lie on the unique degree-(t-1) polynomial.
    for extra in &shares[threshold..] {
        let lam_x = lagrange_coeffs_at(&base_pts, extra.eval_point)?;
        let mut expected = Gr128_5::ZERO;
        for (s, &w) in base.iter().zip(&lam_x) {
            expected = expected + w * s.value;
        }
        if expected != extra.value {
            return Err(Error::Deviation);
        }
    }
    Ok(secret)
}

/// Reconstruct a `u128` secret embedded in `GR(2^128, 5)` and verify higher `Y^1..Y^4` limbs are 0.
pub fn shamir_reconstruct_u128(shares: &[Gr128Share], threshold: usize) -> Result<u128, Error> {
    let val = shamir_reconstruct_gr128(shares, threshold)?;
    if val.0[1] != 0 || val.0[2] != 0 || val.0[3] != 0 || val.0[4] != 0 {
        return Err(Error::Deviation);
    }
    Ok(val.const_term())
}

// --- GF(2^5) Berlekamp-Welch helper for 2-adic valuation-peeling GR(2^128, 5) RS decoding ---

fn gf32_poly_eval(coeffs: &[u8], x: u8) -> u8 {
    let mut acc = 0u8;
    for &c in coeffs.iter().rev() {
        acc = gf32_mul(acc, x) ^ c;
    }
    acc
}

fn gf32_poly_trim(mut p: Vec<u8>) -> Vec<u8> {
    while p.len() > 1 && *p.last().unwrap_or(&0) == 0 {
        p.pop();
    }
    p
}

/// Exact polynomial division `num / den` over `GF(2^5)[Z]`, returning `Some(quot)` iff remainder is 0.
fn gf32_poly_div_exact(num: &[u8], den: &[u8]) -> Option<Vec<u8>> {
    let den = gf32_poly_trim(den.to_vec());
    if den.len() == 1 && den[0] == 0 {
        return None;
    }
    let mut rem = gf32_poly_trim(num.to_vec());
    let d_deg = den.len() - 1;
    let lead_inv = gf32_inv(den[d_deg])?;
    if rem.len() < den.len() {
        return if rem.len() == 1 && rem[0] == 0 {
            Some(vec![0])
        } else {
            None
        };
    }
    let mut quot = vec![0u8; rem.len() - d_deg];
    while rem.len() >= den.len() && !(rem.len() == 1 && rem[0] == 0) {
        let shift = rem.len() - den.len();
        let coeff = gf32_mul(*rem.last().unwrap(), lead_inv);
        quot[shift] = coeff;
        for i in 0..den.len() {
            rem[shift + i] ^= gf32_mul(coeff, den[i]);
        }
        rem = gf32_poly_trim(rem);
    }
    if rem.len() == 1 && rem[0] == 0 {
        Some(gf32_poly_trim(quot))
    } else {
        None
    }
}

/// Berlekamp-Welch decoder over the field `GF(2^5)` for `m` points, degree `< t`, and up to
/// `e_cap = (m - t) / 2` errors. Returns the decoded polynomial `P(Z)` of degree `< t`.
fn gf32_berlekamp_welch(xs: &[u8], ys: &[u8], threshold: usize) -> Result<Vec<u8>, Error> {
    let m = xs.len();
    if m < threshold || ys.len() != m || threshold == 0 {
        return Err(Error::Share);
    }
    let e_cap = (m - threshold) / 2;
    let q_cols = threshold + e_cap; // Q_0 .. Q_{t-1+e}
    let e_cols = e_cap + 1; // E_0 .. E_e
    let total_cols = q_cols + e_cols; // = t + 2*e + 1

    // Build homogeneous system: Q(x_j) + y_j * E(x_j) = 0 in GF(2^5) (char 2: - == +).
    let mut mat = vec![vec![0u8; total_cols]; m];
    for r in 0..m {
        let x = xs[r];
        let y = ys[r];
        let mut xp = 1u8;
        for c in 0..q_cols {
            mat[r][c] = xp;
            xp = gf32_mul(xp, x);
        }
        let mut xpe = 1u8;
        for c in 0..e_cols {
            mat[r][q_cols + c] = gf32_mul(y, xpe);
            xpe = gf32_mul(xpe, x);
        }
    }

    // Reduced row echelon form over GF(2^5).
    let mut pivot_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..total_cols {
        if row >= m {
            break;
        }
        let Some(piv) = (row..m).find(|&r| mat[r][col] != 0) else {
            continue;
        };
        mat.swap(row, piv);
        let inv = gf32_inv(mat[row][col]).ok_or(Error::Deviation)?;
        for c in col..total_cols {
            mat[row][c] = gf32_mul(mat[row][c], inv);
        }
        for r in 0..m {
            if r == row || mat[r][col] == 0 {
                continue;
            }
            let factor = mat[r][col];
            for c in col..total_cols {
                mat[r][c] ^= gf32_mul(factor, mat[row][c]);
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }

    // Find a free column to construct a nontrivial kernel vector (Q, E).
    let mut is_pivot = vec![false; total_cols];
    for &(_, c) in &pivot_cols {
        is_pivot[c] = true;
    }
    let free_col = (0..total_cols).find(|&c| !is_pivot[c]).ok_or(Error::Deviation)?;
    let mut sol = vec![0u8; total_cols];
    sol[free_col] = 1;
    for &(r, pcol) in &pivot_cols {
        sol[pcol] = mat[r][free_col];
    }

    let q_poly = &sol[..q_cols];
    let e_poly = &sol[q_cols..total_cols];
    let p_poly = gf32_poly_div_exact(q_poly, e_poly).ok_or(Error::Deviation)?;
    if p_poly.len() > threshold {
        return Err(Error::Deviation);
    }

    // Verify Hamming agreement >= m - e_cap.
    let mismatches = xs
        .iter()
        .zip(ys)
        .filter(|&(&x, &y)| gf32_poly_eval(&p_poly, x) != y)
        .count();
    if mismatches > e_cap {
        return Err(Error::Deviation);
    }
    Ok(p_poly)
}

/// Fault-tolerant **2-adic valuation-peeling Berlekamp-Welch decoder** over `GR(2^128, 5)`.
///
/// Given `m >= threshold` shares where up to `e_max = (m - threshold) / 2` shares may suffer
/// arbitrary Byzantine corruptions (including zero-divisor high-bit corruptions such as `+2^64`
/// or `+2^127` that vanish mod 2), recovers the unique secret `P(0)` and returns the sorted list
/// of attributed faulty custodian IDs.
///
/// Rejects with [`Error::Deviation`] if more than `e_max` shares are inconsistent.
pub fn shamir_reconstruct_berlekamp_welch(
    shares: &[Gr128Share],
    threshold: usize,
) -> Result<(Gr128_5, Vec<usize>), Error> {
    let m = shares.len();
    if threshold == 0 || m < threshold {
        return Err(Error::Share);
    }
    // Verify distinct evaluation points mod 2.
    for i in 0..m {
        if !shares[i].eval_point.is_unit() {
            return Err(Error::Share);
        }
        for j in (i + 1)..m {
            if !(shares[i].eval_point - shares[j].eval_point).is_unit() {
                return Err(Error::Share);
            }
        }
    }

    let max_errors = (m - threshold) / 2;
    let mut active: Vec<usize> = (0..m).collect();
    let mut faulty_ids: Vec<usize> = Vec::new();

    loop {
        if active.len() < threshold {
            return Err(Error::Deviation);
        }
        let base_pts: Vec<Gr128_5> = active[..threshold]
            .iter()
            .map(|&idx| shares[idx].eval_point)
            .collect();

        // Compute residuals r_k = y_k - Q(alpha_k) for all active shares.
        let mut residuals = vec![Gr128_5::ZERO; active.len()];
        let mut min_val = 128u32;
        for (pos, &idx) in active.iter().enumerate() {
            if pos < threshold {
                continue;
            }
            let lam = lagrange_coeffs_at(&base_pts, shares[idx].eval_point)?;
            let mut pred = Gr128_5::ZERO;
            for (b_pos, &b_idx) in active[..threshold].iter().enumerate() {
                pred = pred + lam[b_pos] * shares[b_idx].value;
            }
            let r = shares[idx].value - pred;
            residuals[pos] = r;
            let v = r.valuation2();
            if v < min_val {
                min_val = v;
            }
        }

        // Zero residuals across all active points => exact unique reconstruction!
        if min_val == 128 {
            let lam0 = lagrange_coeffs_at_zero(&base_pts)?;
            let mut secret = Gr128_5::ZERO;
            for (b_pos, &b_idx) in active[..threshold].iter().enumerate() {
                secret = secret + lam0[b_pos] * shares[b_idx].value;
            }
            faulty_ids.sort_unstable();
            return Ok((secret, faulty_ids));
        }

        // Peel bit-plane `v = min_val` over GF(2^5) via exact Berlekamp-Welch.
        let xs: Vec<u8> = active
            .iter()
            .map(|&idx| shares[idx].eval_point.mod2_bits())
            .collect();
        let ys: Vec<u8> = residuals
            .iter()
            .map(|r| r.shr_limbs(min_val).mod2_bits())
            .collect();
        let d_poly = gf32_berlekamp_welch(&xs, &ys, threshold)?;

        let mut newly_faulty = Vec::new();
        for (pos, &idx) in active.iter().enumerate() {
            if gf32_poly_eval(&d_poly, xs[pos]) != ys[pos] {
                newly_faulty.push(idx);
            }
        }
        if newly_faulty.is_empty() {
            return Err(Error::Deviation);
        }
        for &bad_idx in &newly_faulty {
            faulty_ids.push(shares[bad_idx].id);
        }
        if faulty_ids.len() > max_errors {
            return Err(Error::Deviation);
        }
        active.retain(|idx| !newly_faulty.contains(idx));
    }
}

// ===============================================================================================
// Section 3: Exact Negacyclic Polynomial Ring R = Z_{2^128}[X] / (X^4096 + 1) via 5-Prime NTT
// ===============================================================================================

/// Five 59-bit NTT-friendly primes `p_r = 2^59 - k*8192 + 1` with product `M > 2^294 >> 2*2^268`.
const NTT_PRIMES: [u64; 5] = [
    576460752303415297,
    576460752303210497,
    576460752303185921,
    576460752303136769,
    576460752303046657,
];
/// Primitive 8192-th roots of unity `psi_r` (`psi_r^4096 == -1 mod p_r`).
const NTT_PSIS: [u64; 5] = [
    20226098809417475,
    22314193186748472,
    100359420318558026,
    568211927390496218,
    532932246534509585,
];
/// `psi_r^{-1} mod p_r`.
const NTT_PSI_INVS: [u64; 5] = [
    158654537154261517,
    327703961865605220,
    440559551687198,
    273849293240895398,
    209903652295633948,
];
/// `4096^{-1} mod p_r`.
const NTT_INV_N: [u64; 5] = [
    576320014815059971,
    576320014814855221,
    576320014814830651,
    576320014814781511,
    576320014814691421,
];
/// Garner mixed-radix inverses `(prod_{j < i} p_j)^{-1} mod p_i`.
const GARNER_INVS: [u64; 5] = [
    0,
    92230905618746574,
    20563589937362759,
    521467923509392058,
    183179971075073971,
];
/// Mixed-radix basis products `(prod_{j < i} p_j) mod 2^128`.
const GARNER_BASIS_MOD128: [u128; 5] = [
    0x00000000000000000000000000000001_u128,
    0x000000000000000007ffffffffffe001_u128,
    0x003fffffffffe5001000000067fca001_u128,
    0x00c00000651f900017fe870ca3f90001_u128,
    0x017e39ceb43eef06912739ab43f4a001_u128,
];
/// `(prod_{i=0..5} p_i) mod 2^128`.
const GARNER_M_MOD128: u128 = 0x69a2e7322ff8d1650d8e72ecabeee001_u128;

#[inline]
const fn shoup_precomp(b: u64, p: u64) -> u64 {
    (((b as u128) << 64) / (p as u128)) as u64
}

#[inline]
const fn mul_shoup(a: u64, b: u64, b_shoup: u64, p: u64) -> u64 {
    let q = (((a as u128) * (b_shoup as u128)) >> 64) as u64;
    let r = a.wrapping_mul(b).wrapping_sub(q.wrapping_mul(p));
    if r >= p { r - p } else { r }
}

#[inline]
const fn mul_mod64(a: u64, b: u64, p: u64) -> u64 {
    (((a as u128) * (b as u128)) % (p as u128)) as u64
}

struct PrimeNttPlan {
    p: u64,
    inv_n: u64,
    inv_n_shoup: u64,
    /// Bit-reversed powers of `psi` for Gentleman-Sande / Cooley-Tukey negacyclic NTT.
    fwd_twiddles: Vec<(u64, u64)>,
    inv_twiddles: Vec<(u64, u64)>,
}

impl PrimeNttPlan {
    fn new(idx: usize) -> Self {
        let p = NTT_PRIMES[idx];
        let psi = NTT_PSIS[idx];
        let psi_inv = NTT_PSI_INVS[idx];
        let inv_n = NTT_INV_N[idx];
        let log_n = RLWE_N.trailing_zeros();

        let mut fwd_pow = vec![1u64; RLWE_N];
        let mut inv_pow = vec![1u64; RLWE_N];
        for i in 1..RLWE_N {
            fwd_pow[i] = mul_mod64(fwd_pow[i - 1], psi, p);
            inv_pow[i] = mul_mod64(inv_pow[i - 1], psi_inv, p);
        }

        let mut fwd_twiddles = Vec::with_capacity(RLWE_N);
        let mut inv_twiddles = Vec::with_capacity(RLWE_N);
        for i in 0..RLWE_N {
            let rev = (i as u32).reverse_bits() >> (32 - log_n);
            let fw = fwd_pow[rev as usize];
            let iw = inv_pow[rev as usize];
            fwd_twiddles.push((fw, shoup_precomp(fw, p)));
            inv_twiddles.push((iw, shoup_precomp(iw, p)));
        }
        Self {
            p,
            inv_n,
            inv_n_shoup: shoup_precomp(inv_n, p),
            fwd_twiddles,
            inv_twiddles,
        }
    }

    /// In-place negacyclic forward NTT (Cooley-Tukey, Harvey-style, zero `%` in inner loop).
    fn forward(&self, a: &mut [u64]) {
        let p = self.p;
        let mut m = 1usize;
        let mut len = RLWE_N >> 1;
        while len >= 1 {
            let mut start = 0usize;
            for i in 0..m {
                let (w, w_shoup) = self.fwd_twiddles[m + i];
                for j in start..(start + len) {
                    let u = a[j];
                    let v = mul_shoup(a[j + len], w, w_shoup, p);
                    let sum = u + v;
                    a[j] = if sum >= p { sum - p } else { sum };
                    a[j + len] = if u >= v { u - v } else { u + p - v };
                }
                start += len << 1;
            }
            m <<= 1;
            len >>= 1;
        }
    }

    /// In-place negacyclic inverse NTT (Gentleman-Sande, exact scaling by `N^{-1}`).
    fn inverse(&self, a: &mut [u64]) {
        let p = self.p;
        let mut m = RLWE_N >> 1;
        let mut len = 1usize;
        while m >= 1 {
            let mut start = 0usize;
            for i in 0..m {
                let (w, w_shoup) = self.inv_twiddles[m + i];
                for j in start..(start + len) {
                    let u = a[j];
                    let v = a[j + len];
                    let sum = u + v;
                    a[j] = if sum >= p { sum - p } else { sum };
                    let diff = if u >= v { u - v } else { u + p - v };
                    a[j + len] = mul_shoup(diff, w, w_shoup, p);
                }
                start += len << 1;
            }
            m >>= 1;
            len <<= 1;
        }
        for x in a.iter_mut() {
            *x = mul_shoup(*x, self.inv_n, self.inv_n_shoup, p);
        }
    }
}

struct NttContext {
    plans: [PrimeNttPlan; 5],
}

impl NttContext {
    fn global() -> &'static Self {
        static CTX: OnceLock<NttContext> = OnceLock::new();
        CTX.get_or_init(|| NttContext {
            plans: [
                PrimeNttPlan::new(0),
                PrimeNttPlan::new(1),
                PrimeNttPlan::new(2),
                PrimeNttPlan::new(3),
                PrimeNttPlan::new(4),
            ],
        })
    }
}

/// Signed Garner CRT reconstruction of 5 prime residues into exact `Z_{2^128}`.
#[inline]
fn garner_signed_mod128(r: [u64; 5]) -> u128 {
    let p0 = NTT_PRIMES[0];
    let p1 = NTT_PRIMES[1];
    let p2 = NTT_PRIMES[2];
    let p3 = NTT_PRIMES[3];
    let p4 = NTT_PRIMES[4];

    let v0 = r[0];

    let v0_1 = if v0 >= p1 { v0 - p1 } else { v0 };
    let t1 = if r[1] >= v0_1 { r[1] - v0_1 } else { r[1] + p1 - v0_1 };
    let v1 = mul_mod64(t1, GARNER_INVS[1], p1);

    let v0_2 = if v0 >= p2 { v0 - p2 } else { v0 };
    let v1_2 = if v1 >= p2 { v1 - p2 } else { v1 };
    let acc2 = (v0_2 + mul_mod64(p0 - p2, v1_2, p2)) % p2;
    let t2 = if r[2] >= acc2 { r[2] - acc2 } else { r[2] + p2 - acc2 };
    let v2 = mul_mod64(t2, GARNER_INVS[2], p2);

    let v0_3 = if v0 >= p3 { v0 - p3 } else { v0 };
    let v1_3 = if v1 >= p3 { v1 - p3 } else { v1 };
    let v2_3 = if v2 >= p3 { v2 - p3 } else { v2 };
    let inner3 = (v1_3 + mul_mod64(p1 - p3, v2_3, p3)) % p3;
    let acc3 = (v0_3 + mul_mod64(p0 - p3, inner3, p3)) % p3;
    let t3 = if r[3] >= acc3 { r[3] - acc3 } else { r[3] + p3 - acc3 };
    let v3 = mul_mod64(t3, GARNER_INVS[3], p3);

    let v0_4 = if v0 >= p4 { v0 - p4 } else { v0 };
    let v1_4 = if v1 >= p4 { v1 - p4 } else { v1 };
    let v2_4 = if v2 >= p4 { v2 - p4 } else { v2 };
    let v3_4 = if v3 >= p4 { v3 - p4 } else { v3 };
    let inner4_a = (v2_4 + mul_mod64(p2 - p4, v3_4, p4)) % p4;
    let inner4_b = (v1_4 + mul_mod64(p1 - p4, inner4_a, p4)) % p4;
    let acc4 = (v0_4 + mul_mod64(p0 - p4, inner4_b, p4)) % p4;
    let t4 = if r[4] >= acc4 { r[4] - acc4 } else { r[4] + p4 - acc4 };
    let v4 = mul_mod64(t4, GARNER_INVS[4], p4);

    let mut res = (v0 as u128)
        .wrapping_add(GARNER_BASIS_MOD128[1].wrapping_mul(v1 as u128))
        .wrapping_add(GARNER_BASIS_MOD128[2].wrapping_mul(v2 as u128))
        .wrapping_add(GARNER_BASIS_MOD128[3].wrapping_mul(v3 as u128))
        .wrapping_add(GARNER_BASIS_MOD128[4].wrapping_mul(v4 as u128));
    if v4 > p4 / 2 {
        res = res.wrapping_sub(GARNER_M_MOD128);
    }
    res
}

/// Precomputed 5-prime NTT representation of a polynomial in `Z_{2^128}[X] / (X^4096 + 1)`.
#[derive(Clone, Debug)]
pub struct NttPoly5 {
    limbs: [Vec<u64>; 5],
}

/// `2^64 mod p_r` and Shoup precomputations for division-free `u128 mod p_r`.
const TWO64_MOD_P: [u64; 5] = [262112, 6815712, 7602144, 9175008, 12058592];
const TWO64_SHOUP: [u64; 5] = [8387584, 218102784, 243268608, 293600256, 385874944];

#[inline]
const fn reduce_u128_mod_p(x: u128, r: usize) -> u64 {
    let p = NTT_PRIMES[r];
    let lo = (x as u64) % p;
    let hi = ((x >> 64) as u64) % p;
    let hi_term = mul_shoup(hi, TWO64_MOD_P[r], TWO64_SHOUP[r], p);
    let sum = lo + hi_term;
    if sum >= p { sum - p } else { sum }
}

impl NttPoly5 {
    pub fn from_poly(poly: &Rlwe128Poly) -> Self {
        Self::from_slice(&poly.0)
    }

    pub fn from_slice(coeffs: &[u128]) -> Self {
        debug_assert_eq!(coeffs.len(), RLWE_N);
        let ctx = NttContext::global();
        let limbs = std::array::from_fn(|r| {
            let mut buf: Vec<u64> = coeffs.iter().map(|&x| reduce_u128_mod_p(x, r)).collect();
            ctx.plans[r].forward(&mut buf);
            buf
        });
        Self { limbs }
    }

    /// Pointwise multiply two NTT polynomials and invert back to exact `Z_{2^128}[X]/(X^4096+1)`.
    pub fn mul_to_poly(&self, rhs: &Self) -> Rlwe128Poly {
        let ctx = NttContext::global();
        let prod: [Vec<u64>; 5] = std::array::from_fn(|r| {
            let p = NTT_PRIMES[r];
            let mut buf: Vec<u64> = self.limbs[r]
                .iter()
                .zip(&rhs.limbs[r])
                .map(|(&x, &y)| mul_mod64(x, y, p))
                .collect();
            ctx.plans[r].inverse(&mut buf);
            buf
        });
        let mut out = vec![0u128; RLWE_N];
        for i in 0..RLWE_N {
            out[i] = garner_signed_mod128([
                prod[0][i],
                prod[1][i],
                prod[2][i],
                prod[3][i],
                prod[4][i],
            ]);
        }
        Rlwe128Poly(out)
    }
}

/// Polynomial in `R = Z_{2^128}[X] / (X^4096 + 1)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rlwe128Poly(pub Vec<u128>);

impl Rlwe128Poly {
    pub fn zero() -> Self {
        Self(vec![0u128; RLWE_N])
    }

    pub fn random(rng: &mut XofRng) -> Self {
        let mut c = Vec::with_capacity(RLWE_N);
        for _ in 0..RLWE_N {
            let lo = rng.next_u64() as u128;
            let hi = rng.next_u64() as u128;
            c.push(lo | (hi << 64));
        }
        Self(c)
    }

    pub fn from_i64_slice(src: &[i64]) -> Result<Self, Error> {
        if src.len() != RLWE_N {
            return Err(Error::Shape);
        }
        Ok(Self(src.iter().map(|&v| v as i128 as u128).collect()))
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(&rhs.0) {
            *a = a.wrapping_add(b);
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self(
            self.0
                .iter()
                .zip(&rhs.0)
                .map(|(&a, &b)| a.wrapping_add(b))
                .collect(),
        )
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(
            self.0
                .iter()
                .zip(&rhs.0)
                .map(|(&a, &b)| a.wrapping_sub(b))
                .collect(),
        )
    }

    pub fn neg(&self) -> Self {
        Self(self.0.iter().map(|&a| a.wrapping_neg()).collect())
    }

    /// Exact negacyclic multiplication `self * rhs mod (X^4096 + 1, 2^128)`.
    pub fn mul_negacyclic(&self, rhs: &Self) -> Self {
        let a = NttPoly5::from_poly(self);
        let b = NttPoly5::from_poly(rhs);
        a.mul_to_poly(&b)
    }

    /// Multiply `self` by a precomputed NTT polynomial `rhs_ntt`.
    pub fn mul_with_ntt(&self, rhs_ntt: &NttPoly5) -> Self {
        let a = NttPoly5::from_poly(self);
        a.mul_to_poly(rhs_ntt)
    }

    /// Decode centered signed value in `[-2^127, 2^127 - 1]` for diagnostics.
    #[inline]
    pub fn signed_coeff(&self, idx: usize) -> i128 {
        self.0[idx] as i128
    }
}

// ===============================================================================================
// Section 4: Threshold RLWE mod 2^128 + Monotone Step Curves + GR(2^128, 5) VOLE Admission Proof
// ===============================================================================================

/// Configuration parameters for a threshold `RLWE mod 2^128` dark batch flow pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rlwe128Params {
    /// Price grid width `B <= 256`.
    pub num_ticks: usize,
    /// Reconstruction threshold `t` (`1 <= t <= num_custodians`).
    pub threshold: usize,
    /// Total custodian count `N <= 31`.
    pub num_custodians: usize,
    /// Maximum single-order quantity (must satisfy `max_batch_orders * max_order_amount < 2^48`).
    pub max_order_amount: u64,
    /// Maximum admitted orders in one batch.
    pub max_batch_orders: usize,
    /// Log2 standard deviation of per-custodian sub-Gaussian smudging noise (`>= 52`, default `56`).
    pub smudge_sigma_bits: u32,
    /// Parallel `GR(2^128, 5)` VOLE-in-the-Head repetitions in [`OrderWellFormednessProof`].
    pub vole_reps: usize,
}

impl Rlwe128Params {
    pub fn new(threshold: usize, num_custodians: usize) -> Result<Self, Error> {
        let p = Self {
            num_ticks: MAX_TICKS,
            threshold,
            num_custodians,
            max_order_amount: DEFAULT_MAX_ORDER_AMOUNT,
            max_batch_orders: 1024,
            smudge_sigma_bits: DEFAULT_SMUDGE_SIGMA_BITS,
            vole_reps: DEFAULT_VOLE_REPS,
        };
        p.validate()?;
        Ok(p)
    }

    pub fn validate(&self) -> Result<(), Error> {
        if self.num_ticks == 0 || self.num_ticks > MAX_TICKS {
            return Err(Error::Shape);
        }
        if self.threshold == 0
            || self.threshold > self.num_custodians
            || self.num_custodians > MAX_CUSTODIANS
        {
            return Err(Error::Shape);
        }
        if self.max_order_amount == 0 || self.max_order_amount >= (1u64 << AMOUNT_RANGE_BITS) {
            return Err(Error::Shape);
        }
        if self.max_batch_orders == 0 {
            return Err(Error::Shape);
        }
        let max_agg = (self.max_batch_orders as u128)
            .checked_mul(self.max_order_amount as u128)
            .ok_or(Error::Shape)?;
        if max_agg >= (1u128 << MSG_BITS) {
            return Err(Error::Shape);
        }
        if self.smudge_sigma_bits < 52 || self.smudge_sigma_bits > 68 {
            return Err(Error::Shape);
        }
        if self.vole_reps == 0 || self.vole_reps > 32 {
            return Err(Error::Shape);
        }
        Ok(())
    }
}

/// Threshold RLWE public key `(a, b = -a*s + e_pk)` in `R = Z_{2^128}[X]/(X^4096 + 1)`.
#[derive(Clone, Debug)]
pub struct Rlwe128PublicKey {
    pub a: Rlwe128Poly,
    pub b: Rlwe128Poly,
    pub pk_digest: [u8; 32],
    a_ntt: NttPoly5,
    b_ntt: NttPoly5,
}

/// Custodian `j`'s `(t, N)` Shamir share of the RLWE secret key `s(X)` over `GR(2^128, 5)`.
#[derive(Clone, Debug)]
pub struct CustodianKeyShare {
    pub custodian_id: usize,
    pub eval_point: Gr128_5,
    /// `secret_share[m] = P^{(m)}(alpha_j) in GR(2^128, 5)` for coefficient `m in 0..4096`.
    pub secret_share: Vec<Gr128_5>,
}

/// Sample ternary polynomial `{-1, 0, 1}^4096` as `(u_pos, u_neg)` binary vectors.
fn sample_ternary_bits(rng: &mut XofRng) -> (Vec<u8>, Vec<u8>) {
    let mut pos = vec![0u8; RLWE_N];
    let mut neg = vec![0u8; RLWE_N];
    for i in 0..RLWE_N {
        // Uniform in {-1, 0, 1} via rejection on 2-bit samples (or balanced 1/3, 1/3, 1/3).
        let r = rng.next_u64() % 3;
        match r {
            0 => {}
            1 => pos[i] = 1,
            _ => neg[i] = 1,
        }
    }
    (pos, neg)
}

/// Sample centered binomial `eta = 2` error in `{-2, -1, 0, 1, 2}` encoded as 3 binary wires
/// `(b0, b1, b2)` satisfying `e = b0 + b1 + 2*b2 - 2 in [-2, 2]`.
fn sample_cbd2_bits(rng: &mut XofRng) -> ([Vec<u8>; 3], Vec<i64>) {
    let mut b0 = vec![0u8; RLWE_N];
    let mut b1 = vec![0u8; RLWE_N];
    let mut b2 = vec![0u8; RLWE_N];
    let mut vals = vec![0i64; RLWE_N];
    for i in 0..RLWE_N {
        let bits = rng.next_u64();
        let pos = ((bits & 1) + ((bits >> 1) & 1)) as i64;
        let neg = (((bits >> 2) & 1) + ((bits >> 3) & 1)) as i64;
        let e = pos - neg; // in [-2, 2]
        let shifted = (e + 2) as u8; // in [0, 4]
        // Represent shifted in [0, 4] as b0 + b1 + 2*b2 with b0, b1, b2 in {0, 1}.
        let (x0, x1, x2) = match shifted {
            0 => (0, 0, 0),
            1 => (1, 0, 0),
            2 => (0, 0, 1),
            3 => (1, 0, 1),
            _ => (1, 1, 1), // 4 = 1 + 1 + 2*1
        };
        b0[i] = x0;
        b1[i] = x1;
        b2[i] = x2;
        vals[i] = e;
    }
    ([b0, b1, b2], vals)
}

/// Generate a `(t, N)` threshold RLWE keypair over `R = Z_{2^128}[X]/(X^4096 + 1)` with secret
/// shares distributed over `GR(2^128, 5)` at the Teichmuller points `alpha_1, ..., alpha_N`.
pub fn keygen_threshold(
    params: &Rlwe128Params,
    rng: &mut XofRng,
) -> Result<(Rlwe128PublicKey, Vec<CustodianKeyShare>), Error> {
    params.validate()?;
    let a = Rlwe128Poly::random(rng);
    let (s_pos, s_neg) = sample_ternary_bits(rng);
    let s_i64: Vec<i64> = s_pos
        .iter()
        .zip(&s_neg)
        .map(|(&p, &n)| (p as i64) - (n as i64))
        .collect();
    let s_poly = Rlwe128Poly::from_i64_slice(&s_i64)?;
    let (_, e_pk_i64) = sample_cbd2_bits(rng);
    let e_pk = Rlwe128Poly::from_i64_slice(&e_pk_i64)?;

    let a_ntt = NttPoly5::from_poly(&a);
    let as_poly = s_poly.mul_with_ntt(&a_ntt);
    let b = e_pk.sub(&as_poly); // b = -a*s + e_pk
    let b_ntt = NttPoly5::from_poly(&b);

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"gr128-rlwe-fba/pk/v1");
    for &c in &a.0 {
        hasher.update(&c.to_le_bytes());
    }
    for &c in &b.0 {
        hasher.update(&c.to_le_bytes());
    }
    let pk_digest: [u8; 32] = *hasher.finalize().as_bytes();

    // Share each coefficient s[m] via (t, N) Shamir over GR(2^128, 5).
    let pts = Gr128_5::teichmuller_points();
    let mut custodian_polys: Vec<Vec<Gr128_5>> =
        (0..params.num_custodians).map(|_| Vec::with_capacity(RLWE_N)).collect();

    let mut coeff_poly = vec![Gr128_5::ZERO; params.threshold];
    for m in 0..RLWE_N {
        coeff_poly[0] = Gr128_5::from_u128(s_poly.0[m]);
        for k in 1..params.threshold {
            coeff_poly[k] = Gr128_5::random(rng);
        }
        for j in 0..params.num_custodians {
            custodian_polys[j].push(poly_eval_gr128(&coeff_poly, pts[j]));
        }
    }

    let shares = custodian_polys
        .into_iter()
        .enumerate()
        .map(|(j, secret_share)| CustodianKeyShare {
            custodian_id: j + 1,
            eval_point: pts[j],
            secret_share,
        })
        .collect();

    Ok((
        Rlwe128PublicKey {
            a,
            b,
            pk_digest,
            a_ntt,
            b_ntt,
        },
        shares,
    ))
}

/// Limit order specification submitted by a trader (encrypted client-side in 1 step).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderSide {
    /// Buy `amount` units of Asset 1 at any clearing tick `k <= max_tick`.
    Buy { max_tick: u8, amount: u64 },
    /// Sell `amount` units of Asset 1 at any clearing tick `k >= min_tick`.
    Sell { min_tick: u8, amount: u64 },
    /// Zero-quantity dummy order (indistinguishable from real orders once encrypted).
    Empty,
}

/// Explicit plaintext representation of a trader's monotone step demand/supply curve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCurvePlaintext {
    pub buy_bits: Vec<u8>,
    pub buy_amount: u128,
    pub sell_bits: Vec<u8>,
    pub sell_amount: u128,
    pub buy_curve: Vec<u128>,
    pub sell_curve: Vec<u128>,
    pub note_balance: u64,
}

impl StepCurvePlaintext {
    /// Construct a canonical monotone step curve for `side` over `num_ticks` ticks.
    pub fn from_order_side(
        side: OrderSide,
        note_balance: u64,
        num_ticks: usize,
        max_order_amount: u64,
    ) -> Result<Self, Error> {
        if num_ticks == 0 || num_ticks > MAX_TICKS {
            return Err(Error::Shape);
        }
        let mut buy_bits = vec![0u8; num_ticks];
        let mut sell_bits = vec![0u8; num_ticks];
        let (buy_amount, sell_amount) = match side {
            OrderSide::Buy { max_tick, amount } => {
                if usize::from(max_tick) >= num_ticks {
                    return Err(Error::Admission);
                }
                if amount > note_balance || amount > max_order_amount {
                    return Err(Error::Admission);
                }
                if amount > 0 {
                    for k in 0..=usize::from(max_tick) {
                        buy_bits[k] = 1;
                    }
                }
                (amount as u128, 0u128)
            }
            OrderSide::Sell { min_tick, amount } => {
                if usize::from(min_tick) >= num_ticks {
                    return Err(Error::Admission);
                }
                if amount > note_balance || amount > max_order_amount {
                    return Err(Error::Admission);
                }
                if amount > 0 {
                    for k in usize::from(min_tick)..num_ticks {
                        sell_bits[k] = 1;
                    }
                }
                (0u128, amount as u128)
            }
            OrderSide::Empty => (0u128, 0u128),
        };
        let buy_curve: Vec<u128> = buy_bits.iter().map(|&b| (b as u128) * buy_amount).collect();
        let sell_curve: Vec<u128> = sell_bits.iter().map(|&b| (b as u128) * sell_amount).collect();
        let res = Self {
            buy_bits,
            buy_amount,
            sell_bits,
            sell_amount,
            buy_curve,
            sell_curve,
            note_balance,
        };
        validate_step_curve_plaintext(&res, num_ticks, max_order_amount)?;
        Ok(res)
    }

    /// Pack into an `RLWE_N`-coefficient plaintext polynomial (`0..B` buy, `B..2B` sell, rest 0).
    pub fn to_rlwe_poly(&self) -> Rlwe128Poly {
        let b = self.buy_curve.len();
        let mut m = vec![0u128; RLWE_N];
        m[..b].copy_from_slice(&self.buy_curve);
        m[b..(2 * b)].copy_from_slice(&self.sell_curve);
        Rlwe128Poly(m)
    }
}

/// Deterministic no-spoofing predicate on a monotone boolean-gated step curve.
///
/// Enforces:
/// 1. `b_k in {0, 1}` for all ticks `k in 0..B`.
/// 2. Sell monotonicity: `sell_bits[k] & (1 ^ sell_bits[k+1]) == 0` (`b_0 <= b_1 <= ... <= b_{B-1}`).
/// 3. Buy monotonicity: `buy_bits[k+1] & (1 ^ buy_bits[k]) == 0` (`b_0 >= b_1 >= ... >= b_{B-1}`).
/// 4. Exact gating in `u128`: `v_k == b_k * amount` (rejecting negative-wrap `u128::MAX` or
///    `(1 << 48) - X` spoofing).
/// 5. Non-negative balance & capacity bounds: `0 <= amount <= min(note_balance, max_order_amount) < 2^36`.
pub fn validate_step_curve_plaintext(
    curve: &StepCurvePlaintext,
    num_ticks: usize,
    max_order_amount: u64,
) -> Result<(), Error> {
    if num_ticks == 0 || num_ticks > MAX_TICKS {
        return Err(Error::Shape);
    }
    if curve.buy_bits.len() != num_ticks
        || curve.sell_bits.len() != num_ticks
        || curve.buy_curve.len() != num_ticks
        || curve.sell_curve.len() != num_ticks
    {
        return Err(Error::Shape);
    }
    let cap = (curve.note_balance.min(max_order_amount)) as u128;
    if cap >= (1u128 << AMOUNT_RANGE_BITS) {
        return Err(Error::Admission);
    }
    if curve.buy_amount > cap || curve.sell_amount > cap {
        return Err(Error::Admission);
    }
    for k in 0..num_ticks {
        if (curve.buy_bits[k] & !1) != 0 || (curve.sell_bits[k] & !1) != 0 {
            return Err(Error::Admission);
        }
        if k + 1 < num_ticks {
            // Buy curve must be non-increasing: b_{k+1} <= b_k.
            if (curve.buy_bits[k + 1] & (1 ^ curve.buy_bits[k])) != 0 {
                return Err(Error::Admission);
            }
            // Sell curve must be non-decreasing: b_k <= b_{k+1}.
            if (curve.sell_bits[k] & (1 ^ curve.sell_bits[k + 1])) != 0 {
                return Err(Error::Admission);
            }
        }
        let exp_buy = (curve.buy_bits[k] as u128).wrapping_mul(curve.buy_amount);
        let exp_sell = (curve.sell_bits[k] as u128).wrapping_mul(curve.sell_amount);
        if curve.buy_curve[k] != exp_buy || curve.sell_curve[k] != exp_sell {
            return Err(Error::Admission);
        }
    }
    Ok(())
}

/// Additively homomorphic RLWE ciphertext `(c0, c1)` in `R^2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rlwe128Ciphertext {
    pub c0: Rlwe128Poly,
    pub c1: Rlwe128Poly,
}

impl Rlwe128Ciphertext {
    pub fn zero() -> Self {
        Self {
            c0: Rlwe128Poly::zero(),
            c1: Rlwe128Poly::zero(),
        }
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        self.c0.add_assign(&rhs.c0);
        self.c1.add_assign(&rhs.c1);
    }
}

// --- GR(2^128, 5) VOLE-in-the-Head 1-Step Non-Interactive Zero-Knowledge Order Admission Proof ---

/// 32-leaf GGM seed tree commitment & 5-sibling opening for one `GR(2^128, 5)` VOLE instance.
#[derive(Clone, Debug)]
struct Ggm32Tree {
    /// Binary tree nodes indexed 1..=63 (1 = root, 32..=63 = 32 leaves).
    nodes: [[u8; 32]; 64],
}

impl Ggm32Tree {
    fn from_root_seed(root_seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        nodes[1] = root_seed;
        for i in 1..32 {
            let mut h = blake3::Hasher::new();
            h.update(b"gr128-fba/ggm-expand/v1");
            h.update(&(i as u32).to_le_bytes());
            h.update(&nodes[i]);
            let mut xof = h.finalize_xof();
            xof.fill(&mut nodes[2 * i]);
            xof.fill(&mut nodes[2 * i + 1]);
        }
        Self { nodes }
    }

    fn leaf_commit(leaf_idx: usize, seed: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/ggm-leaf/v1");
        h.update(&(leaf_idx as u32).to_le_bytes());
        h.update(seed);
        *h.finalize().as_bytes()
    }

    fn merkle_root_from_leaf_commits(leaf_commits: &[[u8; 32]; 32]) -> [u8; 32] {
        let mut layer = leaf_commits.to_vec();
        while layer.len() > 1 {
            let mut next = Vec::with_capacity(layer.len() / 2);
            for pair in layer.chunks_exact(2) {
                let mut h = blake3::Hasher::new();
                h.update(b"gr128-fba/ggm-node/v1");
                h.update(&pair[0]);
                h.update(&pair[1]);
                next.push(*h.finalize().as_bytes());
            }
            layer = next;
        }
        layer[0]
    }

    fn commit_root(&self) -> [u8; 32] {
        let mut commits = [[0u8; 32]; 32];
        for j in 0..32 {
            commits[j] = Self::leaf_commit(j, &self.nodes[32 + j]);
        }
        Self::merkle_root_from_leaf_commits(&commits)
    }

    fn open_except(&self, hidden_leaf: usize) -> Ggm32Opening {
        let mut sibling_seeds = [[0u8; 32]; 5];
        let mut node = 32 + hidden_leaf;
        for level in 0..5 {
            sibling_seeds[level] = self.nodes[node ^ 1];
            node >>= 1;
        }
        let hidden_leaf_commit = Self::leaf_commit(hidden_leaf, &self.nodes[32 + hidden_leaf]);
        Ggm32Opening {
            sibling_seeds,
            hidden_leaf_commit,
        }
    }

    fn expand_leaf_wires(seed: &[u8; 32], num_wires: usize, raw_buf: &mut [u8], out: &mut [u128]) {
        debug_assert!(raw_buf.len() >= num_wires * 16);
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/vole-wires/v1");
        h.update(seed);
        let mut xof = h.finalize_xof();
        let bytes = &mut raw_buf[..num_wires * 16];
        xof.fill(bytes);
        for (slot, chunk) in out.iter_mut().take(num_wires).zip(bytes.chunks_exact(16)) {
            let mut b = [0u8; 16];
            b.copy_from_slice(chunk);
            *slot = u128::from_le_bytes(b);
        }
    }
}

/// Compact 5-seed + 1-commit opening of 31 out of 32 GGM leaves (192 bytes per repetition).
#[derive(Clone, Debug)]
pub struct Ggm32Opening {
    sibling_seeds: [[u8; 32]; 5],
    hidden_leaf_commit: [u8; 32],
}

impl Ggm32Opening {
    fn reconstruct_leaves(&self, hidden_leaf: usize) -> ([Option<[u8; 32]>; 32], [u8; 32]) {
        let mut nodes: [Option<[u8; 32]>; 64] = [None; 64];
        let mut cur = 32 + hidden_leaf;
        for level in 0..5 {
            nodes[cur ^ 1] = Some(self.sibling_seeds[level]);
            cur >>= 1;
        }
        for i in 1..32 {
            if let Some(parent_seed) = nodes[i] {
                let mut h = blake3::Hasher::new();
                h.update(b"gr128-fba/ggm-expand/v1");
                h.update(&(i as u32).to_le_bytes());
                h.update(&parent_seed);
                let mut xof = h.finalize_xof();
                let mut left = [0u8; 32];
                let mut right = [0u8; 32];
                xof.fill(&mut left);
                xof.fill(&mut right);
                nodes[2 * i] = Some(left);
                nodes[2 * i + 1] = Some(right);
            }
        }
        let mut leaves = [None; 32];
        let mut commits = [[0u8; 32]; 32];
        for j in 0..32 {
            if j == hidden_leaf {
                commits[j] = self.hidden_leaf_commit;
            } else {
                let seed = nodes[32 + j].expect("GGM opening reconstructs all 31 non-hidden leaves");
                leaves[j] = Some(seed);
                commits[j] = Ggm32Tree::leaf_commit(j, &seed);
            }
        }
        let root = Ggm32Tree::merkle_root_from_leaf_commits(&commits);
        (leaves, root)
    }
}

/// Wire layout indices for the monotone-curve + RLWE well-formedness witness.
#[derive(Clone, Copy, Debug)]
struct WitnessLayout {
    num_ticks: usize,
    buy_bits: usize,
    sell_bits: usize,
    buy_amt_bits: usize,
    buy_slack_bits: usize,
    sell_amt_bits: usize,
    sell_slack_bits: usize,
    m_buy: usize,
    m_sell: usize,
    u_pos: usize,
    u_neg: usize,
    e0_b0: usize,
    e0_b1: usize,
    e0_b2: usize,
    e1_b0: usize,
    e1_b1: usize,
    e1_b2: usize,
    /// 5 mask wires for zero-knowledge QuickSilver `(A1, A0)` hiding.
    qs_mask: usize,
    total_wires: usize,
}

impl WitnessLayout {
    const fn new(num_ticks: usize) -> Self {
        let buy_bits = 0;
        let sell_bits = buy_bits + num_ticks;
        let buy_amt_bits = sell_bits + num_ticks;
        let buy_slack_bits = buy_amt_bits + AMOUNT_RANGE_BITS;
        let sell_amt_bits = buy_slack_bits + AMOUNT_RANGE_BITS;
        let sell_slack_bits = sell_amt_bits + AMOUNT_RANGE_BITS;
        let m_buy = sell_slack_bits + AMOUNT_RANGE_BITS;
        let m_sell = m_buy + num_ticks;
        let u_pos = m_sell + num_ticks;
        let u_neg = u_pos + RLWE_N;
        let e0_b0 = u_neg + RLWE_N;
        let e0_b1 = e0_b0 + RLWE_N;
        let e0_b2 = e0_b1 + RLWE_N;
        let e1_b0 = e0_b2 + RLWE_N;
        let e1_b1 = e1_b0 + RLWE_N;
        let e1_b2 = e1_b1 + RLWE_N;
        let qs_mask = e1_b2 + RLWE_N;
        let total_wires = qs_mask + 5;
        Self {
            num_ticks,
            buy_bits,
            sell_bits,
            buy_amt_bits,
            buy_slack_bits,
            sell_amt_bits,
            sell_slack_bits,
            m_buy,
            m_sell,
            u_pos,
            u_neg,
            e0_b0,
            e0_b1,
            e0_b2,
            e1_b0,
            e1_b1,
            e1_b2,
            qs_mask,
            total_wires,
        }
    }
}

/// Non-interactive 1-step post-quantum zero-knowledge well-formedness proof for an encrypted
/// monotone-curve RLWE order, built natively via `GR(2^128, 5)` subfield VOLE-in-the-Head
/// (QuickSilver quadratic gate batching + RLWE linear tag verification).
#[derive(Clone, Debug)]
pub struct OrderWellFormednessProof {
    /// GGM 32-leaf commitment roots for each parallel VOLE repetition.
    pub tree_roots: Vec<[u8; 32]>,
    /// Masked witness `d_0 = w - u^(0)` in `Z_{2^128}^W`.
    pub masked_witness: Vec<u128>,
    /// Per-repetition mask shifts `d_corr[ell] = u^(0) - u^(ell)` for `ell >= 1`.
    pub mask_shifts: Vec<Vec<u128>>,
    /// Per-repetition `blake3` commitments to `(b*V_u + V_e0 + Delta*V_m, a*V_u + V_e1)`.
    pub rlwe_tags: Vec<[u8; 32]>,
    /// QuickSilver linear-degree masked commitment `A1^(ell)` per repetition.
    pub qs_a1: Vec<Gr128_5>,
    /// QuickSilver constant-degree masked commitment `A0^(ell)` per repetition.
    pub qs_a0: Vec<Gr128_5>,
    /// 31-of-32 GGM leaf openings per repetition.
    pub openings: Vec<Ggm32Opening>,
}

/// Single 1-step encrypted order submitted by a trader to [`Rlwe128FlowPool`].
#[derive(Clone, Debug)]
pub struct EncryptedOrder {
    pub order_id: u64,
    pub note_balance: u64,
    pub ciphertext: Rlwe128Ciphertext,
    pub proof: OrderWellFormednessProof,
}

fn hash_rlwe_vole_tags(v_c0: &[[u128; 5]], v_c1: &[[u128; 5]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/rlwe-vole-tag/v1");
    for elem in v_c0 {
        for &limb in elem {
            h.update(&limb.to_le_bytes());
        }
    }
    for elem in v_c1 {
        for &limb in elem {
            h.update(&limb.to_le_bytes());
        }
    }
    *h.finalize().as_bytes()
}

/// Compute `pk_poly * gr_poly` where `pk_poly` is in `Z_{2^128}[X]/(X^4096+1)` (precomputed NTT)
/// and `gr_poly` is in `GR(2^128, 5)[X]/(X^4096+1)` (5 independent `u128` coordinate polynomials).
fn mul_ntt_by_gr128_poly(
    a_ntt: &NttPoly5,
    b_ntt: &NttPoly5,
    gr_poly: &[Gr128_5],
) -> (Vec<[u128; 5]>, Vec<[u128; 5]>) {
    let mut out_a = vec![[0u128; 5]; RLWE_N];
    let mut out_b = vec![[0u128; 5]; RLWE_N];
    let mut limb_buf = vec![0u128; RLWE_N];
    for d in 0..5 {
        for i in 0..RLWE_N {
            limb_buf[i] = gr_poly[i].0[d];
        }
        let u_ntt = NttPoly5::from_slice(&limb_buf);
        let prod_a = u_ntt.mul_to_poly(a_ntt);
        let prod_b = u_ntt.mul_to_poly(b_ntt);
        for i in 0..RLWE_N {
            out_a[i][d] = prod_a.0[i];
            out_b[i][d] = prod_b.0[i];
        }
    }
    (out_a, out_b)
}

fn derive_chi_seed(
    pk_digest: &[u8; 32],
    order_id: u64,
    note_balance: u64,
    ct: &Rlwe128Ciphertext,
    tree_roots: &[[u8; 32]],
    masked_witness: &[u128],
    mask_shifts: &[Vec<u128>],
    rlwe_tags: &[[u8; 32]],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/fs-chi/v1");
    h.update(pk_digest);
    h.update(&order_id.to_le_bytes());
    h.update(&note_balance.to_le_bytes());
    for &c in &ct.c0.0 {
        h.update(&c.to_le_bytes());
    }
    for &c in &ct.c1.0 {
        h.update(&c.to_le_bytes());
    }
    for r in tree_roots {
        h.update(r);
    }
    for &w in masked_witness {
        h.update(&w.to_le_bytes());
    }
    for shift in mask_shifts {
        for &w in shift {
            h.update(&w.to_le_bytes());
        }
    }
    for tag in rlwe_tags {
        h.update(tag);
    }
    *h.finalize().as_bytes()
}

fn derive_delta_indices(
    chi_seed: &[u8; 32],
    qs_a1: &[Gr128_5],
    qs_a0: &[Gr128_5],
    vole_reps: usize,
) -> Vec<usize> {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/fs-delta/v1");
    h.update(chi_seed);
    for a1 in qs_a1 {
        h.update(&a1.to_le_bytes());
    }
    for a0 in qs_a0 {
        h.update(&a0.to_le_bytes());
    }
    let mut xof = h.finalize_xof();
    let mut bytes = vec![0u8; vole_reps];
    xof.fill(&mut bytes);
    bytes.into_iter().map(|b| (b & 31) as usize).collect()
}

struct ChiStream {
    xof: blake3::OutputReader,
    buf: [u8; 4000], // exact multiple of 80 bytes (50 Gr128_5 elements per bulk XOF refill)
    pos: usize,
}

impl ChiStream {
    fn new(chi_seed: &[u8; 32], rep: usize) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/chi-stream/v1");
        h.update(chi_seed);
        h.update(&(rep as u32).to_le_bytes());
        let mut xof = h.finalize_xof();
        let mut buf = [0u8; 4000];
        xof.fill(&mut buf);
        Self { xof, buf, pos: 0 }
    }

    #[inline]
    fn next_gr128(&mut self) -> Gr128_5 {
        if self.pos >= self.buf.len() {
            self.xof.fill(&mut self.buf);
            self.pos = 0;
        }
        let slice = &self.buf[self.pos..self.pos + 80];
        self.pos += 80;
        let mut limbs = [0u128; 5];
        for i in 0..5 {
            let mut b = [0u8; 16];
            b.copy_from_slice(&slice[i * 16..(i + 1) * 16]);
            limbs[i] = u128::from_le_bytes(b);
        }
        Gr128_5(limbs)
    }
}

/// Evaluate all QuickSilver quadratic gates on prover `(w, V)` to produce unmasked `(A1, A0)`.
fn eval_qs_prover(
    layout: WitnessLayout,
    effective_cap: u128,
    w: &[u128],
    v: &[Gr128_5],
    chi_seed: &[u8; 32],
    rep: usize,
) -> (Gr128_5, Gr128_5) {
    let mut chi = ChiStream::new(chi_seed, rep);
    let mut a1_acc = Gr128_5::ZERO;
    let mut a0_acc = Gr128_5::ZERO;

    let mut add_gate = |x: u128, vx: Gr128_5, y: u128, vy: Gr128_5, vz: Gr128_5| {
        let c = chi.next_gr128();
        let lin = vy.scale_u128(x) + vx.scale_u128(y) - vz;
        let cst = vx * vy;
        a1_acc = a1_acc + c * lin;
        a0_acc = a0_acc + c * cst;
    };

    // 1. Boolean gates: w_i * (w_i - 1) == 0 for all binary wires.
    let bool_ranges = [
        (layout.buy_bits, layout.num_ticks),
        (layout.sell_bits, layout.num_ticks),
        (layout.buy_amt_bits, AMOUNT_RANGE_BITS),
        (layout.buy_slack_bits, AMOUNT_RANGE_BITS),
        (layout.sell_amt_bits, AMOUNT_RANGE_BITS),
        (layout.sell_slack_bits, AMOUNT_RANGE_BITS),
        (layout.u_pos, RLWE_N),
        (layout.u_neg, RLWE_N),
        (layout.e0_b0, RLWE_N),
        (layout.e0_b1, RLWE_N),
        (layout.e0_b2, RLWE_N),
        (layout.e1_b0, RLWE_N),
        (layout.e1_b1, RLWE_N),
        (layout.e1_b2, RLWE_N),
    ];
    for (start, len) in bool_ranges {
        for i in start..(start + len) {
            let x = w[i];
            let vx = v[i];
            add_gate(x, vx, x.wrapping_sub(1), vx, Gr128_5::ZERO);
        }
    }

    // 2. Monotone step transitions:
    //    Buy non-increasing: buy_b[k+1] * (1 - buy_b[k]) == 0
    //    Sell non-decreasing: sell_b[k] * (1 - sell_b[k+1]) == 0
    for k in 0..(layout.num_ticks - 1) {
        let i_cur = layout.buy_bits + k;
        let i_nxt = layout.buy_bits + k + 1;
        add_gate(
            w[i_nxt],
            v[i_nxt],
            1u128.wrapping_sub(w[i_cur]),
            -v[i_cur],
            Gr128_5::ZERO,
        );
        let j_cur = layout.sell_bits + k;
        let j_nxt = layout.sell_bits + k + 1;
        add_gate(
            w[j_cur],
            v[j_cur],
            1u128.wrapping_sub(w[j_nxt]),
            -v[j_nxt],
            Gr128_5::ZERO,
        );
    }

    // 3. Reconstruct linear forms for buy_amount, buy_slack, sell_amount, sell_slack.
    let mut buy_amt = 0u128;
    let mut v_buy_amt = Gr128_5::ZERO;
    let mut v_buy_slack = Gr128_5::ZERO;
    let mut sell_amt = 0u128;
    let mut v_sell_amt = Gr128_5::ZERO;
    let mut v_sell_slack = Gr128_5::ZERO;
    for r in 0..AMOUNT_RANGE_BITS {
        let pow2 = 1u128 << r;
        buy_amt = buy_amt.wrapping_add(w[layout.buy_amt_bits + r].wrapping_mul(pow2));
        v_buy_amt = v_buy_amt + v[layout.buy_amt_bits + r].scale_u128(pow2);
        v_buy_slack = v_buy_slack + v[layout.buy_slack_bits + r].scale_u128(pow2);

        sell_amt = sell_amt.wrapping_add(w[layout.sell_amt_bits + r].wrapping_mul(pow2));
        v_sell_amt = v_sell_amt + v[layout.sell_amt_bits + r].scale_u128(pow2);
        v_sell_slack = v_sell_slack + v[layout.sell_slack_bits + r].scale_u128(pow2);
    }

    // 4. Balance cap equality gates (0*0 - (amt + slack - effective_cap) == 0).
    let _ = effective_cap;
    add_gate(0, Gr128_5::ZERO, 0, Gr128_5::ZERO, v_buy_amt + v_buy_slack);
    add_gate(0, Gr128_5::ZERO, 0, Gr128_5::ZERO, v_sell_amt + v_sell_slack);

    // 5. Curve gating gates: buy_b[k] * buy_amt - m_buy[k] == 0 and sell_b[k] * sell_amt - m_sell[k] == 0.
    for k in 0..layout.num_ticks {
        add_gate(
            w[layout.buy_bits + k],
            v[layout.buy_bits + k],
            buy_amt,
            v_buy_amt,
            v[layout.m_buy + k],
        );
        add_gate(
            w[layout.sell_bits + k],
            v[layout.sell_bits + k],
            sell_amt,
            v_sell_amt,
            v[layout.m_sell + k],
        );
    }

    // Subtract zero-knowledge mask (m1, V_mask) built from the 5 mask wires.
    let mut m1 = Gr128_5::ZERO;
    let mut v_mask = Gr128_5::ZERO;
    for d in 0..5 {
        m1.0[d] = w[layout.qs_mask + d];
        v_mask = v_mask + v[layout.qs_mask + d].mul_y_pow(d);
    }
    (a1_acc - m1, a0_acc - v_mask)
}

/// Evaluate all QuickSilver quadratic gates on verifier `Q` and check against `(A1, A0)`.
fn eval_qs_verifier(
    layout: WitnessLayout,
    effective_cap: u128,
    q: &[Gr128_5],
    delta: Gr128_5,
    chi_seed: &[u8; 32],
    rep: usize,
) -> Gr128_5 {
    let mut chi = ChiStream::new(chi_seed, rep);
    let mut acc = Gr128_5::ZERO;

    let mut add_gate = |qx: Gr128_5, qy: Gr128_5, qz: Gr128_5| {
        let c = chi.next_gr128();
        acc = acc + c * (qx * qy - qz * delta);
    };

    // 1. Boolean gates: Q_x * (Q_x - Delta)
    let bool_ranges = [
        (layout.buy_bits, layout.num_ticks),
        (layout.sell_bits, layout.num_ticks),
        (layout.buy_amt_bits, AMOUNT_RANGE_BITS),
        (layout.buy_slack_bits, AMOUNT_RANGE_BITS),
        (layout.sell_amt_bits, AMOUNT_RANGE_BITS),
        (layout.sell_slack_bits, AMOUNT_RANGE_BITS),
        (layout.u_pos, RLWE_N),
        (layout.u_neg, RLWE_N),
        (layout.e0_b0, RLWE_N),
        (layout.e0_b1, RLWE_N),
        (layout.e0_b2, RLWE_N),
        (layout.e1_b0, RLWE_N),
        (layout.e1_b1, RLWE_N),
        (layout.e1_b2, RLWE_N),
    ];
    for (start, len) in bool_ranges {
        for i in start..(start + len) {
            let qx = q[i];
            add_gate(qx, qx - delta, Gr128_5::ZERO);
        }
    }

    // 2. Monotone transitions.
    for k in 0..(layout.num_ticks - 1) {
        let i_cur = layout.buy_bits + k;
        let i_nxt = layout.buy_bits + k + 1;
        add_gate(q[i_nxt], delta - q[i_cur], Gr128_5::ZERO);

        let j_cur = layout.sell_bits + k;
        let j_nxt = layout.sell_bits + k + 1;
        add_gate(q[j_cur], delta - q[j_nxt], Gr128_5::ZERO);
    }

    // 3. Linear forms for buy_amt, buy_slack, sell_amt, sell_slack.
    let mut q_buy_amt = Gr128_5::ZERO;
    let mut q_buy_slack = Gr128_5::ZERO;
    let mut q_sell_amt = Gr128_5::ZERO;
    let mut q_sell_slack = Gr128_5::ZERO;
    for r in 0..AMOUNT_RANGE_BITS {
        let pow2 = 1u128 << r;
        q_buy_amt = q_buy_amt + q[layout.buy_amt_bits + r].scale_u128(pow2);
        q_buy_slack = q_buy_slack + q[layout.buy_slack_bits + r].scale_u128(pow2);
        q_sell_amt = q_sell_amt + q[layout.sell_amt_bits + r].scale_u128(pow2);
        q_sell_slack = q_sell_slack + q[layout.sell_slack_bits + r].scale_u128(pow2);
    }

    // 4. Balance cap equality gates: Q_z = Q_amt + Q_slack - effective_cap * Delta.
    let cap_delta = delta.scale_u128(effective_cap);
    add_gate(Gr128_5::ZERO, Gr128_5::ZERO, q_buy_amt + q_buy_slack - cap_delta);
    add_gate(Gr128_5::ZERO, Gr128_5::ZERO, q_sell_amt + q_sell_slack - cap_delta);

    // 5. Curve gating gates.
    for k in 0..layout.num_ticks {
        add_gate(q[layout.buy_bits + k], q_buy_amt, q[layout.m_buy + k]);
        add_gate(q[layout.sell_bits + k], q_sell_amt, q[layout.m_sell + k]);
    }

    // Add Q_mask = sum_{d=0..5} Y^d * Q[qs_mask + d].
    let mut q_mask = Gr128_5::ZERO;
    for d in 0..5 {
        q_mask = q_mask + q[layout.qs_mask + d].mul_y_pow(d);
    }
    acc + q_mask
}

/// Encrypt a monotone step order in 1 step (zero commit-reveal) and attach a non-interactive
/// `GR(2^128, 5)` VOLE-in-the-Head well-formedness proof.
pub fn encrypt_order(
    pk: &Rlwe128PublicKey,
    params: &Rlwe128Params,
    order_id: u64,
    side: OrderSide,
    note_balance: u64,
    rng: &mut XofRng,
) -> Result<EncryptedOrder, Error> {
    params.validate()?;
    let curve = StepCurvePlaintext::from_order_side(
        side,
        note_balance,
        params.num_ticks,
        params.max_order_amount,
    )?;
    let effective_cap = note_balance.min(params.max_order_amount) as u128;

    let (u_pos, u_neg) = sample_ternary_bits(rng);
    let (e0_bits, e0_i64) = sample_cbd2_bits(rng);
    let (e1_bits, e1_i64) = sample_cbd2_bits(rng);

    let u_i64: Vec<i64> = u_pos
        .iter()
        .zip(&u_neg)
        .map(|(&p, &n)| (p as i64) - (n as i64))
        .collect();
    let u_poly = Rlwe128Poly::from_i64_slice(&u_i64)?;
    let e0_poly = Rlwe128Poly::from_i64_slice(&e0_i64)?;
    let e1_poly = Rlwe128Poly::from_i64_slice(&e1_i64)?;
    let m_poly = curve.to_rlwe_poly();

    let u_ntt = NttPoly5::from_poly(&u_poly);
    let mut c0 = u_ntt.mul_to_poly(&pk.b_ntt);
    c0.add_assign(&e0_poly);
    for (slot, &m_k) in c0.0.iter_mut().zip(&m_poly.0) {
        *slot = slot.wrapping_add(m_k.wrapping_shl(DELTA_SHIFT));
    }
    let mut c1 = u_ntt.mul_to_poly(&pk.a_ntt);
    c1.add_assign(&e1_poly);
    let ct = Rlwe128Ciphertext { c0, c1 };

    // Assemble witness vector `w` matching WitnessLayout.
    let layout = WitnessLayout::new(params.num_ticks);
    let mut w = vec![0u128; layout.total_wires];
    for k in 0..params.num_ticks {
        w[layout.buy_bits + k] = curve.buy_bits[k] as u128;
        w[layout.sell_bits + k] = curve.sell_bits[k] as u128;
        w[layout.m_buy + k] = curve.buy_curve[k];
        w[layout.m_sell + k] = curve.sell_curve[k];
    }
    let buy_slack = effective_cap - curve.buy_amount;
    let sell_slack = effective_cap - curve.sell_amount;
    for r in 0..AMOUNT_RANGE_BITS {
        w[layout.buy_amt_bits + r] = (curve.buy_amount >> r) & 1;
        w[layout.buy_slack_bits + r] = (buy_slack >> r) & 1;
        w[layout.sell_amt_bits + r] = (curve.sell_amount >> r) & 1;
        w[layout.sell_slack_bits + r] = (sell_slack >> r) & 1;
    }
    for i in 0..RLWE_N {
        w[layout.u_pos + i] = u_pos[i] as u128;
        w[layout.u_neg + i] = u_neg[i] as u128;
        w[layout.e0_b0 + i] = e0_bits[0][i] as u128;
        w[layout.e0_b1 + i] = e0_bits[1][i] as u128;
        w[layout.e0_b2 + i] = e0_bits[2][i] as u128;
        w[layout.e1_b0 + i] = e1_bits[0][i] as u128;
        w[layout.e1_b1 + i] = e1_bits[1][i] as u128;
        w[layout.e1_b2 + i] = e1_bits[2][i] as u128;
    }
    for d in 0..5 {
        let lo = rng.next_u64() as u128;
        let hi = rng.next_u64() as u128;
        w[layout.qs_mask + d] = lo | (hi << 64);
    }

    // Build `vole_reps` GGM seed trees and compute per-repetition VOLE masks (u_mask, V).
    let reps = params.vole_reps;
    let mut trees = Vec::with_capacity(reps);
    let mut tree_roots = Vec::with_capacity(reps);
    let mut u0_mask = vec![0u128; layout.total_wires];
    let mut mask_shifts = Vec::with_capacity(reps.saturating_sub(1));
    let mut all_v: Vec<Vec<Gr128_5>> = Vec::with_capacity(reps);
    let mut rlwe_tags = Vec::with_capacity(reps);
    let mut raw_buf = vec![0u8; layout.total_wires * 16];
    let mut leaf_buf = vec![0u128; layout.total_wires];

    for rep in 0..reps {
        let mut root_seed = [0u8; 32];
        rng.fill(&mut root_seed);
        let tree = Ggm32Tree::from_root_seed(root_seed);
        tree_roots.push(tree.commit_root());

        let mut u_mask = vec![0u128; layout.total_wires];
        let mut v_vec = vec![Gr128_5::ZERO; layout.total_wires];
        for j in 0..32 {
            Ggm32Tree::expand_leaf_wires(
                &tree.nodes[32 + j],
                layout.total_wires,
                &mut raw_buf,
                &mut leaf_buf,
            );
            for i in 0..layout.total_wires {
                let x = leaf_buf[i];
                u_mask[i] = u_mask[i].wrapping_add(x);
                // V[i] += gamma_j * x where gamma_j = from_bits5(j) has bits in {0, 1}^5.
                for d in 0..5 {
                    if ((j >> d) & 1) != 0 {
                        v_vec[i].0[d] = v_vec[i].0[d].wrapping_add(x);
                    }
                }
            }
        }

        if rep == 0 {
            u0_mask = u_mask;
        } else {
            let shift: Vec<u128> = u0_mask
                .iter()
                .zip(&u_mask)
                .map(|(&a, &b)| a.wrapping_sub(b))
                .collect();
            mask_shifts.push(shift);
        }

        // Compute RLWE linear VOLE tag: V_c0 = b*V_u + V_e0 + Delta*V_m, V_c1 = a*V_u + V_e1.
        let mut v_u = vec![Gr128_5::ZERO; RLWE_N];
        for i in 0..RLWE_N {
            v_u[i] = v_vec[layout.u_pos + i] - v_vec[layout.u_neg + i];
        }
        let (mut v_c1, mut v_c0) = mul_ntt_by_gr128_poly(&pk.a_ntt, &pk.b_ntt, &v_u);
        for i in 0..RLWE_N {
            let v_e0 = v_vec[layout.e0_b0 + i]
                + v_vec[layout.e0_b1 + i]
                + v_vec[layout.e0_b2 + i].scale_u128(2);
            let v_e1 = v_vec[layout.e1_b0 + i]
                + v_vec[layout.e1_b1 + i]
                + v_vec[layout.e1_b2 + i].scale_u128(2);
            for d in 0..5 {
                v_c0[i][d] = v_c0[i][d].wrapping_add(v_e0.0[d]);
                v_c1[i][d] = v_c1[i][d].wrapping_add(v_e1.0[d]);
            }
        }
        for k in 0..params.num_ticks {
            let v_mb = v_vec[layout.m_buy + k];
            let v_ms = v_vec[layout.m_sell + k];
            for d in 0..5 {
                v_c0[k][d] = v_c0[k][d].wrapping_add(v_mb.0[d].wrapping_shl(DELTA_SHIFT));
                v_c0[params.num_ticks + k][d] = v_c0[params.num_ticks + k][d]
                    .wrapping_add(v_ms.0[d].wrapping_shl(DELTA_SHIFT));
            }
        }
        rlwe_tags.push(hash_rlwe_vole_tags(&v_c0, &v_c1));
        all_v.push(v_vec);
        trees.push(tree);
    }

    let masked_witness: Vec<u128> = w
        .iter()
        .zip(&u0_mask)
        .map(|(&wi, &ui)| wi.wrapping_sub(ui))
        .collect();

    let chi_seed = derive_chi_seed(
        &pk.pk_digest,
        order_id,
        note_balance,
        &ct,
        &tree_roots,
        &masked_witness,
        &mask_shifts,
        &rlwe_tags,
    );

    let mut qs_a1 = Vec::with_capacity(reps);
    let mut qs_a0 = Vec::with_capacity(reps);
    for rep in 0..reps {
        let (a1, a0) = eval_qs_prover(layout, effective_cap, &w, &all_v[rep], &chi_seed, rep);
        qs_a1.push(a1);
        qs_a0.push(a0);
    }

    let delta_indices = derive_delta_indices(&chi_seed, &qs_a1, &qs_a0, reps);
    let openings: Vec<Ggm32Opening> = trees
        .iter()
        .zip(&delta_indices)
        .map(|(tree, &j_star)| tree.open_except(j_star))
        .collect();

    Ok(EncryptedOrder {
        order_id,
        note_balance,
        ciphertext: ct,
        proof: OrderWellFormednessProof {
            tree_roots,
            masked_witness,
            mask_shifts,
            rlwe_tags,
            qs_a1,
            qs_a0,
            openings,
        },
    })
}

/// Verify an encrypted order's 1-step `GR(2^128, 5)` VOLE-in-the-Head well-formedness proof
/// without ever viewing the plaintext order.
pub fn verify_order_well_formedness(
    pk: &Rlwe128PublicKey,
    params: &Rlwe128Params,
    order: &EncryptedOrder,
) -> Result<(), Error> {
    params.validate()?;
    if order.ciphertext.c0.0.len() != RLWE_N || order.ciphertext.c1.0.len() != RLWE_N {
        return Err(Error::Shape);
    }
    let effective_cap = order.note_balance.min(params.max_order_amount) as u128;
    if effective_cap >= (1u128 << AMOUNT_RANGE_BITS) {
        return Err(Error::Admission);
    }
    let layout = WitnessLayout::new(params.num_ticks);
    let reps = params.vole_reps;
    let pf = &order.proof;
    if pf.tree_roots.len() != reps
        || pf.masked_witness.len() != layout.total_wires
        || pf.mask_shifts.len() != reps.saturating_sub(1)
        || pf.rlwe_tags.len() != reps
        || pf.qs_a1.len() != reps
        || pf.qs_a0.len() != reps
        || pf.openings.len() != reps
    {
        return Err(Error::Shape);
    }
    for shift in &pf.mask_shifts {
        if shift.len() != layout.total_wires {
            return Err(Error::Shape);
        }
    }

    let chi_seed = derive_chi_seed(
        &pk.pk_digest,
        order.order_id,
        order.note_balance,
        &order.ciphertext,
        &pf.tree_roots,
        &pf.masked_witness,
        &pf.mask_shifts,
        &pf.rlwe_tags,
    );
    let delta_indices = derive_delta_indices(&chi_seed, &pf.qs_a1, &pf.qs_a0, reps);

    let mut raw_buf = vec![0u8; layout.total_wires * 16];
    let mut leaf_buf = vec![0u128; layout.total_wires];
    let mut q_vec = vec![Gr128_5::ZERO; layout.total_wires];
    let mut q_u = vec![Gr128_5::ZERO; RLWE_N];

    for rep in 0..reps {
        let j_star = delta_indices[rep];
        let delta = Gr128_5::from_bits5(j_star as u8);
        let (leaves, root) = pf.openings[rep].reconstruct_leaves(j_star);
        if root != pf.tree_roots[rep] {
            return Err(Error::Admission);
        }

        // Recompute Q^(rep)[i] = sum_{j != j*} (Delta - gamma_j) * v_j[i] + d^(rep)[i] * Delta.
        for q_slot in &mut q_vec {
            *q_slot = Gr128_5::ZERO;
        }
        for j in 0..32 {
            let Some(seed) = leaves[j] else {
                continue;
            };
            Ggm32Tree::expand_leaf_wires(&seed, layout.total_wires, &mut raw_buf, &mut leaf_buf);
            // Delta - gamma_j has each coordinate in {-1, 0, 1}.
            let mut signs = [0i8; 5];
            for d in 0..5 {
                let db = ((j_star >> d) & 1) as i8;
                let gb = ((j >> d) & 1) as i8;
                signs[d] = db - gb;
            }
            for i in 0..layout.total_wires {
                let x = leaf_buf[i];
                for d in 0..5 {
                    match signs[d] {
                        1 => q_vec[i].0[d] = q_vec[i].0[d].wrapping_add(x),
                        -1 => q_vec[i].0[d] = q_vec[i].0[d].wrapping_sub(x),
                        _ => {}
                    }
                }
            }
        }
        for i in 0..layout.total_wires {
            let d_i = if rep == 0 {
                pf.masked_witness[i]
            } else {
                pf.masked_witness[i].wrapping_add(pf.mask_shifts[rep - 1][i])
            };
            for d in 0..5 {
                if ((j_star >> d) & 1) != 0 {
                    q_vec[i].0[d] = q_vec[i].0[d].wrapping_add(d_i);
                }
            }
        }

        // 1. Verify RLWE linear ciphertext relation:
        //    V_c0' = c0*Delta - (b*Q_u + Q_e0 + 2^80*Q_m), V_c1' = c1*Delta - (a*Q_u + Q_e1).
        for i in 0..RLWE_N {
            q_u[i] = q_vec[layout.u_pos + i] - q_vec[layout.u_neg + i];
        }
        let (prod_a, prod_b) = mul_ntt_by_gr128_poly(&pk.a_ntt, &pk.b_ntt, &q_u);
        let two_delta = delta.scale_u128(2);
        let mut v_c0 = vec![[0u128; 5]; RLWE_N];
        let mut v_c1 = vec![[0u128; 5]; RLWE_N];
        for i in 0..RLWE_N {
            let q_e0 = q_vec[layout.e0_b0 + i]
                + q_vec[layout.e0_b1 + i]
                + q_vec[layout.e0_b2 + i].scale_u128(2)
                - two_delta;
            let q_e1 = q_vec[layout.e1_b0 + i]
                + q_vec[layout.e1_b1 + i]
                + q_vec[layout.e1_b2 + i].scale_u128(2)
                - two_delta;
            let c0_d = delta.scale_u128(order.ciphertext.c0.0[i]);
            let c1_d = delta.scale_u128(order.ciphertext.c1.0[i]);
            for d in 0..5 {
                v_c0[i][d] = c0_d.0[d].wrapping_sub(prod_b[i][d].wrapping_add(q_e0.0[d]));
                v_c1[i][d] = c1_d.0[d].wrapping_sub(prod_a[i][d].wrapping_add(q_e1.0[d]));
            }
        }
        for k in 0..params.num_ticks {
            let q_mb = q_vec[layout.m_buy + k];
            let q_ms = q_vec[layout.m_sell + k];
            for d in 0..5 {
                v_c0[k][d] = v_c0[k][d].wrapping_sub(q_mb.0[d].wrapping_shl(DELTA_SHIFT));
                v_c0[params.num_ticks + k][d] = v_c0[params.num_ticks + k][d]
                    .wrapping_sub(q_ms.0[d].wrapping_shl(DELTA_SHIFT));
            }
        }
        if hash_rlwe_vole_tags(&v_c0, &v_c1) != pf.rlwe_tags[rep] {
            return Err(Error::Admission);
        }

        // 2. Verify QuickSilver batched quadratic constraints.
        let lhs = eval_qs_verifier(layout, effective_cap, &q_vec, delta, &chi_seed, rep);
        let rhs = (-pf.qs_a1[rep]) * delta + pf.qs_a0[rep];
        if lhs != rhs {
            return Err(Error::Admission);
        }
    }

    Ok(())
}

// ===============================================================================================
// Section 5: Smudged (t, N) Threshold Decryption over GR(2^128, 5)
// ===============================================================================================

/// Partial decryption broadcast by one custodian in the active quorum `S` (`|S| = t`).
#[derive(Clone, Debug)]
pub struct PartialDecryption {
    pub custodian_id: usize,
    pub active_set_ids: Vec<usize>,
    pub d_poly: Rlwe128Poly,
}

/// Sample centered sub-Gaussian Irwin-Hall smudging noise (`sum` of 12 independent uniform samples
/// on `[-2^{sigma-1}, 2^{sigma-1})`), yielding exact standard deviation `2^sigma` and bounded
/// infinity norm `<= 3 * 2^sigma`.
fn sample_smudge_poly(smudge_sigma_bits: u32, rng: &mut XofRng) -> Rlwe128Poly {
    let half_shift = smudge_sigma_bits - 1;
    let mask: u128 = (1u128 << smudge_sigma_bits) - 1; // width 2^sigma => centered [-2^{sigma-1}, 2^{sigma-1})
    let half: i128 = 1i128 << half_shift;
    let mut out = vec![0u128; RLWE_N];
    for slot in &mut out {
        let mut acc: i128 = 0;
        for _ in 0..12 {
            let raw = ((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64)) & mask;
            acc += (raw as i128) - half;
        }
        *slot = acc as u128;
    }
    Rlwe128Poly(out)
}

impl CustodianKeyShare {
    /// Compute custodian `j`'s smudged partial decryption `d_j = c1 * s_tilde_j + e_smudge_j`,
    /// where `s_tilde_j = pi_0(lambda_{S, j} * s_j) in Z_{2^128}[X]/(X^4096+1)` converts the
    /// `(t, N)` `GR(2^128, 5)` Shamir share into an exact additive `(t, t)` share for `active_ids`.
    pub fn partial_decrypt(
        &self,
        ct: &Rlwe128Ciphertext,
        active_ids: &[usize],
        smudge_sigma_bits: u32,
        rng: &mut XofRng,
    ) -> Result<PartialDecryption, Error> {
        if active_ids.is_empty() || active_ids.len() > MAX_CUSTODIANS {
            return Err(Error::Share);
        }
        if smudge_sigma_bits < 52 || smudge_sigma_bits > 68 {
            return Err(Error::Shape);
        }
        let mut sorted_ids = active_ids.to_vec();
        sorted_ids.sort_unstable();
        sorted_ids.dedup();
        if sorted_ids.len() != active_ids.len() {
            return Err(Error::Share);
        }
        let my_pos = sorted_ids
            .iter()
            .position(|&id| id == self.custodian_id)
            .ok_or(Error::Share)?;
        let mut pts = Vec::with_capacity(sorted_ids.len());
        for &id in &sorted_ids {
            pts.push(Gr128_5::teichmuller_point(id)?);
        }
        let lam = lagrange_coeffs_at_zero(&pts)?;
        let my_lam = lam[my_pos];

        // Share conversion: s_tilde_j(X) = pi_0(lambda_{S, j} * s_j(X)) in R.
        let mut s_tilde = Vec::with_capacity(RLWE_N);
        for m in 0..RLWE_N {
            s_tilde.push((my_lam * self.secret_share[m]).const_term());
        }
        let s_tilde_poly = Rlwe128Poly(s_tilde);
        let mut d_poly = ct.c1.mul_negacyclic(&s_tilde_poly);
        let smudge = sample_smudge_poly(smudge_sigma_bits, rng);
        d_poly.add_assign(&smudge);

        Ok(PartialDecryption {
            custodian_id: self.custodian_id,
            active_set_ids: sorted_ids,
            d_poly,
        })
    }
}

/// Decrypted aggregate demand & supply curves (the ONLY plaintext revealed by threshold decryption).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateCurves {
    /// Cumulative buy demand at each tick `k` (`buy[0] >= buy[1] >= ... >= buy[B-1]`).
    pub buy_demand: Vec<u64>,
    /// Cumulative sell supply at each tick `k` (`sell[0] <= sell[1] <= ... <= sell[B-1]`).
    pub sell_supply: Vec<u64>,
}

impl AggregateCurves {
    /// Incremental buy demand with exact limit tick `k` (`buy[k] - buy[k+1]`).
    pub fn buy_bucket(&self, k: usize) -> u64 {
        let cur = self.buy_demand[k];
        let next = if k + 1 < self.buy_demand.len() {
            self.buy_demand[k + 1]
        } else {
            0
        };
        cur.saturating_sub(next)
    }

    /// Incremental sell supply with exact limit tick `k` (`sell[k] - sell[k-1]`).
    pub fn sell_bucket(&self, k: usize) -> u64 {
        let cur = self.sell_supply[k];
        let prev = if k > 0 { self.sell_supply[k - 1] } else { 0 };
        cur.saturating_sub(prev)
    }
}

/// Combine `t` smudged partial decryptions to recover ONLY the aggregate buy/sell demand curves.
pub fn combine_partial_decryptions(
    ct: &Rlwe128Ciphertext,
    partials: &[PartialDecryption],
    threshold: usize,
    num_ticks: usize,
) -> Result<AggregateCurves, Error> {
    if threshold == 0 || partials.len() != threshold || num_ticks == 0 || num_ticks > MAX_TICKS {
        return Err(Error::Share);
    }
    let expected_set = &partials[0].active_set_ids;
    if expected_set.len() != threshold {
        return Err(Error::Share);
    }
    let mut seen_ids = Vec::with_capacity(threshold);
    for p in partials {
        if &p.active_set_ids != expected_set || p.d_poly.0.len() != RLWE_N {
            return Err(Error::Deviation);
        }
        seen_ids.push(p.custodian_id);
    }
    seen_ids.sort_unstable();
    if &seen_ids != expected_set {
        return Err(Error::Deviation);
    }

    let mut noisy = ct.c0.clone();
    for p in partials {
        noisy.add_assign(&p.d_poly);
    }

    // Exact nearest-multiple rounding: m_k = ((noisy[k] + 2^79) mod 2^128) >> 80.
    let mut buy_demand = Vec::with_capacity(num_ticks);
    let mut sell_supply = Vec::with_capacity(num_ticks);
    for k in 0..num_ticks {
        let mb = noisy.0[k].wrapping_add(ROUND_HALF) >> DELTA_SHIFT;
        let ms = noisy.0[num_ticks + k].wrapping_add(ROUND_HALF) >> DELTA_SHIFT;
        if mb >= (1u128 << MSG_BITS) || ms >= (1u128 << MSG_BITS) {
            return Err(Error::Deviation);
        }
        buy_demand.push(mb as u64);
        sell_supply.push(ms as u64);
    }
    // Unused coefficients must decode to 0.
    for k in (2 * num_ticks)..RLWE_N {
        let mz = noisy.0[k].wrapping_add(ROUND_HALF) >> DELTA_SHIFT;
        if mz != 0 {
            return Err(Error::Deviation);
        }
    }
    // Decrypted aggregate curves must preserve monotonicity.
    for k in 0..(num_ticks - 1) {
        if buy_demand[k + 1] > buy_demand[k] || sell_supply[k] > sell_supply[k + 1] {
            return Err(Error::Deviation);
        }
    }

    Ok(AggregateCurves {
        buy_demand,
        sell_supply,
    })
}

// ===============================================================================================
// Section 6: Hybrid Limit-Curve + Constant-Product AMM Clearing & Sqrt-Free `@farkas_cert`
// ===============================================================================================

/// Discrete strictly increasing price grid `P_k = prices[k] / scale`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriceGrid {
    pub scale: u64,
    pub prices: Vec<u64>,
}

impl PriceGrid {
    pub fn linear(num_ticks: usize, scale: u64, base_price: u64, step: u64) -> Result<Self, Error> {
        if num_ticks == 0 || num_ticks > MAX_TICKS || scale == 0 || base_price == 0 || step == 0 {
            return Err(Error::Shape);
        }
        let mut prices = Vec::with_capacity(num_ticks);
        for k in 0..num_ticks {
            let p = base_price
                .checked_add((k as u64).checked_mul(step).ok_or(Error::Shape)?)
                .ok_or(Error::Shape)?;
            prices.push(p);
        }
        Ok(Self { scale, prices })
    }

    pub fn validate(&self) -> Result<(), Error> {
        if self.scale == 0 || self.prices.is_empty() || self.prices.len() > MAX_TICKS {
            return Err(Error::Shape);
        }
        if self.prices[0] == 0 {
            return Err(Error::Shape);
        }
        for k in 0..(self.prices.len() - 1) {
            if self.prices[k + 1] <= self.prices[k] {
                return Err(Error::Shape);
            }
        }
        Ok(())
    }
}

/// Constant-product AMM pool with reserves `(r1, r2)` and fee `gamma = fee_num / fee_den in (0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AmmPool {
    pub r1: u64,
    pub r2: u64,
    pub fee_num: u64,
    pub fee_den: u64,
}

impl AmmPool {
    pub fn validate(&self) -> Result<(), Error> {
        if self.r1 == 0 || self.r2 == 0 || self.fee_num == 0 || self.fee_num > self.fee_den {
            return Err(Error::Shape);
        }
        Ok(())
    }

    /// Check exact integer constant-product invariant for net batch trade `(delta1, delta2)`.
    ///
    /// Convention: `delta_k > 0` means the batch RECEIVES asset `k` from the pool; `delta_k < 0`
    /// means the batch TENDERS `-delta_k` of asset `k` to the pool.
    pub fn is_trade_feasible(&self, delta1: i128, delta2: i128) -> bool {
        if self.validate().is_err() {
            return false;
        }
        if delta1 == 0 && delta2 == 0 {
            return true;
        }
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let rhs = &d * &r1 * &r2;
        if delta1 < 0 && delta2 >= 0 {
            // Direction 1 -> 2: batch tenders d1 = -delta1 of asset 1, receives l2 = delta2 of asset 2.
            let d1 = BigUint::from(delta1.unsigned_abs());
            let l2 = BigUint::from(delta2 as u128);
            if l2 >= r2 {
                return false;
            }
            let lhs = (&d * &r1 + &n * &d1) * (&r2 - &l2);
            lhs >= rhs
        } else if delta1 >= 0 && delta2 < 0 {
            // Direction 2 -> 1: batch tenders d2 = -delta2 of asset 2, receives l1 = delta1 of asset 1.
            let l1 = BigUint::from(delta1 as u128);
            let d2 = BigUint::from(delta2.unsigned_abs());
            if l1 >= r1 {
                return false;
            }
            let lhs = (&d * &r2 + &n * &d2) * (&r1 - &l1);
            lhs >= rhs
        } else {
            false
        }
    }

    /// Optimal integer trade `(delta1, delta2)` at dual price `(nu1, nu2)` maximizing
    /// `nu1 * delta1 + nu2 * delta2` subject to exact integer pool feasibility.
    pub fn optimal_trade_at(&self, nu1: u128, nu2: u128) -> (i128, i128) {
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let b_nu1 = BigUint::from(nu1);
        let b_nu2 = BigUint::from(nu2);

        let lhs12 = &n * &b_nu2 * &r2;
        let rhs12 = &d * &b_nu1 * &r1;
        let lhs21 = &n * &b_nu1 * &r1;
        let rhs21 = &d * &b_nu2 * &r2;

        if lhs12 > rhs12 {
            // Direction 1 -> 2: batch sells asset 1 to pool (`delta1 = -d1`, `delta2 = +l2`).
            // Continuous optimal d1 = (sqrt(n*d*nu2*R1*R2 / nu1) - d*R1) / n.
            let radicand = (&n * &d * &b_nu2 * &r1 * &r2) / &b_nu1;
            let root = radicand.sqrt();
            let base = &d * &r1;
            if root <= base {
                return (0, 0);
            }
            let d1_est = ((&root - &base) / &n).to_u128().unwrap_or(0);
            self.best_integer_dir12(nu1, nu2, d1_est)
        } else if lhs21 > rhs21 {
            // Direction 2 -> 1: batch buys asset 1 from pool (`delta1 = +l1`, `delta2 = -d2`).
            let radicand = (&n * &d * &b_nu1 * &r1 * &r2) / &b_nu2;
            let root = radicand.sqrt();
            let base = &d * &r2;
            if root <= base {
                return (0, 0);
            }
            let d2_est = ((&root - &base) / &n).to_u128().unwrap_or(0);
            self.best_integer_dir21(nu1, nu2, d2_est)
        } else {
            (0, 0)
        }
    }

    /// Exact max integer asset-2 output `l2` for tendering `d1` of asset 1.
    pub fn out2_for_in1(&self, d1: u128) -> u128 {
        if d1 == 0 {
            return 0;
        }
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let bd1 = BigUint::from(d1);
        let num = &n * &r2 * &bd1;
        let den = &d * &r1 + &n * &bd1;
        (num / den).to_u128().unwrap_or(0)
    }

    /// Exact max integer asset-1 output `l1` for tendering `d2` of asset 2.
    pub fn out1_for_in2(&self, d2: u128) -> u128 {
        if d2 == 0 {
            return 0;
        }
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let bd2 = BigUint::from(d2);
        let num = &n * &r1 * &bd2;
        let den = &d * &r2 + &n * &bd2;
        (num / den).to_u128().unwrap_or(0)
    }

    /// Exact minimum integer asset-2 input `d2` required to receive `l1 < r1` of asset 1.
    pub fn min_in2_for_out1(&self, l1: u128) -> Option<u128> {
        if l1 == 0 {
            return Some(0);
        }
        if l1 >= self.r1 as u128 {
            return None;
        }
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let bl1 = BigUint::from(l1);
        // (d*r2 + n*d2)*(r1 - l1) >= d*r1*r2  <=>  n*d2*(r1 - l1) >= d*r2*l1
        let num = &d * &r2 * &bl1;
        let den = &n * (&r1 - &bl1);
        let d2 = num.div_ceil(&den);
        d2.to_u128()
    }

    fn best_integer_dir12(&self, nu1: u128, nu2: u128, d1_center: u128) -> (i128, i128) {
        let mut best_val = BigInt::zero();
        let mut best_trade = (0i128, 0i128);
        let lo = d1_center.saturating_sub(2);
        let hi = d1_center.saturating_add(2);
        for d1 in lo..=hi {
            let l2 = self.out2_for_in1(d1);
            let val = BigInt::from(nu2) * BigInt::from(l2) - BigInt::from(nu1) * BigInt::from(d1);
            if val > best_val && self.is_trade_feasible(-(d1 as i128), l2 as i128) {
                best_val = val;
                best_trade = (-(d1 as i128), l2 as i128);
            }
        }
        best_trade
    }

    fn best_integer_dir21(&self, nu1: u128, nu2: u128, d2_center: u128) -> (i128, i128) {
        let mut best_val = BigInt::zero();
        let mut best_trade = (0i128, 0i128);
        let lo = d2_center.saturating_sub(2);
        let hi = d2_center.saturating_add(2);
        for d2 in lo..=hi {
            let l1 = self.out1_for_in2(d2);
            let val = BigInt::from(nu1) * BigInt::from(l1) - BigInt::from(nu2) * BigInt::from(d2);
            if val > best_val && self.is_trade_feasible(l1 as i128, -(d2 as i128)) {
                best_val = val;
                best_trade = (l1 as i128, -(d2 as i128));
            }
        }
        best_trade
    }
}

/// Active arbitrage direction certified for a constant-product AMM pool in `@farkas_cert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolArbDirection {
    /// Pool buys Asset 1 / sells Asset 2 (`n_i * nu2 * R2 > d_i * nu1 * R1`).
    Dir12,
    /// Pool sells Asset 1 / buys Asset 2 (`n_i * nu1 * R1 > d_i * nu2 * R2`).
    Dir21,
    /// Fee deadzone (`n_i * nu2 * R2 <= d_i * nu1 * R1` and `n_i * nu1 * R1 <= d_i * nu2 * R2`).
    Deadzone,
}

/// Per-pool sqrt-free integer Fenchel dual witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolFarkasWitness {
    pub direction: PoolArbDirection,
    /// Integer floor witness `s_i = floor(sqrt(d_i * nu1 * nu2 * R1 * R2 / n_i))` verified via
    /// pure integer multiplication `n_i * s_i^2 <= d_i * nu1 * nu2 * R1 * R2` (0 for `Deadzone`).
    pub sqrt_floor_s: BigUint,
    /// Primal Asset-1 trade `Delta_{i, 1}` executed against pool `i`.
    pub trade_delta1: i128,
    /// Primal Asset-2 trade `Delta_{i, 2}` executed against pool `i`.
    pub trade_delta2: i128,
}

/// Sqrt-free integer Fenchel dual optimality certificate (`@farkas_cert`).
///
/// Certifies that the primal allocation `(buy_fills, sell_fills, pool_trades)` achieves global
/// optimality gap `g_hat(nu, s) - U(Psi) <= certified_gap_bound` using pure integer arithmetic
/// with zero floats and zero square roots in [`verify_farkas_cert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerFarkasCert {
    /// Positive dual price for Asset 1 (`nu1 > 0`).
    pub nu1: u128,
    /// Positive dual price for Asset 2 (`nu2 = dual_scale * grid.scale > 0`).
    pub nu2: u128,
    /// Per-pool integer floor witnesses & primal trades.
    pub pool_witnesses: Vec<PoolFarkasWitness>,
    /// Per-tick primal buy fills `x_buy[k] in [0, Delta D_buy[k]]`.
    pub buy_fills: Vec<u64>,
    /// Per-tick primal sell fills `x_sell[k] in [0, Delta D_sell[k]]`.
    pub sell_fills: Vec<u64>,
    /// Common integer denominator `D_lcm = lcm_i(fee_num_i)`.
    pub common_denom: BigUint,
    /// `D_lcm * U(Psi)` (exact integer).
    pub primal_utility_scaled: BigInt,
    /// `D_lcm * g_hat(nu, s)` (exact integer upper bound on irrational Fenchel dual `g(nu)`).
    pub dual_upper_scaled: BigInt,
    /// Certified upper bound `epsilon` on `g_hat(nu, s) - U(Psi)` (in `nu2`-scaled units).
    pub certified_gap_bound: BigUint,
}

fn eval_dual_and_witnesses(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
    nu1: u128,
    nu2: u128,
    pool_trades: &[(i128, i128)],
) -> Result<(BigUint, BigInt, Vec<PoolFarkasWitness>), Error> {
    if nu1 == 0 || nu2 == 0 || nu2 % (grid.scale as u128) != 0 {
        return Err(Error::Certificate);
    }
    let alpha = nu2 / (grid.scale as u128);
    let mut common_denom = BigUint::from(1u64);
    for pool in pools {
        pool.validate()?;
        common_denom = common_denom.lcm(&BigUint::from(pool.fee_num));
    }

    // Limit-book Fenchel conjugate U_bar_book(nu).
    let mut book_dual = BigInt::zero();
    for k in 0..grid.prices.len() {
        let pk = BigInt::from(alpha * (grid.prices[k] as u128));
        let b_nu1 = BigInt::from(nu1);
        if pk > b_nu1 {
            book_dual += (&pk - &b_nu1) * BigInt::from(curves.buy_bucket(k));
        }
        if b_nu1 > pk {
            book_dual += (&b_nu1 - &pk) * BigInt::from(curves.sell_bucket(k));
        }
    }
    let mut dual_upper_scaled = book_dual * BigInt::from(common_denom.clone());

    let mut witnesses = Vec::with_capacity(pools.len());
    for (pool, &(d1, d2)) in pools.iter().zip(pool_trades) {
        let r1 = BigUint::from(pool.r1);
        let r2 = BigUint::from(pool.r2);
        let n = BigUint::from(pool.fee_num);
        let d = BigUint::from(pool.fee_den);
        let b_nu1 = BigUint::from(nu1);
        let b_nu2 = BigUint::from(nu2);

        let lhs12 = &n * &b_nu2 * &r2;
        let rhs12 = &d * &b_nu1 * &r1;
        let lhs21 = &n * &b_nu1 * &r1;
        let rhs21 = &d * &b_nu2 * &r2;
        let mult = &common_denom / &n;

        if lhs12 > rhs12 {
            let rad = (&d * &b_nu1 * &b_nu2 * &r1 * &r2) / &n;
            let s = rad.sqrt();
            // arb_hat_num = n*nu2*R2 + d*nu1*R1 - 2*n*s
            let arb_num = BigInt::from(&lhs12 + &rhs12) - BigInt::from(2u64) * BigInt::from(&n * &s);
            dual_upper_scaled += arb_num * BigInt::from(mult);
            witnesses.push(PoolFarkasWitness {
                direction: PoolArbDirection::Dir12,
                sqrt_floor_s: s,
                trade_delta1: d1,
                trade_delta2: d2,
            });
        } else if lhs21 > rhs21 {
            let rad = (&d * &b_nu1 * &b_nu2 * &r1 * &r2) / &n;
            let s = rad.sqrt();
            // arb_hat_num = n*nu1*R1 + d*nu2*R2 - 2*n*s
            let arb_num = BigInt::from(&lhs21 + &rhs21) - BigInt::from(2u64) * BigInt::from(&n * &s);
            dual_upper_scaled += arb_num * BigInt::from(mult);
            witnesses.push(PoolFarkasWitness {
                direction: PoolArbDirection::Dir21,
                sqrt_floor_s: s,
                trade_delta1: d1,
                trade_delta2: d2,
            });
        } else {
            witnesses.push(PoolFarkasWitness {
                direction: PoolArbDirection::Deadzone,
                sqrt_floor_s: BigUint::zero(),
                trade_delta1: d1,
                trade_delta2: d2,
            });
        }
    }

    Ok((common_denom, dual_upper_scaled, witnesses))
}

/// Prove (construct) a sqrt-free integer Fenchel dual optimality certificate `@farkas_cert` for a
/// clearing allocation `(buy_fills, sell_fills, pool_trades)` against `curves` and `pools`.
pub fn prove_farkas_cert(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
    initial_nu1: u128,
    buy_fills: &[u64],
    sell_fills: &[u64],
    pool_trades: &[(i128, i128)],
    gap_tolerance: u128,
) -> Result<IntegerFarkasCert, Error> {
    grid.validate()?;
    let b = grid.prices.len();
    if curves.buy_demand.len() != b
        || curves.sell_supply.len() != b
        || buy_fills.len() != b
        || sell_fills.len() != b
        || pools.len() != pool_trades.len()
    {
        return Err(Error::Shape);
    }

    let nu2 = grid.scale as u128;
    // Minimize convex integer dual objective g_hat(nu1, nu2) over nu1 in [p_0, p_{B-1}] via
    // exact discrete golden/ternary search (starting from initial_nu1).
    let mut lo = grid.prices[0] as u128;
    let mut hi = grid.prices[b - 1] as u128;
    let mut best_nu1 = initial_nu1.clamp(lo, hi);
    let (_, mut best_dual, _) = eval_dual_and_witnesses(grid, curves, pools, best_nu1, nu2, pool_trades)?;

    while hi.saturating_sub(lo) > 6 {
        let m1 = lo + (hi - lo) / 3;
        let m2 = hi - (hi - lo) / 3;
        let (_, d1, _) = eval_dual_and_witnesses(grid, curves, pools, m1, nu2, pool_trades)?;
        let (_, d2, _) = eval_dual_and_witnesses(grid, curves, pools, m2, nu2, pool_trades)?;
        if d1 <= d2 {
            hi = m2;
            if d1 < best_dual {
                best_dual = d1;
                best_nu1 = m1;
            }
        } else {
            lo = m1;
            if d2 < best_dual {
                best_dual = d2;
                best_nu1 = m2;
            }
        }
    }
    for cand in lo..=hi {
        let (_, dc, _) = eval_dual_and_witnesses(grid, curves, pools, cand, nu2, pool_trades)?;
        if dc < best_dual {
            best_dual = dc;
            best_nu1 = cand;
        }
    }

    let (common_denom, dual_upper_scaled, pool_witnesses) =
        eval_dual_and_witnesses(grid, curves, pools, best_nu1, nu2, pool_trades)?;

    let mut primal = BigInt::zero();
    for k in 0..b {
        primal += BigInt::from(grid.prices[k]) * BigInt::from(buy_fills[k]);
        primal -= BigInt::from(grid.prices[k]) * BigInt::from(sell_fills[k]);
    }
    for &(_, d2) in pool_trades {
        primal += BigInt::from(nu2) * BigInt::from(d2);
    }
    let primal_utility_scaled = primal * BigInt::from(common_denom.clone());

    let cert = IntegerFarkasCert {
        nu1: best_nu1,
        nu2,
        pool_witnesses,
        buy_fills: buy_fills.to_vec(),
        sell_fills: sell_fills.to_vec(),
        common_denom,
        primal_utility_scaled,
        dual_upper_scaled,
        certified_gap_bound: BigUint::from(gap_tolerance),
    };
    verify_farkas_cert(grid, curves, pools, &cert)?;
    Ok(cert)
}

/// **Sqrt-Free Integer Fenchel `@farkas_cert` Verifier** (zero floats, zero `sqrt` calls!).
///
/// Independently verifies:
/// 1. Positive dual prices `nu1 > 0`, `nu2 > 0` with `grid.scale | nu2`.
/// 2. Limit-order capacity bounds `0 <= buy_fills[k] <= buy_bucket(k)`,
///    `0 <= sell_fills[k] <= sell_bucket(k)`.
/// 3. Exact integer constant-product feasibility of every AMM pool trade.
/// 4. Exact Asset-1 flow conservation `sum buy_fills - sum sell_fills == sum pool_trade_delta1`.
/// 5. Per-pool sqrt-free integer inequality:
///    - `Dir12` / `Dir21`: `n_i * s_i^2 <= d_i * nu1 * nu2 * R1 * R2`
///    - `Deadzone`: `n_i * nu2 * R2 <= d_i * nu1 * R1` AND `n_i * nu1 * R1 <= d_i * nu2 * R2`.
/// 6. Exact recomputation of `primal_utility_scaled` and `dual_upper_scaled` over `D_lcm`.
/// 7. Global primal-dual gap `0 <= dual_upper_scaled - primal_utility_scaled <= D_lcm * epsilon`.
pub fn verify_farkas_cert(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
    cert: &IntegerFarkasCert,
) -> Result<(), Error> {
    grid.validate()?;
    let b = grid.prices.len();
    if curves.buy_demand.len() != b
        || curves.sell_supply.len() != b
        || cert.buy_fills.len() != b
        || cert.sell_fills.len() != b
        || cert.pool_witnesses.len() != pools.len()
    {
        return Err(Error::Shape);
    }
    if cert.nu1 == 0 || cert.nu2 == 0 || cert.nu2 % (grid.scale as u128) != 0 {
        return Err(Error::Certificate);
    }
    let alpha = cert.nu2 / (grid.scale as u128);

    // 1. Check limit-order fill bounds and accumulate net Asset-1 flow & primal utility.
    let mut net_book_asset1: i128 = 0;
    let mut primal_unscaled = BigInt::zero();
    for k in 0..b {
        if cert.buy_fills[k] > curves.buy_bucket(k) || cert.sell_fills[k] > curves.sell_bucket(k) {
            return Err(Error::Certificate);
        }
        net_book_asset1 += cert.buy_fills[k] as i128;
        net_book_asset1 -= cert.sell_fills[k] as i128;
        let pk = BigInt::from(alpha * (grid.prices[k] as u128));
        primal_unscaled += &pk * BigInt::from(cert.buy_fills[k]);
        primal_unscaled -= &pk * BigInt::from(cert.sell_fills[k]);
    }

    // 2. Check pool feasibility, conservation, and recompute common_denom = lcm_i(fee_num_i).
    let mut net_pool_asset1: i128 = 0;
    let mut common_denom = BigUint::from(1u64);
    for (pool, wit) in pools.iter().zip(&cert.pool_witnesses) {
        pool.validate()?;
        if !pool.is_trade_feasible(wit.trade_delta1, wit.trade_delta2) {
            return Err(Error::Certificate);
        }
        net_pool_asset1 += wit.trade_delta1;
        primal_unscaled += BigInt::from(cert.nu2) * BigInt::from(wit.trade_delta2);
        common_denom = common_denom.lcm(&BigUint::from(pool.fee_num));
    }
    if net_book_asset1 != net_pool_asset1 {
        return Err(Error::Certificate);
    }
    if cert.common_denom != common_denom {
        return Err(Error::Certificate);
    }

    // 3. Recompute limit-book Fenchel conjugate + per-pool sqrt-free integer upper bounds.
    let b_nu1 = BigInt::from(cert.nu1);
    let mut book_dual = BigInt::zero();
    for k in 0..b {
        let pk = BigInt::from(alpha * (grid.prices[k] as u128));
        if pk > b_nu1 {
            book_dual += (&pk - &b_nu1) * BigInt::from(curves.buy_bucket(k));
        }
        if b_nu1 > pk {
            book_dual += (&b_nu1 - &pk) * BigInt::from(curves.sell_bucket(k));
        }
    }
    let mut dual_upper_scaled = book_dual * BigInt::from(common_denom.clone());

    let u_nu1 = BigUint::from(cert.nu1);
    let u_nu2 = BigUint::from(cert.nu2);
    for (pool, wit) in pools.iter().zip(&cert.pool_witnesses) {
        let r1 = BigUint::from(pool.r1);
        let r2 = BigUint::from(pool.r2);
        let n = BigUint::from(pool.fee_num);
        let d = BigUint::from(pool.fee_den);
        let mult = &common_denom / &n;

        match wit.direction {
            PoolArbDirection::Dir12 => {
                // Sqrt-free witness check: n_i * s_i^2 <= d_i * nu1 * nu2 * R1 * R2.
                let lhs = &n * &wit.sqrt_floor_s * &wit.sqrt_floor_s;
                let rhs = &d * &u_nu1 * &u_nu2 * &r1 * &r2;
                if lhs > rhs {
                    return Err(Error::Certificate);
                }
                let arb_num = BigInt::from(&n * &u_nu2 * &r2 + &d * &u_nu1 * &r1)
                    - BigInt::from(2u64) * BigInt::from(&n * &wit.sqrt_floor_s);
                dual_upper_scaled += arb_num * BigInt::from(mult);
            }
            PoolArbDirection::Dir21 => {
                // Sqrt-free witness check: n_i * s_i^2 <= d_i * nu1 * nu2 * R1 * R2.
                let lhs = &n * &wit.sqrt_floor_s * &wit.sqrt_floor_s;
                let rhs = &d * &u_nu1 * &u_nu2 * &r1 * &r2;
                if lhs > rhs {
                    return Err(Error::Certificate);
                }
                let arb_num = BigInt::from(&n * &u_nu1 * &r1 + &d * &u_nu2 * &r2)
                    - BigInt::from(2u64) * BigInt::from(&n * &wit.sqrt_floor_s);
                dual_upper_scaled += arb_num * BigInt::from(mult);
            }
            PoolArbDirection::Deadzone => {
                // Both no-arbitrage fee-band inequalities must hold for arb_i(nu) == 0.
                if &n * &u_nu2 * &r2 > &d * &u_nu1 * &r1 || &n * &u_nu1 * &r1 > &d * &u_nu2 * &r2 {
                    return Err(Error::Certificate);
                }
            }
        }
    }

    let primal_utility_scaled = primal_unscaled * BigInt::from(common_denom.clone());
    if cert.primal_utility_scaled != primal_utility_scaled
        || cert.dual_upper_scaled != dual_upper_scaled
    {
        return Err(Error::Certificate);
    }
    if dual_upper_scaled < primal_utility_scaled {
        return Err(Error::Certificate);
    }
    let gap = dual_upper_scaled - primal_utility_scaled;
    let max_gap = BigInt::from(&common_denom * &cert.certified_gap_bound);
    if gap > max_gap {
        return Err(Error::Certificate);
    }
    Ok(())
}

// ===============================================================================================
// Section 7: End-to-End `Rlwe128FlowPool` (Homomorphic Sum -> Threshold Decrypt -> Clear -> Cert)
// ===============================================================================================

/// Public clearing outcome emitted by [`Rlwe128FlowPool::clear_batch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchClearingResult {
    /// Decrypted aggregate curves (the only plaintext revealed by threshold decryption).
    pub aggregate_curves: AggregateCurves,
    /// Canonical uniform clearing tick `k*` (`0..B`).
    pub clearing_tick: usize,
    /// Total cleared Asset-1 volume across limit buyers + AMM pools.
    pub cleared_volume: u64,
    /// Pro-rata fill numerator & denominator for marginal buy orders at `clearing_tick`.
    pub marginal_buy_fill: (u64, u64),
    /// Pro-rata fill numerator & denominator for marginal sell orders at `clearing_tick`.
    pub marginal_sell_fill: (u64, u64),
    /// Executed integer AMM pool trades `(delta1, delta2)`.
    pub pool_trades: Vec<(i128, i128)>,
    /// Verified sqrt-free integer Fenchel dual optimality certificate `@farkas_cert`.
    pub farkas_cert: IntegerFarkasCert,
}

impl BatchClearingResult {
    /// Compute the deterministic individual pro-rata fill for an order given only the public
    /// clearing result (strictly in-the-money orders fill 100%, marginal orders fill pro-rata,
    /// strictly out-of-the-money orders fill 0).
    pub fn order_fill(&self, side: OrderSide) -> u64 {
        match side {
            OrderSide::Empty => 0,
            OrderSide::Buy { max_tick, amount } => {
                let t = usize::from(max_tick);
                if t > self.clearing_tick {
                    amount
                } else if t == self.clearing_tick {
                    let (num, den) = self.marginal_buy_fill;
                    if den == 0 {
                        0
                    } else {
                        ((amount as u128 * num as u128) / den as u128) as u64
                    }
                } else {
                    0
                }
            }
            OrderSide::Sell { min_tick, amount } => {
                let t = usize::from(min_tick);
                if t < self.clearing_tick {
                    amount
                } else if t == self.clearing_tick {
                    let (num, den) = self.marginal_sell_fill;
                    if den == 0 {
                        0
                    } else {
                        ((amount as u128 * num as u128) / den as u128) as u64
                    }
                } else {
                    0
                }
            }
        }
    }
}

/// Clear aggregate monotone buy/sell curves together with constant-product AMM pools at the
/// canonical uniform clearing price tick, returning exact integer fills, pool trades, and a
/// verified [`IntegerFarkasCert`].
pub fn clear_hybrid_batch(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
    gap_tolerance: u128,
) -> Result<BatchClearingResult, Error> {
    grid.validate()?;
    let b = grid.prices.len();
    if curves.buy_demand.len() != b || curves.sell_supply.len() != b {
        return Err(Error::Shape);
    }
    for pool in pools {
        pool.validate()?;
    }

    let nu2 = grid.scale as u128;

    // 1. Find the exact integer dual clearing price `nu1* in [p_0, p_{B-1}]` where aggregate
    //    excess demand (limit buyers + AMM demand - limit sellers - AMM supply) crosses zero.
    //    Because excess demand is monotonically non-increasing in `nu1`, binary search locates
    //    the unique crossing in O(log(p_{B-1} - p_0)) evaluations.
    let excess_at = |nu1: u128| -> (i128, i128, Vec<(i128, i128)>) {
        // Strict excess: buyers strictly above nu1 minus sellers <= nu1 minus AMM Asset-1 supply.
        // Inclusive excess: buyers >= nu1 minus sellers strictly below nu1 minus AMM Asset-1 supply.
        let mut buy_strict: i128 = 0;
        let mut buy_incl: i128 = 0;
        let mut sell_strict: i128 = 0;
        let mut sell_incl: i128 = 0;
        for k in 0..b {
            let pk = grid.prices[k] as u128;
            let bb = curves.buy_bucket(k) as i128;
            let sb = curves.sell_bucket(k) as i128;
            if pk > nu1 {
                buy_strict += bb;
                buy_incl += bb;
            } else if pk == nu1 {
                buy_incl += bb;
            }
            if pk < nu1 {
                sell_strict += sb;
                sell_incl += sb;
            } else if pk == nu1 {
                sell_incl += sb;
            }
        }
        let trades: Vec<(i128, i128)> = pools.iter().map(|p| p.optimal_trade_at(nu1, nu2)).collect();
        let amm_supply: i128 = trades.iter().map(|&(d1, _)| d1).sum();
        let ex_lo = buy_strict - sell_incl - amm_supply;
        let ex_hi = buy_incl - sell_strict - amm_supply;
        (ex_lo, ex_hi, trades)
    };

    // Binary search for the smallest `nu1 in [p_0, p_{B-1}]` with `ex_lo(nu1) <= 0`.
    let p_min = grid.prices[0] as u128;
    let p_max = grid.prices[b - 1] as u128;
    let mut lo = p_min;
    let mut hi = p_max;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let (ex_lo, _, _) = excess_at(mid);
        if ex_lo <= 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let nu1_star = lo;

    // Canonical clearing tick `k*`:
    // - If `nu1_star == p_k`, `k* = k` (exact tick clearing, ties broken low).
    // - If `nu1_star` falls strictly inside `(p_{k-1}, p_k)` (spread bridged purely by AMMs),
    //   pick the lowest tick `k` with `p_k >= nu1_star`.
    let clearing_tick = grid
        .prices
        .iter()
        .position(|&p| (p as u128) >= nu1_star)
        .unwrap_or(b - 1);

    let (_, _, mut pool_trades) = excess_at(nu1_star);

    let mut buy_fills = vec![0u64; b];
    let mut sell_fills = vec![0u64; b];
    let mut buy_strict_sum: i128 = 0;
    let mut sell_strict_sum: i128 = 0;

    let mut exact_tick: Option<usize> = None;
    for k in 0..b {
        let pk = grid.prices[k] as u128;
        if pk > nu1_star {
            let bb = curves.buy_bucket(k);
            buy_fills[k] = bb;
            buy_strict_sum += bb as i128;
        } else if pk < nu1_star {
            let sb = curves.sell_bucket(k);
            sell_fills[k] = sb;
            sell_strict_sum += sb as i128;
        } else {
            exact_tick = Some(k);
        }
    }

    let mut marginal_buy_fill = (0u64, 0u64);
    let mut marginal_sell_fill = (0u64, 0u64);

    if let Some(k_star) = exact_tick {
        let amm_supply: i128 = pool_trades.iter().map(|&(d1, _)| d1).sum();
        let marg_buy_cap = curves.buy_bucket(k_star) as i128;
        let marg_sell_cap = curves.sell_bucket(k_star) as i128;

        // Need: (buy_strict_sum + x_b) - (sell_strict_sum + x_s) == amm_supply
        // <=> x_b - x_s == amm_supply + sell_strict_sum - buy_strict_sum = target_diff.
        // Maximize cleared volume x_b + x_s subject to 0 <= x_b <= marg_buy_cap, 0 <= x_s <= marg_sell_cap.
        let target_diff = amm_supply + sell_strict_sum - buy_strict_sum;

        // Clamp target_diff into [-marg_sell_cap, marg_buy_cap]; if integer AMM rounding overshot
        // by a tiny residual, adjust an active AMM pool's integer trade to preserve conservation.
        let clamped_diff = target_diff.clamp(-marg_sell_cap, marg_buy_cap);
        let amm_adj = clamped_diff - target_diff;
        if amm_adj != 0 {
            adjust_pool_trades_exact(pools, &mut pool_trades, amm_adj)?;
        }

        let (xb, xs) = if clamped_diff >= 0 {
            // x_b = clamped_diff + t, x_s = t; max t = min(marg_buy_cap - clamped_diff, marg_sell_cap).
            let t = (marg_buy_cap - clamped_diff).min(marg_sell_cap);
            (clamped_diff + t, t)
        } else {
            // x_s = (-clamped_diff) + t, x_b = t; max t = min(marg_buy_cap, marg_sell_cap + clamped_diff).
            let need_s = -clamped_diff;
            let t = marg_buy_cap.min(marg_sell_cap - need_s);
            (t, need_s + t)
        };
        buy_fills[k_star] = xb as u64;
        sell_fills[k_star] = xs as u64;
        marginal_buy_fill = (xb as u64, marg_buy_cap as u64);
        marginal_sell_fill = (xs as u64, marg_sell_cap as u64);
    } else {
        // Spread bridged solely by AMM pools: net limit demand `buy_strict_sum - sell_strict_sum`
        // must equal `sum pool_trades.0` exactly.
        let amm_supply: i128 = pool_trades.iter().map(|&(d1, _)| d1).sum();
        let target_amm = buy_strict_sum - sell_strict_sum;
        let amm_adj = target_amm - amm_supply;
        if amm_adj != 0 {
            adjust_pool_trades_exact(pools, &mut pool_trades, amm_adj)?;
        }
    }

    let total_buy_filled: u64 = buy_fills.iter().sum();
    let total_amm_in1: u64 = pool_trades
        .iter()
        .map(|&(d1, _)| if d1 < 0 { d1.unsigned_abs() as u64 } else { 0 })
        .sum();
    let cleared_volume = total_buy_filled + total_amm_in1;

    let farkas_cert = prove_farkas_cert(
        grid,
        curves,
        pools,
        nu1_star,
        &buy_fills,
        &sell_fills,
        &pool_trades,
        gap_tolerance,
    )?;

    Ok(BatchClearingResult {
        aggregate_curves: curves.clone(),
        clearing_tick,
        cleared_volume,
        marginal_buy_fill,
        marginal_sell_fill,
        pool_trades,
        farkas_cert,
    })
}

/// Adjust integer AMM pool trades by `delta_supply` units of Asset 1 while preserving exact
/// integer constant-product feasibility on every pool.
fn adjust_pool_trades_exact(
    pools: &[AmmPool],
    trades: &mut [(i128, i128)],
    mut remaining: i128,
) -> Result<(), Error> {
    if pools.is_empty() {
        return if remaining == 0 {
            Ok(())
        } else {
            Err(Error::Certificate)
        };
    }
    for (pool, trade) in pools.iter().zip(trades.iter_mut()) {
        if remaining == 0 {
            break;
        }
        let target_d1 = trade.0 + remaining;
        if target_d1 == 0 {
            *trade = (0, 0);
            remaining = 0;
        } else if target_d1 < 0 {
            let d1_in = target_d1.unsigned_abs();
            let l2_out = pool.out2_for_in1(d1_in);
            if pool.is_trade_feasible(target_d1, l2_out as i128) {
                *trade = (target_d1, l2_out as i128);
                remaining = 0;
            }
        } else if (target_d1 as u128) < (pool.r1 as u128) {
            if let Some(d2_in) = pool.min_in2_for_out1(target_d1 as u128) {
                if pool.is_trade_feasible(target_d1, -(d2_in as i128)) {
                    *trade = (target_d1, -(d2_in as i128));
                    remaining = 0;
                }
            }
        }
    }
    if remaining == 0 {
        Ok(())
    } else {
        Err(Error::Certificate)
    }
}

/// Stateful 1-step dark batch flow pool over `GR(2^128, 5)` threshold `RLWE mod 2^128`.
///
/// Never receives plaintext orders and never uses commit-reveal:
/// 1. `submit_order` verifies the 1-step `GR(2^128, 5)` VOLE-in-the-Head well-formedness proof and
///    homomorphically accumulates `C_batch += order.ciphertext`.
/// 2. `clear_batch` combines `t` smudged custodian partial decryptions to reveal ONLY the aggregate
///    buy/sell curves, clears against limit curves + constant-product AMM pools, and emits a
///    verified sqrt-free integer Fenchel `@farkas_cert`.
#[derive(Clone, Debug)]
pub struct Rlwe128FlowPool {
    pub params: Rlwe128Params,
    pub pk: Rlwe128PublicKey,
    pub price_grid: PriceGrid,
    pub amm_pools: Vec<AmmPool>,
    pub batch_ciphertext: Rlwe128Ciphertext,
    admitted_ids: Vec<u64>,
}

impl Rlwe128FlowPool {
    pub fn new(
        params: Rlwe128Params,
        pk: Rlwe128PublicKey,
        price_grid: PriceGrid,
        amm_pools: Vec<AmmPool>,
    ) -> Result<Self, Error> {
        params.validate()?;
        price_grid.validate()?;
        if price_grid.prices.len() != params.num_ticks {
            return Err(Error::Shape);
        }
        for pool in &amm_pools {
            pool.validate()?;
        }
        Ok(Self {
            params,
            pk,
            price_grid,
            amm_pools,
            batch_ciphertext: Rlwe128Ciphertext::zero(),
            admitted_ids: Vec::new(),
        })
    }

    pub fn admitted_count(&self) -> usize {
        self.admitted_ids.len()
    }

    /// Admit a 1-step encrypted order after verifying its non-interactive well-formedness proof
    /// and homomorphically add it into `batch_ciphertext`.
    pub fn submit_order(&mut self, order: &EncryptedOrder) -> Result<(), Error> {
        if self.admitted_ids.len() >= self.params.max_batch_orders {
            return Err(Error::Admission);
        }
        if self.admitted_ids.contains(&order.order_id) {
            return Err(Error::Admission);
        }
        verify_order_well_formedness(&self.pk, &self.params, order)?;
        self.batch_ciphertext.add_assign(&order.ciphertext);
        self.admitted_ids.push(order.order_id);
        Ok(())
    }

    /// Run threshold decryption on `batch_ciphertext` using `t` smudged partial decryptions,
    /// clear the aggregate curves + AMM pools, and return the certified [`BatchClearingResult`].
    pub fn clear_batch(
        &self,
        partials: &[PartialDecryption],
        gap_tolerance: u128,
    ) -> Result<BatchClearingResult, Error> {
        let curves = combine_partial_decryptions(
            &self.batch_ciphertext,
            partials,
            self.params.threshold,
            self.params.num_ticks,
        )?;
        clear_hybrid_batch(&self.price_grid, &curves, &self.amm_pools, gap_tolerance)
    }
}

// ===============================================================================================
// Section 8: Comprehensive Unit & Adversarial Tests
// ===============================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_rng(seed: u64) -> XofRng {
        let mut s = [0u8; 32];
        s[..8].copy_from_slice(&seed.to_le_bytes());
        XofRng::from_seed(s)
    }

    /// Direct schoolbook negacyclic multiplication in `Z_{2^128}[X] / (X^4096 + 1)` for testing
    /// exact bit-for-bit agreement with the 5-prime Shoup-NTT path.
    fn poly_mul_negacyclic_schoolbook(a: &Rlwe128Poly, b: &Rlwe128Poly) -> Rlwe128Poly {
        let mut out = vec![0u128; RLWE_N];
        for i in 0..RLWE_N {
            let ai = a.0[i];
            if ai == 0 {
                continue;
            }
            for j in 0..RLWE_N {
                let prod = ai.wrapping_mul(b.0[j]);
                let k = i + j;
                if k < RLWE_N {
                    out[k] = out[k].wrapping_add(prod);
                } else {
                    out[k - RLWE_N] = out[k - RLWE_N].wrapping_sub(prod);
                }
            }
        }
        Rlwe128Poly(out)
    }

    #[test]
    fn gr128_unit_inversion_and_teichmuller_points() {
        // 1. Verify GF(2^5) inverse table for all 31 nonzero elements.
        assert_eq!(gf32_inv(0), None);
        for a in 1..32u8 {
            let inv = gf32_inv(a).expect("nonzero GF(2^5) element must be invertible");
            assert_eq!(gf32_mul(a, inv), 1);
        }

        // 2. Verify non-units (even mod 2) return None.
        assert_eq!(Gr128_5::ZERO.inv(), None);
        assert_eq!(Gr128_5([2, 4, 6, 8, 10]).inv(), None);
        assert_eq!(Gr128_5([1u128 << 127, 0, 2, 0, 4]).inv(), None);

        // 3. Verify all 31 Teichmuller points satisfy tau^32 == tau, tau^31 == 1, and every
        //    pairwise difference tau_i - tau_j (i != j) has an exact Hensel inverse mod 2^128.
        let pts = Gr128_5::teichmuller_points();
        for (i, &p) in pts.iter().enumerate() {
            assert!(p.is_unit(), "point {i} must be a unit");
            assert_eq!(p.pow(31), Gr128_5::ONE, "point {i} must satisfy tau^31 == 1");
            assert_eq!(p.pow(32), p, "point {i} must satisfy tau^32 == tau");
            let p_inv = p.inv().expect("Teichmuller point is invertible");
            assert_eq!(p * p_inv, Gr128_5::ONE);
            for (j, &q) in pts.iter().enumerate() {
                if i == j {
                    continue;
                }
                let diff = p - q;
                let inv = diff
                    .inv()
                    .expect("all pairwise Teichmuller differences are units in GR(2^128, 5)");
                assert_eq!(diff * inv, Gr128_5::ONE);
            }
        }

        // 4. Random full-width GR(2^128, 5) unit inversions + associativity / distributivity.
        let mut rng = test_rng(0x6772_3132_3801);
        for _ in 0..256 {
            let mut a = Gr128_5::random(&mut rng);
            let b = Gr128_5::random(&mut rng);
            let c = Gr128_5::random(&mut rng);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            if !a.is_unit() {
                a.0[0] |= 1;
            }
            let inv = a.inv().expect("odd-mod-2 GR(2^128, 5) element is invertible");
            assert_eq!(a * inv, Gr128_5::ONE);
            assert_eq!(inv * a, Gr128_5::ONE);
        }
    }

    #[test]
    fn gr128_shamir_9_of_13_and_15_of_21_and_berlekamp_welch() {
        let mut rng = test_rng(0x5348_414d_4952);
        let secret: u128 = 0xdead_beef_cafe_babe_0123_4567_89ab_cdef;

        // (9, 13) Shamir: reconstruct from multiple 9-subsets and verify full 13-share corroborator.
        let shares_9_13 = shamir_share_u128(secret, 9, 13, &mut rng).unwrap();
        assert_eq!(shamir_reconstruct_u128(&shares_9_13[0..9], 9).unwrap(), secret);
        assert_eq!(shamir_reconstruct_u128(&shares_9_13[4..13], 9).unwrap(), secret);
        assert_eq!(shamir_reconstruct_u128(&shares_9_13, 9).unwrap(), secret);

        // (15, 21) Shamir: reconstruct from arbitrary 15-subsets and all 21 shares.
        let shares_15_21 = shamir_share_u128(secret, 15, 21, &mut rng).unwrap();
        let odd_first: Vec<Gr128Share> = shares_15_21
            .iter()
            .step_by(2)
            .chain(shares_15_21.iter().skip(1).step_by(2))
            .take(15)
            .copied()
            .collect();
        assert_eq!(shamir_reconstruct_u128(&odd_first, 15).unwrap(), secret);
        assert_eq!(shamir_reconstruct_u128(&shares_15_21, 15).unwrap(), secret);

        // Corroborator rejects 1 tampered share when m > t.
        let mut bad_13 = shares_9_13.clone();
        bad_13[11].value = bad_13[11].value + Gr128_5::from_u128(1u128 << 127);
        assert_eq!(shamir_reconstruct_u128(&bad_13, 9), Err(Error::Deviation));

        // 2-adic Berlekamp-Welch corrects up to (13 - 9)/2 = 2 arbitrary Byzantine shares,
        // INCLUDING stealth zero-divisor corruptions (+2^64 and +2^127) and mixed unit errors!
        let mut stealth_2 = shares_9_13.clone();
        stealth_2[2].value = stealth_2[2].value + Gr128_5([1u128 << 64, 0, 1u128 << 90, 0, 0]);
        stealth_2[10].value = stealth_2[10].value + Gr128_5([0, 0, 0, 1u128 << 127, 0]);
        let (rec, faulty) = shamir_reconstruct_berlekamp_welch(&stealth_2, 9).unwrap();
        assert_eq!(rec, Gr128_5::from_u128(secret));
        assert_eq!(faulty, vec![3, 11]); // 1-indexed custodian IDs

        // Mixed: 1 unit error (mod 2) + 2 high-bit zero-divisor errors in (15, 21) (e_max = 3).
        let mut mixed_3 = shares_15_21.clone();
        mixed_3[0].value = mixed_3[0].value + Gr128_5([1, 0, 1, 0, 0]); // v2 = 0
        mixed_3[7].value = mixed_3[7].value + Gr128_5([0, 1u128 << 37, 0, 0, 0]); // v2 = 37
        mixed_3[19].value = mixed_3[19].value + Gr128_5([0, 0, 0, 0, 1u128 << 127]); // v2 = 127
        let (rec3, faulty3) = shamir_reconstruct_berlekamp_welch(&mixed_3, 15).unwrap();
        assert_eq!(rec3, Gr128_5::from_u128(secret));
        assert_eq!(faulty3, vec![1, 8, 20]);

        // Exceeding e_max = 2 errors in (9, 13) must reject with Deviation.
        let mut too_many = stealth_2.clone();
        too_many[5].value = too_many[5].value + Gr128_5::ONE;
        assert_eq!(
            shamir_reconstruct_berlekamp_welch(&too_many, 9),
            Err(Error::Deviation)
        );
    }

    #[test]
    fn gr128_ntt_matches_schoolbook_exact_mod_2_128() {
        let mut rng = test_rng(0x4e54_5431_3238);
        let a = Rlwe128Poly::random(&mut rng);
        let mut b = Rlwe128Poly::random(&mut rng);
        // Inject extreme edge values (u128::MAX, 0, 1, 2^127).
        b.0[0] = u128::MAX;
        b.0[1] = 1u128 << 127;
        b.0[4095] = u128::MAX;

        let got = a.mul_negacyclic(&b);
        let exp = poly_mul_negacyclic_schoolbook(&a, &b);
        assert_eq!(got, exp);
    }

    #[test]
    fn gr128_64_trader_batch_clearing_and_farkas_cert() {
        let mut rng = test_rng(0x4642_4136_3400);
        let params = Rlwe128Params::new(9, 13).unwrap();
        let (pk, shares) = keygen_threshold(&params, &mut rng).unwrap();
        // 256 ticks from price 1.0000 to 3.5500 (scale = 10_000, step = 100).
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        // Two constant-product AMM pools with 0.3% fee (997/1000) and 0.05% fee (9995/10000).
        let amm_pools = vec![
            AmmPool {
                r1: 80_000,
                r2: 160_000, // spot price 2.0000 (tick 100)
                fee_num: 997,
                fee_den: 1000,
            },
            AmmPool {
                r1: 120_000,
                r2: 252_000, // spot price 2.1000 (tick 110)
                fee_num: 9995,
                fee_den: 10000,
            },
        ];

        let mut pool = Rlwe128FlowPool::new(params, pk.clone(), grid.clone(), amm_pools.clone())
            .unwrap();

        // 64 traders: 32 buyers & 32 sellers spanning diverse limit ticks across 0..256.
        let mut expected_buy = vec![0u64; MAX_TICKS];
        let mut expected_sell = vec![0u64; MAX_TICKS];
        let mut trader_orders = Vec::with_capacity(64);

        for i in 0..64u64 {
            let (side, balance) = if i % 2 == 0 {
                let max_tick = (60 + (i * 5) % 140) as u8; // ticks 60..199
                let amount = 500 + (i * 137) % 4_500;
                for k in 0..=usize::from(max_tick) {
                    expected_buy[k] += amount;
                }
                (OrderSide::Buy { max_tick, amount }, amount + 10_000)
            } else {
                let min_tick = (40 + (i * 7) % 150) as u8; // ticks 40..189
                let amount = 400 + (i * 193) % 4_200;
                for k in usize::from(min_tick)..MAX_TICKS {
                    expected_sell[k] += amount;
                }
                (OrderSide::Sell { min_tick, amount }, amount + 10_000)
            };
            trader_orders.push(side);
            let enc = encrypt_order(&pk, &params, i + 1, side, balance, &mut rng).unwrap();
            pool.submit_order(&enc).unwrap();
        }
        assert_eq!(pool.admitted_count(), 64);

        // Threshold-decrypt using an arbitrary 9-of-13 custodian quorum (e.g. non-contiguous IDs).
        let active_ids = vec![1, 2, 4, 5, 7, 9, 10, 12, 13];
        let partials: Vec<PartialDecryption> = active_ids
            .iter()
            .map(|&id| {
                shares[id - 1]
                    .partial_decrypt(
                        &pool.batch_ciphertext,
                        &active_ids,
                        params.smudge_sigma_bits,
                        &mut rng,
                    )
                    .unwrap()
            })
            .collect();

        // Tolerance: at most 2 scaled ticks of integer-trade rounding across 2 AMM pools.
        let gap_tol = (grid.scale as u128) * 10;
        let result = pool.clear_batch(&partials, gap_tol).unwrap();

        // 1. Exact bit-for-bit aggregate curve recovery (zero noise corruption!).
        assert_eq!(result.aggregate_curves.buy_demand, expected_buy);
        assert_eq!(result.aggregate_curves.sell_supply, expected_sell);
        assert!(result.cleared_volume > 0);

        // 2. Verify `@farkas_cert` independently with zero floats and zero sqrt.
        verify_farkas_cert(&grid, &result.aggregate_curves, &amm_pools, &result.farkas_cert)
            .unwrap();

        // 3. Check individual pro-rata fills respect order capacities & monotonicity.
        let mut filled_buyers = 0u64;
        let mut filled_sellers = 0u64;
        for &side in &trader_orders {
            let f = result.order_fill(side);
            match side {
                OrderSide::Buy { max_tick, amount } => {
                    assert!(f <= amount);
                    if usize::from(max_tick) > result.clearing_tick {
                        assert_eq!(f, amount);
                    } else if usize::from(max_tick) < result.clearing_tick {
                        assert_eq!(f, 0);
                    }
                    filled_buyers += f;
                }
                OrderSide::Sell { min_tick, amount } => {
                    assert!(f <= amount);
                    if usize::from(min_tick) < result.clearing_tick {
                        assert_eq!(f, amount);
                    } else if usize::from(min_tick) > result.clearing_tick {
                        assert_eq!(f, 0);
                    }
                    filled_sellers += f;
                }
                OrderSide::Empty => assert_eq!(f, 0),
            }
        }
        assert!(filled_buyers > 0 && filled_sellers > 0);
    }

    #[test]
    fn gr128_negative_wrap_u128_max_spoofing_rejected() {
        let mut rng = test_rng(0x5350_4f4f_4601);
        let params = Rlwe128Params::new(5, 7).unwrap();
        let (pk, _) = keygen_threshold(&params, &mut rng).unwrap();
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let mut pool = Rlwe128FlowPool::new(params, pk.clone(), grid, vec![]).unwrap();

        // 1. Plaintext validator rejects u128::MAX negative-delta spoofing, (2^48 - 1) wrap
        //    spoofing, non-monotone curves, and balance-exceeding amounts.
        let mut spoof_max = StepCurvePlaintext::from_order_side(
            OrderSide::Buy {
                max_tick: 100,
                amount: 500,
            },
            1_000,
            MAX_TICKS,
            params.max_order_amount,
        )
        .unwrap();
        spoof_max.buy_curve[0] = u128::MAX; // -1 mod 2^128 spoofing
        assert_eq!(
            validate_step_curve_plaintext(&spoof_max, MAX_TICKS, params.max_order_amount),
            Err(Error::Admission)
        );

        let mut spoof_wrap48 = StepCurvePlaintext::from_order_side(
            OrderSide::Sell {
                min_tick: 50,
                amount: 500,
            },
            1_000,
            MAX_TICKS,
            params.max_order_amount,
        )
        .unwrap();
        spoof_wrap48.sell_amount = (1u128 << MSG_BITS) - 1;
        for k in 50..MAX_TICKS {
            spoof_wrap48.sell_curve[k] = spoof_wrap48.sell_amount;
        }
        assert_eq!(
            validate_step_curve_plaintext(&spoof_wrap48, MAX_TICKS, params.max_order_amount),
            Err(Error::Admission)
        );

        let mut spoof_nonmono = StepCurvePlaintext::from_order_side(
            OrderSide::Sell {
                min_tick: 50,
                amount: 500,
            },
            1_000,
            MAX_TICKS,
            params.max_order_amount,
        )
        .unwrap();
        spoof_nonmono.sell_bits[60] = 0; // dip breaks monotonicity b_59=1, b_60=0
        spoof_nonmono.sell_curve[60] = 0;
        assert_eq!(
            validate_step_curve_plaintext(&spoof_nonmono, MAX_TICKS, params.max_order_amount),
            Err(Error::Admission)
        );

        // 2. Cryptographic admission proof rejects a ciphertext tampered with negative delta
        //    `-1 * Delta_msg = u128::MAX << 80` (attempting to subtract demand from the batch).
        let honest = encrypt_order(
            &pk,
            &params,
            1,
            OrderSide::Buy {
                max_tick: 120,
                amount: 750,
            },
            1_000,
            &mut rng,
        )
        .unwrap();

        let mut tampered_neg = honest.clone();
        tampered_neg.ciphertext.c0.0[10] =
            tampered_neg.ciphertext.c0.0[10].wrapping_add(u128::MAX.wrapping_shl(DELTA_SHIFT));
        assert_eq!(pool.submit_order(&tampered_neg), Err(Error::Admission));

        // Tampering with note_balance or masked_witness or QS proof must also fail.
        let mut tampered_bal = honest.clone();
        tampered_bal.note_balance = 100;
        assert_eq!(pool.submit_order(&tampered_bal), Err(Error::Admission));

        let mut tampered_w = honest.clone();
        tampered_w.proof.masked_witness[0] = tampered_w.proof.masked_witness[0].wrapping_add(1);
        assert_eq!(pool.submit_order(&tampered_w), Err(Error::Admission));

        // Honest order still succeeds cleanly.
        pool.submit_order(&honest).unwrap();
        assert_eq!(pool.admitted_count(), 1);
    }

    #[test]
    fn gr128_smudged_partial_decryption_hides_batch_noise_and_secret() {
        let mut rng = test_rng(0x534d_5544_4745);
        let params = Rlwe128Params::new(5, 9).unwrap();
        let (pk, shares) = keygen_threshold(&params, &mut rng).unwrap();

        // Encrypt a 16-order batch and measure the actual batch noise vs smudged partial decryption.
        let mut ct_batch = Rlwe128Ciphertext::zero();
        for i in 0..16u64 {
            let enc = encrypt_order(
                &pk,
                &params,
                i + 1,
                OrderSide::Buy {
                    max_tick: 80,
                    amount: 1_000,
                },
                5_000,
                &mut rng,
            )
            .unwrap();
            ct_batch.add_assign(&enc.ciphertext);
        }

        // Reconstruct raw secret key `s` ONLY in test to measure true e_batch vs smudged d_j.
        let active_ids = vec![1, 3, 5, 7, 9];
        let pts: Vec<Gr128_5> = active_ids
            .iter()
            .map(|&id| Gr128_5::teichmuller_point(id).unwrap())
            .collect();
        let lam = lagrange_coeffs_at_zero(&pts).unwrap();
        let mut s_true = vec![0u128; RLWE_N];
        for m in 0..RLWE_N {
            let mut acc = Gr128_5::ZERO;
            for (&id, &w) in active_ids.iter().zip(&lam) {
                acc = acc + w * shares[id - 1].secret_share[m];
            }
            s_true[m] = acc.const_term();
        }
        let s_poly = Rlwe128Poly(s_true);
        let raw_dec = ct_batch.c0.add(&ct_batch.c1.mul_negacyclic(&s_poly));

        // Measure max |e_batch| across all 4096 coefficients.
        let mut max_e_batch: u128 = 0;
        let mut sum_sq_e_batch: f64 = 0.0;
        for k in 0..RLWE_N {
            let msg = if k <= 80 { 16_000u128 } else { 0u128 };
            let err = raw_dec.0[k].wrapping_sub(msg << DELTA_SHIFT) as i128;
            let abs_e = err.unsigned_abs();
            if abs_e > max_e_batch {
                max_e_batch = abs_e;
            }
            sum_sq_e_batch += (err as f64) * (err as f64);
        }
        let l2_e_batch = sum_sq_e_batch.sqrt();
        // Batch noise must stay well below 2^20 (typically ~2^11 for 16 orders).
        assert!(
            max_e_batch < (1u128 << 20),
            "batch noise exceeded 2^20: {max_e_batch}"
        );

        // Compute smudged partial decryptions and verify:
        // (a) Each custodian's added smudge noise has RMS ~= 2^56 (dominating e_batch by > 2^40),
        // (b) Exact Renyi/TV hiding ratio ||e_batch||_2 / (2 * sigma_sm) < 2^-40,
        // (c) Combined decryption still recovers the exact message with 0 rounding errors!
        let partials: Vec<PartialDecryption> = active_ids
            .iter()
            .map(|&id| {
                shares[id - 1]
                    .partial_decrypt(&ct_batch, &active_ids, params.smudge_sigma_bits, &mut rng)
                    .unwrap()
            })
            .collect();

        // Check custodian 0's smudging offset magnitude directly.
        let mut s_tilde_0 = vec![0u128; RLWE_N];
        for m in 0..RLWE_N {
            s_tilde_0[m] = (lam[0] * shares[active_ids[0] - 1].secret_share[m]).const_term();
        }
        let unsmudged_0 = ct_batch.c1.mul_negacyclic(&Rlwe128Poly(s_tilde_0));
        let smudge_obs = partials[0].d_poly.sub(&unsmudged_0);
        let mut sum_sq_smudge: f64 = 0.0;
        let mut max_smudge: u128 = 0;
        for k in 0..RLWE_N {
            let e = smudge_obs.signed_coeff(k);
            max_smudge = max_smudge.max(e.unsigned_abs());
            sum_sq_smudge += (e as f64) * (e as f64);
        }
        let rms_smudge = (sum_sq_smudge / RLWE_N as f64).sqrt();
        let target_sigma = (1u128 << params.smudge_sigma_bits) as f64;
        assert!(
            rms_smudge > 0.85 * target_sigma && rms_smudge < 1.15 * target_sigma,
            "smudge RMS {rms_smudge} far from 2^{}",
            params.smudge_sigma_bits
        );
        // Full-vector TV statistical distance upper bound ||e_batch||_2 / (2 * sigma_sm) < 2^-40.
        let tv_bound = l2_e_batch / (2.0 * target_sigma);
        assert!(
            tv_bound < 2.0f64.powi(-40),
            "TV hiding bound {tv_bound:e} did not beat 2^-40"
        );
        // Smudge stays strictly below rounding safety bound.
        assert!(max_smudge < (1u128 << (params.smudge_sigma_bits + 3)));

        // Exact curve recovery after summing 5 smudged partial decryptions.
        let agg = combine_partial_decryptions(&ct_batch, &partials, 5, MAX_TICKS).unwrap();
        for k in 0..MAX_TICKS {
            assert_eq!(agg.buy_demand[k], if k <= 80 { 16_000 } else { 0 });
            assert_eq!(agg.sell_supply[k], 0);
        }

        // Different quorum of 5 custodians (disjoint overlap) recovers identical plaintext!
        let active_ids_2 = vec![2, 4, 6, 8, 9];
        let partials_2: Vec<PartialDecryption> = active_ids_2
            .iter()
            .map(|&id| {
                shares[id - 1]
                    .partial_decrypt(&ct_batch, &active_ids_2, params.smudge_sigma_bits, &mut rng)
                    .unwrap()
            })
            .collect();
        let agg_2 = combine_partial_decryptions(&ct_batch, &partials_2, 5, MAX_TICKS).unwrap();
        assert_eq!(agg, agg_2);
    }

    #[test]
    fn gr128_farkas_cert_soundness_and_tamper_rejection() {
        let grid = PriceGrid::linear(64, 10_000, 10_000, 200).unwrap(); // 1.00 .. 2.26
        let pools = vec![
            AmmPool {
                r1: 50_000,
                r2: 75_000, // spot 1.50
                fee_num: 997,
                fee_den: 1000,
            },
            AmmPool {
                r1: 40_000,
                r2: 72_000, // spot 1.80 (likely active in opposite dir or deadzone)
                fee_num: 997,
                fee_den: 1000,
            },
        ];

        // Construct an aggregate book where buyers dominate around 1.70..2.00 so pools trade.
        let mut buy_demand = vec![0u64; 64];
        let mut sell_supply = vec![0u64; 64];
        for k in 0..=45 {
            buy_demand[k] += 8_000;
        }
        for k in 0..=35 {
            buy_demand[k] += 6_000;
        }
        for k in 20..64 {
            sell_supply[k] += 4_000;
        }
        for k in 38..64 {
            sell_supply[k] += 5_000;
        }
        let curves = AggregateCurves {
            buy_demand,
            sell_supply,
        };

        let clearing = clear_hybrid_batch(&grid, &curves, &pools, 100_000).unwrap();
        let cert = &clearing.farkas_cert;
        verify_farkas_cert(&grid, &curves, &pools, cert).unwrap();

        // Find an active pool witness to attack.
        let active_idx = cert
            .pool_witnesses
            .iter()
            .position(|w| w.direction != PoolArbDirection::Deadzone)
            .expect("at least one pool must be active");

        // Attack 1: Inflate integer sqrt floor witness `s_i -> s_i + 1` to illegally shrink dual!
        let mut bad_sqrt = cert.clone();
        bad_sqrt.pool_witnesses[active_idx].sqrt_floor_s += BigUint::from(1u64);
        assert_eq!(
            verify_farkas_cert(&grid, &curves, &pools, &bad_sqrt),
            Err(Error::Certificate)
        );

        // Attack 2: Falsely claim Deadzone on an active pool to zero out `arb_i(nu)`.
        let mut bad_deadzone = cert.clone();
        bad_deadzone.pool_witnesses[active_idx].direction = PoolArbDirection::Deadzone;
        assert_eq!(
            verify_farkas_cert(&grid, &curves, &pools, &bad_deadzone),
            Err(Error::Certificate)
        );

        // Attack 3: Violate AMM constant-product invariant (extract +10 free output tokens).
        let mut bad_amm = cert.clone();
        bad_amm.pool_witnesses[active_idx].trade_delta2 += 10;
        assert_eq!(
            verify_farkas_cert(&grid, &curves, &pools, &bad_amm),
            Err(Error::Certificate)
        );

        // Attack 4: Break Asset-1 conservation (`sum buy - sum sell != sum pool_delta1`).
        let mut bad_cons = cert.clone();
        bad_cons.buy_fills[0] = bad_cons.buy_fills[0].saturating_add(1);
        assert_eq!(
            verify_farkas_cert(&grid, &curves, &pools, &bad_cons),
            Err(Error::Certificate)
        );

        // Attack 5: Tamper with claimed dual_upper_scaled or tighten certified_gap_bound to 0
        // when actual gap is nonzero (or claim negative gap).
        let mut bad_dual_field = cert.clone();
        bad_dual_field.dual_upper_scaled -= BigInt::from(1);
        assert_eq!(
            verify_farkas_cert(&grid, &curves, &pools, &bad_dual_field),
            Err(Error::Certificate)
        );

        let actual_gap = &cert.dual_upper_scaled - &cert.primal_utility_scaled;
        if actual_gap > BigInt::zero() {
            let mut too_tight = cert.clone();
            too_tight.certified_gap_bound = BigUint::zero();
            assert_eq!(
                verify_farkas_cert(&grid, &curves, &pools, &too_tight),
                Err(Error::Certificate)
            );
        }
    }
}
