//! Galois Ring `GR(2^128, 5)` Threshold `RLWE mod 2^128` 256-Tick Monotone-Curve Dark Batch
//! Clearing with Verifiable, Batch-Bound Partial Decryption and a Sqrt-Free Integer Fenchel Dual
//! Optimality Certificate (`@farkas_cert`).
//!
//! # Architecture
//!
//! 1. **Galois ring `GR(2^128, 5) = Z_{2^128}[Y] / (Y^5 + Y^2 + 1)` ([`Gr128_5`])** with the 31
//!    Teichmuller evaluation points, exact Hensel inversion, `(t, N)` Shamir sharing and a 2-adic
//!    Berlekamp-Welch decoder.
//!
//! 2. **Extension ring `GR(2^128, 130) = GR(2^128, 5)[Z] / (Z^26 + Z^20 + Z + Y^3)` ([`GrExt`])**.
//!    The modulus is irreducible modulo 2 over `GF(2^5)`, so the residue field is `GF(2^130)`.
//!    The 26 VOLE repetitions are combined FAEST-style into ONE QuickSilver check whose challenge
//!    `Delta = sum_l Z^l * Delta_l` ranges over an exceptional set of `2^130` points (all pairwise
//!    differences are units). A nonzero degree-2 polynomial over a Galois ring has at most 2 roots
//!    in an exceptional set, so the quadratic check errs with probability `<= 2^-129`; the gate
//!    batching coefficients are uniform in `GR(2^128, 130)`, so a nonzero gate error survives
//!    batching with probability `<= 2^-130`; the per-repetition linear RLWE tags err with
//!    probability `<= (1/32)^26 = 2^-130`. Every Fiat-Shamir round therefore has error
//!    `<= 2^-129` per hash query (non-grindable 128-bit soundness).
//!
//! 3. **Threshold `RLWE mod 2^128` over `R = Z_{2^128}[X] / (X^n + 1)`**, with `n = 8192` in the
//!    deployed [`RlweProfile::Standard128`] profile (`log q = 128`; secret, encryption randomness and
//!    every error drawn from `CBD(RLWE_CBD_ETA)`, `RLWE_CBD_ETA = 2`; primal uSVP needs BKZ-676, i.e.
//!    `197` bits classical / `179` bits quantum Core-SVP at `0.292 / 0.265 * beta`).
//!    Messages sit at bit 80 (`Delta = 2^80`, 48-bit aggregate slots).
//!    - Traders submit one ciphertext + VOLE-in-the-Head proof ([`EncryptedOrder`]) bound to
//!      `(venue_id, batch_epoch, order_nullifier, burned_note_cm)`. The proof shows boolean,
//!      monotone, balance-capped step curves, the exact RLWE ciphertext relation, and
//!      `||(u, e0, e1)||_inf < 2^b` via a 130-row binary projection range proof.
//!    - Decryption runs ONLY on an [`AdmittedBatch`]: at least `min_batch_size` re-verified
//!      orders with unique nullifiers, summed internally and re-randomized by a transcript-derived
//!      encryption of zero. There is no API that decrypts a caller-supplied ciphertext.
//!    - Every custodian publishes a [`VerifiablePartialDecryption`] proving, against its committed
//!      share verification key `vk_j = (a_b * s_j^(d) + e_{j,d,b})`, that
//!      `d_j = c1 * pi_0(lambda_{S,j} * s_j) + e_j` with `||e_j||_inf < 2^b_e`. A shifted or
//!      malformed partial is rejected and yields a re-checkable [`SlashEvidence`].
//!
//! 4. **Hybrid uniform clearing + sqrt-free integer Fenchel `@farkas_cert`
//!    ([`IntegerFarkasCert`])** at the settlement dual price `nu`, with checked big-integer
//!    arithmetic, Asset-1 and Asset-2 conservation, canonical three-branch pool conjugates, a
//!    protocol-fixed gap bound, and per-order complementary slackness.

use crate::Error;
use crate::side_aware_clear::allocate_bucket_side_aware;
use dsig_field::rng::XofRng;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use std::collections::HashSet;
use std::ops::{Add, Mul, Neg, Sub};
use std::sync::OnceLock;

/// Ring degree of the deployed [`RlweProfile::Standard128`] profile.
pub const STANDARD128_RING_DEGREE: usize = 8192;
/// Smallest ring degree supported by the 5-prime negacyclic NTT.
pub const MIN_RING_DEGREE: usize = 1024;
/// Largest ring degree supported by the 5-prime negacyclic NTT.
pub const MAX_RING_DEGREE: usize = 8192;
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
/// Bit-width of individual order amounts and note balance bounds (`< 2^36`).
pub const AMOUNT_RANGE_BITS: usize = 36;
/// Default maximum single-order amount (`2^32`).
pub const DEFAULT_MAX_ORDER_AMOUNT: u64 = 1u64 << 32;
/// Default smudging noise log2 standard deviation (`56` bits).
pub const DEFAULT_SMUDGE_SIGMA_BITS: u32 = 56;
/// Smallest admissible smudging log2 standard deviation.
pub const MIN_SMUDGE_SIGMA_BITS: u32 = 52;
/// Largest admissible smudging log2 standard deviation (decode budget permitting).
pub const MAX_SMUDGE_SIGMA_BITS: u32 = 60;
/// Default minimum number of admitted orders before a batch may be sealed for decryption.
pub const DEFAULT_MIN_BATCH_SIZE: usize = 8;
/// Absolute floor on `min_batch_size`: a single-order batch would decrypt that order.
pub const MIN_BATCH_SIZE_FLOOR: usize = 2;
/// Extension degree of `GR(2^128, 5 * EXT_DEG)` over `GR(2^128, 5)`.
pub const EXT_DEG: usize = 26;
/// VOLE-in-the-Head repetitions (one per extension coordinate, `|Delta set| = 32^26 = 2^130`).
pub const VOLE_REPS: usize = EXT_DEG;
/// Independent binary projection rows per approximate range proof (soundness `2^-130`).
pub const PROJECTION_ROWS: usize = 130;
/// Protocol-fixed `@farkas_cert` optimality gap, in quote-asset units per `(1 + #pools)`.
pub const MAX_FARKAS_GAP_QUOTE_UNITS: u128 = 4;
/// Short-error rows per GR limb in each share verification key (statistical binding).
pub const VK_ROWS_PER_LIMB: usize = 2;
/// Centered binomial parameter of the RLWE secret `s`, the encryption randomness `u` and every error
/// (`e_pk`, `e0`, `e1`, share-verification-key errors): `CBD(2)`, `|x| <= 2`, variance `1`. The secret
/// shares the error distribution (normal-form RLWE), so neither guess-and-reduce hybrids nor the `2n`
/// signed-monomial isometry hybrids of ePrint 2026/279 and 2026/366 find a sparse or low-entropy
/// secret to guess.
pub const RLWE_CBD_ETA: u32 = 2;
/// Mask wires for the single combined QuickSilver check (`5 * EXT_DEG`).
const QS_MASK_WIRES: usize = 5 * EXT_DEG;

/// RLWE ring-degree / security profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RlweProfile {
    /// `n = 8192`, `q = 2^128`, `CBD(RLWE_CBD_ETA)` secret, randomness and errors: primal uSVP needs
    /// BKZ-676 (`197` bits classical Core-SVP), and `log q = 128` is far below the HE-Standard
    /// 128-bit classical bound `log q <= 218` for `n = 8192`.
    Standard128,
    /// INSECURE `n = 1024` profile, compiled only for unit tests to keep proving fast.
    #[cfg(test)]
    InsecureUnitTestN1024,
}

impl RlweProfile {
    /// Ring degree `n` of `R = Z_{2^128}[X] / (X^n + 1)`.
    pub const fn ring_degree(self) -> usize {
        match self {
            RlweProfile::Standard128 => STANDARD128_RING_DEGREE,
            #[cfg(test)]
            RlweProfile::InsecureUnitTestN1024 => 1024,
        }
    }

    const fn tag(self) -> u8 {
        match self {
            RlweProfile::Standard128 => 1,
            #[cfg(test)]
            RlweProfile::InsecureUnitTestN1024 => 0xf0,
        }
    }
}

// Section 1: GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1) & Galois Ring GR(2^128, 5)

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

// Section 2: (t, N) Shamir Secret Sharing & 2-Adic Berlekamp-Welch Decoder over GR(2^128, 5)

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

        // Zero residuals across all active points => exact unique reconstruction.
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

// Section 3: Extension Galois Ring GR(2^128, 130) for the Combined QuickSilver Check

/// `Y^3`: constant coefficient of the extension modulus `Z^26 + Z^20 + Z + Y^3`.
const EXT_MOD_CONST: Gr128_5 = Gr128_5([0, 0, 0, 1, 0]);

/// Element of `GR(2^128, 130) = GR(2^128, 5)[Z] / (Z^26 + Z^20 + Z + Y^3)`.
///
/// Coefficient `l` multiplies `Z^l`. In VOLE-in-the-Head, coefficient `l` of a wire's combined
/// key/tag is exactly that wire's key/tag in repetition `l`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GrExt(pub [Gr128_5; EXT_DEG]);

impl GrExt {
    pub const ZERO: Self = Self([Gr128_5::ZERO; EXT_DEG]);

    pub fn one() -> Self {
        let mut c = Self::ZERO;
        c.0[0] = Gr128_5::ONE;
        c
    }

    /// Basis element `Y^d * Z^l`.
    pub fn basis(l: usize, d: usize) -> Self {
        let mut c = Self::ZERO;
        c.0[l].0[d] = 1;
        c
    }

    /// Combined VOLE challenge `Delta = sum_l Z^l * from_bits5(j_l)`.
    pub fn from_delta_indices(idx: &[usize]) -> Self {
        let mut c = Self::ZERO;
        for (l, &j) in idx.iter().enumerate().take(EXT_DEG) {
            c.0[l] = Gr128_5::from_bits5(j as u8);
        }
        c
    }

    #[inline]
    pub fn scale_u128(&self, s: u128) -> Self {
        let mut o = *self;
        for c in &mut o.0 {
            *c = c.scale_u128(s);
        }
        o
    }

    #[inline]
    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a = a.add_const(*b);
        }
    }

    #[inline]
    pub fn sub_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a = a.sub_const(*b);
        }
    }

    /// `self += s * rhs`.
    #[inline]
    pub fn add_scaled_assign(&mut self, rhs: &Self, s: u128) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            for d in 0..5 {
                a.0[d] = a.0[d].wrapping_add(b.0[d].wrapping_mul(s));
            }
        }
    }

    /// Exact product in `GR(2^128, 130)`.
    pub fn mul_ext(&self, rhs: &Self) -> Self {
        let mut t = [Gr128_5::ZERO; 2 * EXT_DEG - 1];
        for i in 0..EXT_DEG {
            let a = self.0[i];
            if a == Gr128_5::ZERO {
                continue;
            }
            for j in 0..EXT_DEG {
                t[i + j] = t[i + j].add_const(a.mul_const(rhs.0[j]));
            }
        }
        // Z^d = Z^k * Z^26 = -Z^k * (Z^20 + Z + Y^3) for d = k + 26; top-down handles cascades.
        for d in (EXT_DEG..(2 * EXT_DEG - 1)).rev() {
            let c = t[d];
            if c == Gr128_5::ZERO {
                continue;
            }
            t[d] = Gr128_5::ZERO;
            let k = d - EXT_DEG;
            t[k + 20] = t[k + 20].sub_const(c);
            t[k + 1] = t[k + 1].sub_const(c);
            t[k] = t[k].sub_const(c.mul_const(EXT_MOD_CONST));
        }
        let mut out = Self::ZERO;
        out.0.copy_from_slice(&t[..EXT_DEG]);
        out
    }

    fn absorb(&self, h: &mut blake3::Hasher) {
        for c in &self.0 {
            h.update(&c.to_le_bytes());
        }
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        let mut out = Self::ZERO;
        for l in 0..EXT_DEG {
            for d in 0..5 {
                let off = (l * 5 + d) * 16;
                let mut b = [0u8; 16];
                b.copy_from_slice(&bytes[off..off + 16]);
                out.0[l].0[d] = u128::from_le_bytes(b);
            }
        }
        out
    }
}

impl Add for GrExt {
    type Output = Self;
    #[inline]
    fn add(mut self, rhs: Self) -> Self {
        self.add_assign(&rhs);
        self
    }
}

impl Sub for GrExt {
    type Output = Self;
    #[inline]
    fn sub(mut self, rhs: Self) -> Self {
        self.sub_assign(&rhs);
        self
    }
}

impl Neg for GrExt {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}

impl Mul for GrExt {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_ext(&rhs)
    }
}

const EXT_BYTES: usize = 80 * EXT_DEG;

/// Uniform `GR(2^128, 130)` batching coefficients squeezed from a Fiat-Shamir seed.
struct ExtChiStream {
    xof: blake3::OutputReader,
    buf: Vec<u8>,
    pos: usize,
}

impl ExtChiStream {
    fn new(seed: &[u8; 32]) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/chi-ext/v2");
        h.update(seed);
        let xof = h.finalize_xof();
        let buf = vec![0u8; EXT_BYTES * 32];
        let pos = buf.len();
        Self { xof, buf, pos }
    }

    fn next_ext(&mut self) -> GrExt {
        if self.pos + EXT_BYTES > self.buf.len() {
            self.xof.fill(&mut self.buf);
            self.pos = 0;
        }
        let out = GrExt::from_bytes(&self.buf[self.pos..self.pos + EXT_BYTES]);
        self.pos += EXT_BYTES;
        out
    }
}

// Section 4: Exact Negacyclic Ring R = Z_{2^128}[X] / (X^n + 1) via 5-Prime NTT (n <= 8192)

/// Five 59-bit primes `p_r = 2^59 - k * 16384 + 1` (so `2 * 8192 | p_r - 1`) with product
/// `M ~ 2^295 > 2 * 8192 * 2^256`, enough for exact CRT of any negacyclic `u128 x u128` product.
const NTT_PRIMES: [u64; 5] = [
    576460752303210497,
    576460752303046657,
    576460752302473217,
    576460752302161921,
    576460752302080001,
];
/// Order of the root of unity found per prime (`2 * MAX_RING_DEGREE`).
const NTT_ROOT_ORDER: u64 = 2 * MAX_RING_DEGREE as u64;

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

fn pow_mod64(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc = 1u64;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod64(acc, base, p);
        }
        base = mul_mod64(base, base, p);
        exp >>= 1;
    }
    acc
}

/// Division-free CRT / reduction tables shared by every ring degree.
struct CrtTables {
    /// `(prod_{j < i} p_j)^{-1} mod p_i` with Shoup precomputations.
    garner_invs: [(u64, u64); 5],
    /// `p_j mod p_i` with Shoup precomputations (`[i][j]`, `j < i`).
    pj_mod_pi: [[(u64, u64); 5]; 5],
    /// `(prod_{j < i} p_j) mod 2^128`.
    basis_mod128: [u128; 5],
    /// `(prod_i p_i) mod 2^128`.
    m_mod128: u128,
    /// `2^64 mod p_r` and `1` with Shoup precomputations.
    two64: [(u64, u64); 5],
    one_shoup: [u64; 5],
    /// Barrett constants `floor(2^122 / p_r)`.
    barrett_mu: [u128; 5],
}

fn crt_tables() -> &'static CrtTables {
    static TABLES: OnceLock<CrtTables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let mut garner_invs = [(0u64, 0u64); 5];
        let mut pj_mod_pi = [[(0u64, 0u64); 5]; 5];
        let mut basis_mod128 = [0u128; 5];
        let mut prod_mod128 = 1u128;
        for i in 0..5 {
            let p = NTT_PRIMES[i];
            basis_mod128[i] = prod_mod128;
            let mut prod_mod_p = 1u64;
            for j in 0..i {
                let pj = NTT_PRIMES[j] % p;
                pj_mod_pi[i][j] = (pj, shoup_precomp(pj, p));
                prod_mod_p = mul_mod64(prod_mod_p, pj, p);
            }
            if i > 0 {
                let inv = pow_mod64(prod_mod_p, p - 2, p);
                garner_invs[i] = (inv, shoup_precomp(inv, p));
            }
            prod_mod128 = prod_mod128.wrapping_mul(p as u128);
        }
        let two64 = std::array::from_fn(|r| {
            let p = NTT_PRIMES[r];
            let t = ((1u128 << 64) % (p as u128)) as u64;
            (t, shoup_precomp(t, p))
        });
        let one_shoup = std::array::from_fn(|r| shoup_precomp(1, NTT_PRIMES[r]));
        let barrett_mu = std::array::from_fn(|r| (1u128 << 122) / (NTT_PRIMES[r] as u128));
        CrtTables {
            garner_invs,
            pj_mod_pi,
            basis_mod128,
            m_mod128: prod_mod128,
            two64,
            one_shoup,
            barrett_mu,
        }
    })
}

/// Barrett product `a * b mod p_r` for `a, b < p_r < 2^59`.
#[inline]
fn mul_mod_barrett(a: u64, b: u64, r: usize, t: &CrtTables) -> u64 {
    let p = NTT_PRIMES[r] as u128;
    let x = (a as u128) * (b as u128);
    let q = ((x >> 58) * t.barrett_mu[r]) >> 64;
    let mut rem = x - q * p;
    while rem >= p {
        rem -= p;
    }
    rem as u64
}

#[inline]
fn reduce_u128_mod_p(x: u128, r: usize, t: &CrtTables) -> u64 {
    let p = NTT_PRIMES[r];
    let lo = mul_shoup(x as u64, 1, t.one_shoup[r], p);
    let (two64, two64_shoup) = t.two64[r];
    let hi = mul_shoup((x >> 64) as u64, two64, two64_shoup, p);
    let sum = lo + hi;
    if sum >= p { sum - p } else { sum }
}

/// Signed Garner CRT reconstruction of 5 prime residues into exact `Z_{2^128}`.
#[inline]
fn garner_signed_mod128(res: [u64; 5], t: &CrtTables) -> u128 {
    let mut v = [0u64; 5];
    v[0] = res[0];
    for i in 1..5 {
        let p = NTT_PRIMES[i];
        let mut acc = 0u64;
        for j in (0..i).rev() {
            let (pj, pj_shoup) = t.pj_mod_pi[i][j];
            let vj = if v[j] >= p { v[j] - p } else { v[j] };
            let s = mul_shoup(acc, pj, pj_shoup, p) + vj;
            acc = if s >= p { s - p } else { s };
        }
        let diff = if res[i] >= acc { res[i] - acc } else { res[i] + p - acc };
        let (inv, inv_shoup) = t.garner_invs[i];
        v[i] = mul_shoup(diff, inv, inv_shoup, p);
    }
    let mut out = 0u128;
    for i in 0..5 {
        out = out.wrapping_add(t.basis_mod128[i].wrapping_mul(v[i] as u128));
    }
    if v[4] > NTT_PRIMES[4] / 2 {
        out = out.wrapping_sub(t.m_mod128);
    }
    out
}

struct PrimeNttPlan {
    p: u64,
    n: usize,
    inv_n: u64,
    inv_n_shoup: u64,
    fwd_twiddles: Vec<(u64, u64)>,
    inv_twiddles: Vec<(u64, u64)>,
}

impl PrimeNttPlan {
    fn new(idx: usize, n: usize) -> Self {
        let p = NTT_PRIMES[idx];
        // Primitive (2 * MAX_RING_DEGREE)-th root of unity, then descend to a primitive 2n-th root.
        let mut root = 0u64;
        for g in 2u64.. {
            let x = pow_mod64(g, (p - 1) / NTT_ROOT_ORDER, p);
            if pow_mod64(x, NTT_ROOT_ORDER / 2, p) == p - 1 {
                root = x;
                break;
            }
        }
        let psi = pow_mod64(root, (MAX_RING_DEGREE / n) as u64, p);
        let psi_inv = pow_mod64(psi, p - 2, p);
        let inv_n = pow_mod64(n as u64, p - 2, p);
        let log_n = n.trailing_zeros();

        let mut fwd_pow = vec![1u64; n];
        let mut inv_pow = vec![1u64; n];
        for i in 1..n {
            fwd_pow[i] = mul_mod64(fwd_pow[i - 1], psi, p);
            inv_pow[i] = mul_mod64(inv_pow[i - 1], psi_inv, p);
        }
        let mut fwd_twiddles = Vec::with_capacity(n);
        let mut inv_twiddles = Vec::with_capacity(n);
        for i in 0..n {
            let rev = (i as u32).reverse_bits() >> (32 - log_n);
            let fw = fwd_pow[rev as usize];
            let iw = inv_pow[rev as usize];
            fwd_twiddles.push((fw, shoup_precomp(fw, p)));
            inv_twiddles.push((iw, shoup_precomp(iw, p)));
        }
        Self {
            p,
            n,
            inv_n,
            inv_n_shoup: shoup_precomp(inv_n, p),
            fwd_twiddles,
            inv_twiddles,
        }
    }

    /// In-place negacyclic forward NTT (Cooley-Tukey, Harvey-style).
    fn forward(&self, a: &mut [u64]) {
        let p = self.p;
        let mut m = 1usize;
        let mut len = self.n >> 1;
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

    /// In-place negacyclic inverse NTT (Gentleman-Sande, exact scaling by `n^{-1}`).
    fn inverse(&self, a: &mut [u64]) {
        let p = self.p;
        let mut m = self.n >> 1;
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

/// Whether `n` is a supported power-of-two ring degree.
pub const fn is_supported_ring_degree(n: usize) -> bool {
    n.is_power_of_two() && n >= MIN_RING_DEGREE && n <= MAX_RING_DEGREE
}

fn ntt_context(n: usize) -> &'static NttContext {
    static CTXS: [OnceLock<NttContext>; 4] = [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ];
    assert!(is_supported_ring_degree(n), "unsupported ring degree {n}");
    let slot = (n.trailing_zeros() - MIN_RING_DEGREE.trailing_zeros()) as usize;
    CTXS[slot].get_or_init(|| NttContext {
        plans: std::array::from_fn(|r| PrimeNttPlan::new(r, n)),
    })
}

/// Precomputed 5-prime NTT representation of a polynomial in `Z_{2^128}[X] / (X^n + 1)`.
#[derive(Clone, Debug)]
pub struct NttPoly5 {
    limbs: [Vec<u64>; 5],
}

impl NttPoly5 {
    pub fn from_poly(poly: &Rlwe128Poly) -> Self {
        Self::from_slice(&poly.0)
    }

    pub fn from_slice(coeffs: &[u128]) -> Self {
        let ctx = ntt_context(coeffs.len());
        let t = crt_tables();
        let limbs = std::array::from_fn(|r| {
            let mut buf: Vec<u64> = coeffs.iter().map(|&x| reduce_u128_mod_p(x, r, t)).collect();
            ctx.plans[r].forward(&mut buf);
            buf
        });
        Self { limbs }
    }

    fn degree(&self) -> usize {
        self.limbs[0].len()
    }

    /// Pointwise multiply two NTT polynomials and invert back to exact `Z_{2^128}[X]/(X^n+1)`.
    pub fn mul_to_poly(&self, rhs: &Self) -> Rlwe128Poly {
        ntt_mul_sum(&[(self, rhs)])
    }
}

/// Exact `sum_k lhs_k * rhs_k` in `Z_{2^128}[X]/(X^n+1)` with ONE inverse NTT per prime.
fn ntt_mul_sum(pairs: &[(&NttPoly5, &NttPoly5)]) -> Rlwe128Poly {
    let n = pairs[0].0.degree();
    let ctx = ntt_context(n);
    let t = crt_tables();
    let prod: [Vec<u64>; 5] = std::array::from_fn(|r| {
        let p = NTT_PRIMES[r];
        let mut buf = vec![0u64; n];
        for (a, b) in pairs {
            for ((slot, &x), &y) in buf.iter_mut().zip(&a.limbs[r]).zip(&b.limbs[r]) {
                let s = *slot + mul_mod_barrett(x, y, r, t);
                *slot = if s >= p { s - p } else { s };
            }
        }
        ctx.plans[r].inverse(&mut buf);
        buf
    });
    let mut out = vec![0u128; n];
    for i in 0..n {
        out[i] = garner_signed_mod128(
            [prod[0][i], prod[1][i], prod[2][i], prod[3][i], prod[4][i]],
            t,
        );
    }
    Rlwe128Poly(out)
}

/// Polynomial in `R = Z_{2^128}[X] / (X^n + 1)` (`n = self.0.len()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rlwe128Poly(pub Vec<u128>);

impl Rlwe128Poly {
    pub fn zero(n: usize) -> Self {
        Self(vec![0u128; n])
    }

    pub fn random(n: usize, rng: &mut XofRng) -> Self {
        let mut c = Vec::with_capacity(n);
        for _ in 0..n {
            let lo = rng.next_u64() as u128;
            let hi = rng.next_u64() as u128;
            c.push(lo | (hi << 64));
        }
        Self(c)
    }

    pub fn from_i64_slice(src: &[i64]) -> Result<Self, Error> {
        if !is_supported_ring_degree(src.len()) {
            return Err(Error::Shape);
        }
        Ok(Self(src.iter().map(|&v| v as i128 as u128).collect()))
    }

    /// Ring degree `n`.
    pub fn degree(&self) -> usize {
        self.0.len()
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(&rhs.0) {
            *a = a.wrapping_add(b);
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self(self.0.iter().zip(&rhs.0).map(|(&a, &b)| a.wrapping_add(b)).collect())
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.iter().zip(&rhs.0).map(|(&a, &b)| a.wrapping_sub(b)).collect())
    }

    pub fn neg(&self) -> Self {
        Self(self.0.iter().map(|&a| a.wrapping_neg()).collect())
    }

    /// Exact negacyclic multiplication `self * rhs mod (X^n + 1, 2^128)`.
    pub fn mul_negacyclic(&self, rhs: &Self) -> Self {
        NttPoly5::from_poly(self).mul_to_poly(&NttPoly5::from_poly(rhs))
    }

    /// Multiply `self` by a precomputed NTT polynomial `rhs_ntt`.
    pub fn mul_with_ntt(&self, rhs_ntt: &NttPoly5) -> Self {
        NttPoly5::from_poly(self).mul_to_poly(rhs_ntt)
    }

    /// Negacyclic adjoint `c*(X) = c(X^{-1})`: `<r, c * x> = <c* * r, x>` for all `r, x`.
    pub fn adjoint(&self) -> Self {
        let n = self.0.len();
        let mut out = vec![0u128; n];
        out[0] = self.0[0];
        for j in 1..n {
            out[j] = self.0[n - j].wrapping_neg();
        }
        Self(out)
    }

    /// Centered signed view of coefficient `idx` in `[-2^127, 2^127)`.
    #[inline]
    pub fn signed_coeff(&self, idx: usize) -> i128 {
        self.0[idx] as i128
    }

    fn absorb(&self, h: &mut blake3::Hasher) {
        absorb_u128s(h, &self.0);
    }
}

/// Absorb a `u128` slice into a BLAKE3 transcript in 4 KiB chunks.
fn absorb_u128s(h: &mut blake3::Hasher, xs: &[u128]) {
    let mut buf = [0u8; 4096];
    for chunk in xs.chunks(256) {
        for (i, &x) in chunk.iter().enumerate() {
            buf[i * 16..(i + 1) * 16].copy_from_slice(&x.to_le_bytes());
        }
        h.update(&buf[..chunk.len() * 16]);
    }
}

/// `pk_poly * gr_poly` for `pk_poly in Z_{2^128}[X]/(X^n+1)` (precomputed NTT) and a
/// `GR(2^128, 5)`-valued polynomial (5 independent `u128` coordinate polynomials).
fn mul_ntt_by_gr128_poly(
    a_ntt: &NttPoly5,
    b_ntt: &NttPoly5,
    gr_poly: &[Gr128_5],
) -> (Vec<[u128; 5]>, Vec<[u128; 5]>) {
    let n = gr_poly.len();
    let mut out_a = vec![[0u128; 5]; n];
    let mut out_b = vec![[0u128; 5]; n];
    let mut limb_buf = vec![0u128; n];
    for d in 0..5 {
        for i in 0..n {
            limb_buf[i] = gr_poly[i].0[d];
        }
        let u_ntt = NttPoly5::from_slice(&limb_buf);
        let prod_a = u_ntt.mul_to_poly(a_ntt);
        let prod_b = u_ntt.mul_to_poly(b_ntt);
        for i in 0..n {
            out_a[i][d] = prod_a.0[i];
            out_b[i][d] = prod_b.0[i];
        }
    }
    (out_a, out_b)
}

/// `rows` independent uniform binary vectors of length `len` (bitsets), squeezed from `seed`.
fn projection_bitsets(seed: &[u8; 32], label: &[u8], rows: usize, len: usize) -> Vec<Vec<u64>> {
    let words = len.div_ceil(64);
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/projection/v1");
    h.update(label);
    h.update(seed);
    h.update(&(len as u64).to_le_bytes());
    let mut xof = h.finalize_xof();
    let mut bytes = vec![0u8; words * 8];
    (0..rows)
        .map(|_| {
            xof.fill(&mut bytes);
            let mut row: Vec<u64> = bytes
                .chunks_exact(8)
                .map(|c| u64::from_le_bytes(c.try_into().expect("8-byte chunk")))
                .collect();
            let tail = len % 64;
            if tail != 0 {
                row[words - 1] &= (1u64 << tail) - 1;
            }
            row
        })
        .collect()
}

#[inline]
fn bit_at(bits: &[u64], i: usize) -> bool {
    (bits[i / 64] >> (i % 64)) & 1 == 1
}

/// The 0/1 polynomial whose coefficients are bits `offset..offset + n` of `bits`.
fn bitset_poly(bits: &[u64], offset: usize, n: usize) -> Rlwe128Poly {
    Rlwe128Poly((0..n).map(|m| bit_at(bits, offset + m) as u128).collect())
}

/// `<bits[offset..offset+n], poly>` mod `2^128`.
fn bitset_dot(bits: &[u64], offset: usize, poly: &Rlwe128Poly) -> u128 {
    let mut acc = 0u128;
    for (m, &c) in poly.0.iter().enumerate() {
        if bit_at(bits, offset + m) {
            acc = acc.wrapping_add(c);
        }
    }
    acc
}

/// Smallest `b` with `2^b >= 2 * t + 1`: the window `[-t, 2^b - t)` then contains `[-t, t]`.
pub const fn projection_window_bits(t: u128) -> u32 {
    128 - (2 * t).leading_zeros()
}


// Section 5: Parameters, Threshold Keys and Committed Share Verification Keys

/// Configuration parameters for a threshold `RLWE mod 2^128` dark batch flow pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rlwe128Params {
    /// Ring-degree / security profile.
    pub profile: RlweProfile,
    /// Price grid width `B <= 256` (`2 * B <= n`).
    pub num_ticks: usize,
    /// Reconstruction threshold `t` (`1 <= t <= num_custodians`).
    pub threshold: usize,
    /// Total custodian count `N <= 31`.
    pub num_custodians: usize,
    /// Maximum single-order quantity (`max_batch_orders * max_order_amount < 2^48`).
    pub max_order_amount: u64,
    /// Maximum admitted orders in one batch.
    pub max_batch_orders: usize,
    /// Minimum admitted orders before a batch may be sealed and decrypted (`>= 2`).
    pub min_batch_size: usize,
    /// Log2 standard deviation of per-custodian smudging noise (`52..=60`, default `56`).
    pub smudge_sigma_bits: u32,
}

impl Rlwe128Params {
    /// Deployed [`RlweProfile::Standard128`] parameters.
    pub fn new(threshold: usize, num_custodians: usize) -> Result<Self, Error> {
        Self::with_profile(RlweProfile::Standard128, threshold, num_custodians)
    }

    pub fn with_profile(
        profile: RlweProfile,
        threshold: usize,
        num_custodians: usize,
    ) -> Result<Self, Error> {
        let p = Self {
            profile,
            num_ticks: MAX_TICKS,
            threshold,
            num_custodians,
            max_order_amount: DEFAULT_MAX_ORDER_AMOUNT,
            max_batch_orders: 1024,
            min_batch_size: DEFAULT_MIN_BATCH_SIZE,
            smudge_sigma_bits: DEFAULT_SMUDGE_SIGMA_BITS,
        };
        p.validate()?;
        Ok(p)
    }

    /// Ring degree `n`.
    pub const fn ring_degree(&self) -> usize {
        self.profile.ring_degree()
    }

    /// Window bits of the order randomness range proof: honest `|u|, |e0|, |e1| <= RLWE_CBD_ETA`
    /// over `3n` coordinates gives `|<r, (u, e0, e1)>| <= 3 * RLWE_CBD_ETA * n = 6n`.
    pub const fn order_projection_bits(&self) -> u32 {
        projection_window_bits(3 * RLWE_CBD_ETA as u128 * self.ring_degree() as u128)
    }

    /// Honest per-coordinate smudging bound `|e_j| < 6 * 2^sigma` (sum of 12 uniforms of width
    /// `2^sigma`).
    pub const fn smudge_coeff_bound(&self) -> u128 {
        6u128 << self.smudge_sigma_bits
    }

    /// Window bits of the smudging range proof: `|<r, e_j>| <= n * 6 * 2^sigma`.
    pub const fn smudge_projection_bits(&self) -> u32 {
        projection_window_bits(self.ring_degree() as u128 * self.smudge_coeff_bound())
    }

    /// Window bits of the share-verification-key error range proof (`|e| <= RLWE_CBD_ETA` over `10n`).
    pub const fn vk_projection_bits(&self) -> u32 {
        projection_window_bits(RLWE_CBD_ETA as u128 * (5 * VK_ROWS_PER_LIMB * self.ring_degree()) as u128)
    }

    /// Worst-case batch decryption noise implied by verified order proofs: the proofs bound
    /// `|u|, |e0|, |e1| < 2^b_ord`, and the dealer's `e_pk` and `s` are `CBD(RLWE_CBD_ETA)`, so per order
    /// `|e_pk*u + e0 + e1*s| <= (eta n + 1 + eta n) * 2^b_ord = (4n + 1) * 2^b_ord`, for
    /// `max_batch_orders + 1` ciphertexts (the extra one is the transcript re-randomizer).
    pub fn batch_noise_bound(&self) -> u128 {
        let n = self.ring_degree() as u128;
        let eta = RLWE_CBD_ETA as u128;
        ((self.max_batch_orders as u128) + 1) * (2 * eta * n + 1) * (1u128 << self.order_projection_bits())
    }

    fn encode(&self, h: &mut blake3::Hasher) {
        h.update(&[self.profile.tag()]);
        for x in [
            self.ring_degree() as u64,
            self.num_ticks as u64,
            self.threshold as u64,
            self.num_custodians as u64,
            self.max_order_amount,
            self.max_batch_orders as u64,
            self.min_batch_size as u64,
            self.smudge_sigma_bits as u64,
        ] {
            h.update(&x.to_le_bytes());
        }
    }

    pub fn validate(&self) -> Result<(), Error> {
        let n = self.ring_degree();
        if !is_supported_ring_degree(n) {
            return Err(Error::Shape);
        }
        if self.num_ticks == 0 || self.num_ticks > MAX_TICKS || 2 * self.num_ticks > n {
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
        if self.min_batch_size < MIN_BATCH_SIZE_FLOOR || self.min_batch_size > self.max_batch_orders {
            return Err(Error::Shape);
        }
        if self.smudge_sigma_bits < MIN_SMUDGE_SIGMA_BITS
            || self.smudge_sigma_bits > MAX_SMUDGE_SIGMA_BITS
        {
            return Err(Error::Shape);
        }
        // Verified decryption budget: t partials each with ||e_j|| < 2^b_e plus batch noise must
        // stay below the 2^79 rounding threshold.
        let partial_noise = (self.threshold as u128) << self.smudge_projection_bits();
        if partial_noise.saturating_add(self.batch_noise_bound()) >= ROUND_HALF {
            return Err(Error::Shape);
        }
        Ok(())
    }
}

/// Threshold RLWE public key `(a, b = -a*s + e_pk)` in `R = Z_{2^128}[X]/(X^n + 1)`.
#[derive(Clone, Debug)]
pub struct Rlwe128PublicKey {
    pub a: Rlwe128Poly,
    pub b: Rlwe128Poly,
    pub pk_digest: [u8; 32],
    a_ntt: NttPoly5,
    b_ntt: NttPoly5,
}

/// Custodian `j`'s `(t, N)` Shamir share of the RLWE secret key `s(X)` over `GR(2^128, 5)`.
/// `Debug` leaves the share out, and dropping it wipes it.
#[derive(Clone)]
pub struct CustodianKeyShare {
    pub custodian_id: usize,
    pub eval_point: Gr128_5,
    /// `secret_share[m] = P^{(m)}(alpha_j) in GR(2^128, 5)` for coefficient `m in 0..n`.
    pub secret_share: Vec<Gr128_5>,
}

impl std::fmt::Debug for CustodianKeyShare {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CustodianKeyShare")
            .field("custodian_id", &self.custodian_id)
            .field("secret_share", &"<redacted>")
            .finish()
    }
}

impl Drop for CustodianKeyShare {
    fn drop(&mut self) {
        wipe(&mut self.secret_share, Gr128_5::ZERO);
    }
}

/// Overwrite secrets with `zero`.
fn wipe<T: Copy>(secrets: &mut [T], zero: T) {
    secrets.fill(zero);
    std::hint::black_box(secrets);
}

impl CustodianKeyShare {
    /// GR limb `d` of the share as a ring element `s_j^(d) in R`.
    fn limb_poly(&self, d: usize) -> Rlwe128Poly {
        Rlwe128Poly(self.secret_share.iter().map(|x| x.0[d]).collect())
    }
}

/// Public commitment to custodian `j`'s share: `rows[2d + b] = a_vk[b] * s_j^(d) + e_{j,d,b}`
/// with `e` `CBD(RLWE_CBD_ETA)`. Ten short-error RLWE samples bind the five share limbs statistically.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareVerificationKey {
    pub custodian_id: usize,
    pub rows: Vec<Rlwe128Poly>,
}

/// Public threshold setup transcript: parameters, encryption key and per-share commitments.
#[derive(Clone, Debug)]
pub struct ThresholdSetup {
    pub params: Rlwe128Params,
    pub pk: Rlwe128PublicKey,
    pub vk_matrix_seed: [u8; 32],
    pub share_vks: Vec<ShareVerificationKey>,
    pub setup_digest: [u8; 32],
    vk_a: [Rlwe128Poly; VK_ROWS_PER_LIMB],
    vk_a_adj_ntt: [NttPoly5; VK_ROWS_PER_LIMB],
}

impl ThresholdSetup {
    /// Committed verification key of 1-indexed custodian `id`.
    pub fn share_vk(&self, custodian_id: usize) -> Option<&ShareVerificationKey> {
        self.share_vks.iter().find(|vk| vk.custodian_id == custodian_id)
    }
}

fn derive_vk_matrix(seed: &[u8; 32], n: usize) -> [Rlwe128Poly; VK_ROWS_PER_LIMB] {
    std::array::from_fn(|b| {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/vk-matrix-row/v1");
        h.update(seed);
        h.update(&(b as u32).to_le_bytes());
        let mut xof = h.finalize_xof();
        let mut bytes = vec![0u8; n * 16];
        xof.fill(&mut bytes);
        Rlwe128Poly(
            bytes
                .chunks_exact(16)
                .map(|c| u128::from_le_bytes(c.try_into().expect("16-byte chunk")))
                .collect(),
        )
    })
}

fn setup_digest(
    params: &Rlwe128Params,
    pk_digest: &[u8; 32],
    vk_matrix_seed: &[u8; 32],
    share_vks: &[ShareVerificationKey],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/setup/v1");
    params.encode(&mut h);
    h.update(pk_digest);
    h.update(vk_matrix_seed);
    for vk in share_vks {
        h.update(&(vk.custodian_id as u64).to_le_bytes());
        for row in &vk.rows {
            row.absorb(&mut h);
        }
    }
    *h.finalize().as_bytes()
}

/// Sample a `CBD(RLWE_CBD_ETA)` polynomial in `[-2, 2]^n` (secret, encryption randomness or error).
fn sample_cbd2(n: usize, rng: &mut XofRng) -> Vec<i64> {
    const _: () = assert!(RLWE_CBD_ETA == 2);
    (0..n)
        .map(|_| {
            let bits = rng.next_u64();
            let pos = ((bits & 1) + ((bits >> 1) & 1)) as i64;
            let neg = (((bits >> 2) & 1) + ((bits >> 3) & 1)) as i64;
            pos - neg
        })
        .collect()
}

/// Trusted-dealer `(t, N)` threshold RLWE key generation over `R = Z_{2^128}[X]/(X^n + 1)` with
/// `GR(2^128, 5)` Shamir shares at the Teichmuller points and committed share verification keys.
pub fn keygen_threshold(
    params: &Rlwe128Params,
    rng: &mut XofRng,
) -> Result<(ThresholdSetup, Vec<CustodianKeyShare>), Error> {
    params.validate()?;
    let n = params.ring_degree();
    let a = Rlwe128Poly::random(n, rng);
    let mut s_small = sample_cbd2(n, rng);
    let mut s_poly = Rlwe128Poly::from_i64_slice(&s_small)?;
    wipe(&mut s_small, 0);
    let e_pk = Rlwe128Poly::from_i64_slice(&sample_cbd2(n, rng))?;

    let a_ntt = NttPoly5::from_poly(&a);
    let b = e_pk.sub(&s_poly.mul_with_ntt(&a_ntt)); // b = -a*s + e_pk
    let b_ntt = NttPoly5::from_poly(&b);

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"gr128-rlwe-fba/pk/v2");
    hasher.update(&(n as u64).to_le_bytes());
    a.absorb(&mut hasher);
    b.absorb(&mut hasher);
    let pk_digest: [u8; 32] = *hasher.finalize().as_bytes();

    let pts = Gr128_5::teichmuller_points();
    let mut custodian_polys: Vec<Vec<Gr128_5>> =
        (0..params.num_custodians).map(|_| Vec::with_capacity(n)).collect();
    let mut coeff_poly = vec![Gr128_5::ZERO; params.threshold];
    for m in 0..n {
        coeff_poly[0] = Gr128_5::from_u128(s_poly.0[m]);
        for k in 1..params.threshold {
            coeff_poly[k] = Gr128_5::random(rng);
        }
        for j in 0..params.num_custodians {
            custodian_polys[j].push(poly_eval_gr128(&coeff_poly, pts[j]));
        }
    }
    wipe(&mut s_poly.0, 0);
    wipe(&mut coeff_poly, Gr128_5::ZERO);
    let shares: Vec<CustodianKeyShare> = custodian_polys
        .into_iter()
        .enumerate()
        .map(|(j, secret_share)| CustodianKeyShare {
            custodian_id: j + 1,
            eval_point: pts[j],
            secret_share,
        })
        .collect();

    let mut seed_h = blake3::Hasher::new();
    seed_h.update(b"gr128-fba/vk-matrix-seed/v1");
    seed_h.update(&pk_digest);
    let vk_matrix_seed: [u8; 32] = *seed_h.finalize().as_bytes();
    let vk_a = derive_vk_matrix(&vk_matrix_seed, n);
    let vk_a_ntt: Vec<NttPoly5> = vk_a.iter().map(NttPoly5::from_poly).collect();
    let mut share_vks = Vec::with_capacity(shares.len());
    for share in &shares {
        let mut rows = Vec::with_capacity(5 * VK_ROWS_PER_LIMB);
        for d in 0..5 {
            let mut limb = share.limb_poly(d);
            for a_b in &vk_a_ntt {
                let mut row = limb.mul_with_ntt(a_b);
                row.add_assign(&Rlwe128Poly::from_i64_slice(&sample_cbd2(n, rng))?);
                rows.push(row);
            }
            wipe(&mut limb.0, 0);
        }
        share_vks.push(ShareVerificationKey {
            custodian_id: share.custodian_id,
            rows,
        });
    }
    let vk_a_adj_ntt = std::array::from_fn(|b| NttPoly5::from_poly(&vk_a[b].adjoint()));
    let digest = setup_digest(params, &pk_digest, &vk_matrix_seed, &share_vks);

    Ok((
        ThresholdSetup {
            params: *params,
            pk: Rlwe128PublicKey {
                a,
                b,
                pk_digest,
                a_ntt,
                b_ntt,
            },
            vk_matrix_seed,
            share_vks,
            setup_digest: digest,
            vk_a,
            vk_a_adj_ntt,
        },
        shares,
    ))
}

// Section 6: Monotone Step Curves, Order Bindings and Ciphertexts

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

    /// Pack into an `n`-coefficient plaintext polynomial (`0..B` buy, `B..2B` sell, rest 0).
    pub fn to_rlwe_poly(&self, n: usize) -> Rlwe128Poly {
        let b = self.buy_curve.len();
        let mut m = vec![0u128; n];
        m[..b].copy_from_slice(&self.buy_curve);
        m[b..(2 * b)].copy_from_slice(&self.sell_curve);
        Rlwe128Poly(m)
    }
}

/// Deterministic no-spoofing predicate on a monotone boolean-gated step curve.
///
/// Enforces booleanity, buy non-increasing / sell non-decreasing monotonicity, exact gating
/// `v_k == b_k * amount` in `u128` (rejecting `u128::MAX` / `2^48 - X` wrap spoofing), and
/// `0 <= amount <= min(note_balance, max_order_amount) < 2^36`.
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
            if (curve.buy_bits[k + 1] & (1 ^ curve.buy_bits[k])) != 0 {
                return Err(Error::Admission);
            }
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
    pub fn zero(n: usize) -> Self {
        Self {
            c0: Rlwe128Poly::zero(n),
            c1: Rlwe128Poly::zero(n),
        }
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        self.c0.add_assign(&rhs.c0);
        self.c1.add_assign(&rhs.c1);
    }

    fn digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/ciphertext/v1");
        self.c0.absorb(&mut h);
        self.c1.absorb(&mut h);
        *h.finalize().as_bytes()
    }
}

/// Public binding of an order to one venue, one batch epoch, one spend nullifier and the burned
/// input note. Every field enters the proof's Fiat-Shamir statement, so a proof cannot be
/// replayed into another venue or epoch, and a nullifier is admitted at most once per venue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OrderBinding {
    pub venue_id: [u8; 32],
    pub batch_epoch: u64,
    pub order_nullifier: [u8; 32],
    pub burned_note_cm: [u8; 32],
}

impl OrderBinding {
    fn absorb(&self, h: &mut blake3::Hasher) {
        h.update(&self.venue_id);
        h.update(&self.batch_epoch.to_le_bytes());
        h.update(&self.order_nullifier);
        h.update(&self.burned_note_cm);
    }
}

/// Single 1-step encrypted order submitted by a trader.
#[derive(Clone, Debug)]
pub struct EncryptedOrder {
    pub binding: OrderBinding,
    pub note_balance: u64,
    pub ciphertext: Rlwe128Ciphertext,
    pub proof: VoleithProof,
}

/// `Enc_pk(m; u, e0, e1) = (b*u + e0 + 2^80*m, a*u + e1)`.
fn rlwe_encrypt_raw(
    pk: &Rlwe128PublicKey,
    m: &Rlwe128Poly,
    u: &[i64],
    e0: &[i64],
    e1: &[i64],
) -> Result<Rlwe128Ciphertext, Error> {
    let u_ntt = NttPoly5::from_poly(&Rlwe128Poly::from_i64_slice(u)?);
    let mut c0 = u_ntt.mul_to_poly(&pk.b_ntt);
    c0.add_assign(&Rlwe128Poly::from_i64_slice(e0)?);
    for (slot, &m_k) in c0.0.iter_mut().zip(&m.0) {
        *slot = slot.wrapping_add(m_k.wrapping_shl(DELTA_SHIFT));
    }
    let mut c1 = u_ntt.mul_to_poly(&pk.a_ntt);
    c1.add_assign(&Rlwe128Poly::from_i64_slice(e1)?);
    Ok(Rlwe128Ciphertext { c0, c1 })
}


// Section 7: GR(2^128, 5) VOLE-in-the-Head with a Combined GR(2^128, 130) QuickSilver Check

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
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/vole-wires/v1");
        h.update(seed);
        let mut xof = h.finalize_xof();
        let bytes = &mut raw_buf[..num_wires * 16];
        xof.fill(bytes);
        for (slot, chunk) in out.iter_mut().take(num_wires).zip(bytes.chunks_exact(16)) {
            *slot = u128::from_le_bytes(chunk.try_into().expect("16-byte chunk"));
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
            } else if let Some(seed) = nodes[32 + j] {
                leaves[j] = Some(seed);
                commits[j] = Ggm32Tree::leaf_commit(j, &seed);
            }
        }
        let root = Ggm32Tree::merkle_root_from_leaf_commits(&commits);
        (leaves, root)
    }
}

/// Non-interactive VOLE-in-the-Head proof over `GR(2^128, 5)` (26 repetitions) with one
/// combined QuickSilver check over `GR(2^128, 130)`.
///
/// Fiat-Shamir order: statement -> (tree roots, mask shifts, round-1 masked witness, linear
/// tags) -> projection challenge -> round-2 masked witness -> batching challenge `chi` ->
/// `(A1, A0)` -> `Delta` -> GGM openings.
#[derive(Clone, Debug)]
pub struct VoleithProof {
    /// GGM 32-leaf commitment roots, one per repetition.
    pub tree_roots: Vec<[u8; 32]>,
    /// Masked witness `w - u^(0)` (round-1 wires followed by round-2 wires).
    pub masked_witness: Vec<u128>,
    /// Per-repetition mask shifts `u^(0) - u^(l)` for `l >= 1`.
    pub mask_shifts: Vec<Vec<u128>>,
    /// Per-repetition hashes of the linear-relation tags (empty when unused).
    pub linear_tags: Vec<[u8; 32]>,
    /// Masked linear coefficient `A1` of the combined QuickSilver polynomial.
    pub qs_a1: GrExt,
    /// Masked constant coefficient `A0` of the combined QuickSilver polynomial.
    pub qs_a0: GrExt,
    /// 31-of-32 GGM leaf openings per repetition.
    pub openings: Vec<Ggm32Opening>,
}

/// Prover-side VOLE correlations: `v[i].0[l] = sum_j gamma_j * leaf_j^(l)[i]` and
/// `u^(l) = sum_j leaf_j^(l)` so that the verifier's key is `q = w * Delta - v`.
struct VoleProver {
    trees: Vec<Ggm32Tree>,
    tree_roots: Vec<[u8; 32]>,
    u0: Vec<u128>,
    mask_shifts: Vec<Vec<u128>>,
    v: Vec<GrExt>,
}

fn vole_commit(num_wires: usize, rng: &mut XofRng) -> VoleProver {
    let mut v = vec![GrExt::ZERO; num_wires];
    let mut u0 = Vec::new();
    let mut mask_shifts = Vec::with_capacity(VOLE_REPS - 1);
    let mut trees = Vec::with_capacity(VOLE_REPS);
    let mut tree_roots = Vec::with_capacity(VOLE_REPS);
    let mut raw = vec![0u8; num_wires * 16];
    let mut leaf = vec![0u128; num_wires];
    for rep in 0..VOLE_REPS {
        let mut root_seed = [0u8; 32];
        rng.fill(&mut root_seed);
        let tree = Ggm32Tree::from_root_seed(root_seed);
        tree_roots.push(tree.commit_root());
        let mut u = vec![0u128; num_wires];
        for j in 0..32 {
            Ggm32Tree::expand_leaf_wires(&tree.nodes[32 + j], num_wires, &mut raw, &mut leaf);
            for i in 0..num_wires {
                let x = leaf[i];
                u[i] = u[i].wrapping_add(x);
                let slot = &mut v[i].0[rep].0;
                for d in 0..5 {
                    if (j >> d) & 1 == 1 {
                        slot[d] = slot[d].wrapping_add(x);
                    }
                }
            }
        }
        if rep == 0 {
            u0 = u;
        } else {
            mask_shifts.push(u0.iter().zip(&u).map(|(&a, &b)| a.wrapping_sub(b)).collect());
        }
        trees.push(tree);
    }
    VoleProver {
        trees,
        tree_roots,
        u0,
        mask_shifts,
        v,
    }
}

fn check_vole_proof_shape(pf: &VoleithProof, num_wires: usize, tags: usize) -> Result<(), Error> {
    if pf.tree_roots.len() != VOLE_REPS
        || pf.masked_witness.len() != num_wires
        || pf.mask_shifts.len() != VOLE_REPS - 1
        || pf.linear_tags.len() != tags
        || pf.openings.len() != VOLE_REPS
        || pf.mask_shifts.iter().any(|s| s.len() != num_wires)
    {
        return Err(Error::Shape);
    }
    Ok(())
}

/// Verifier keys `q[i].0[l] = sum_{j != j*_l} (Delta_l - gamma_j) * leaf_j[i] + d^(l)[i] * Delta_l`
/// `= w_i * Delta_l - v_i^(l)` for an honest prover.
fn vole_reconstruct_q(pf: &VoleithProof, num_wires: usize, deltas: &[usize]) -> Result<Vec<GrExt>, Error> {
    let mut q = vec![GrExt::ZERO; num_wires];
    let mut raw = vec![0u8; num_wires * 16];
    let mut leaf = vec![0u128; num_wires];
    for rep in 0..VOLE_REPS {
        let j_star = deltas[rep];
        let (leaves, root) = pf.openings[rep].reconstruct_leaves(j_star);
        if root != pf.tree_roots[rep] {
            return Err(Error::Admission);
        }
        for j in 0..32 {
            if j == j_star {
                continue;
            }
            let seed = leaves[j].ok_or(Error::Admission)?;
            Ggm32Tree::expand_leaf_wires(&seed, num_wires, &mut raw, &mut leaf);
            let mut signs = [0i8; 5];
            for d in 0..5 {
                signs[d] = (((j_star >> d) & 1) as i8) - (((j >> d) & 1) as i8);
            }
            for i in 0..num_wires {
                let x = leaf[i];
                let slot = &mut q[i].0[rep].0;
                for d in 0..5 {
                    match signs[d] {
                        1 => slot[d] = slot[d].wrapping_add(x),
                        -1 => slot[d] = slot[d].wrapping_sub(x),
                        _ => {}
                    }
                }
            }
        }
        for i in 0..num_wires {
            let d_i = if rep == 0 {
                pf.masked_witness[i]
            } else {
                pf.masked_witness[i].wrapping_add(pf.mask_shifts[rep - 1][i])
            };
            let slot = &mut q[i].0[rep].0;
            for d in 0..5 {
                if (j_star >> d) & 1 == 1 {
                    slot[d] = slot[d].wrapping_add(d_i);
                }
            }
        }
    }
    Ok(q)
}

fn absorb_vole_round1(h: &mut blake3::Hasher, roots: &[[u8; 32]], shifts: &[Vec<u128>], masked_r1: &[u128], tags: &[[u8; 32]]) {
    for r in roots {
        h.update(r);
    }
    for s in shifts {
        absorb_u128s(h, s);
    }
    absorb_u128s(h, masked_r1);
    for t in tags {
        h.update(t);
    }
}

/// `Delta_l` indices squeezed AFTER `(A1, A0)` are bound into the transcript.
fn derive_vole_deltas(seed2: &[u8; 32], a1: &GrExt, a0: &GrExt) -> Vec<usize> {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/fs-delta/v2");
    h.update(seed2);
    a1.absorb(&mut h);
    a0.absorb(&mut h);
    let mut xof = h.finalize_xof();
    let mut bytes = [0u8; VOLE_REPS];
    xof.fill(&mut bytes);
    bytes.iter().map(|&b| (b & 31) as usize).collect()
}

/// One side (prover or verifier) of the combined QuickSilver constraint system.
trait QsSide {
    type Val: Clone;
    fn wire(&self, i: usize) -> Self::Val;
    fn constant(&self, c: u128) -> Self::Val;
    fn add(&self, a: &Self::Val, b: &Self::Val) -> Self::Val;
    fn sub(&self, a: &Self::Val, b: &Self::Val) -> Self::Val;
    /// `sum_k coeffs[k] * vals[k]`.
    fn dot(&self, vals: &[Self::Val], coeffs: &[u128]) -> Self::Val;
    /// `sum_k coeffs[k] * wire(start + k)`.
    fn wire_dot(&self, start: usize, coeffs: &[u128]) -> Self::Val;
    /// `sum_{k : bit k set} wire(start + k)` over `len` wires.
    fn wire_bitset_sum(&self, start: usize, len: usize, bits: &[u64]) -> Self::Val;
    /// Constrain `x * y == z`.
    fn mul_gate(&mut self, x: &Self::Val, y: &Self::Val, z: &Self::Val);
    /// Constrain the affine value `z == 0`.
    fn zero_gate(&mut self, z: &Self::Val);
}

struct QsProver<'a> {
    w: &'a [u128],
    v: &'a [GrExt],
    chi: ExtChiStream,
    a1: GrExt,
    a0: GrExt,
}

impl QsSide for QsProver<'_> {
    type Val = (u128, GrExt);

    fn wire(&self, i: usize) -> Self::Val {
        (self.w[i], self.v[i])
    }

    fn constant(&self, c: u128) -> Self::Val {
        (c, GrExt::ZERO)
    }

    fn add(&self, a: &Self::Val, b: &Self::Val) -> Self::Val {
        (a.0.wrapping_add(b.0), a.1 + b.1)
    }

    fn sub(&self, a: &Self::Val, b: &Self::Val) -> Self::Val {
        (a.0.wrapping_sub(b.0), a.1 - b.1)
    }

    fn dot(&self, vals: &[Self::Val], coeffs: &[u128]) -> Self::Val {
        let mut w = 0u128;
        let mut v = GrExt::ZERO;
        for (val, &c) in vals.iter().zip(coeffs) {
            w = w.wrapping_add(val.0.wrapping_mul(c));
            v.add_scaled_assign(&val.1, c);
        }
        (w, v)
    }

    fn wire_dot(&self, start: usize, coeffs: &[u128]) -> Self::Val {
        let mut w = 0u128;
        let mut v = GrExt::ZERO;
        for (k, &c) in coeffs.iter().enumerate() {
            w = w.wrapping_add(self.w[start + k].wrapping_mul(c));
            v.add_scaled_assign(&self.v[start + k], c);
        }
        (w, v)
    }

    fn wire_bitset_sum(&self, start: usize, len: usize, bits: &[u64]) -> Self::Val {
        let mut w = 0u128;
        let mut v = GrExt::ZERO;
        for k in 0..len {
            if bit_at(bits, k) {
                w = w.wrapping_add(self.w[start + k]);
                v.add_assign(&self.v[start + k]);
            }
        }
        (w, v)
    }

    fn mul_gate(&mut self, x: &Self::Val, y: &Self::Val, z: &Self::Val) {
        let c = self.chi.next_ext();
        // q = w*Delta - v  =>  qx*qy - qz*Delta = E*Delta^2 - lin*Delta + vx*vy.
        let mut lin = y.1.scale_u128(x.0);
        lin.add_scaled_assign(&x.1, y.0);
        lin.sub_assign(&z.1);
        self.a1.add_assign(&c.mul_ext(&lin));
        self.a0.add_assign(&c.mul_ext(&x.1.mul_ext(&y.1)));
    }

    fn zero_gate(&mut self, z: &Self::Val) {
        let c = self.chi.next_ext();
        self.a1.sub_assign(&c.mul_ext(&z.1));
    }
}

struct QsVerifier<'a> {
    q: &'a [GrExt],
    delta: GrExt,
    chi: ExtChiStream,
    acc: GrExt,
}

impl QsSide for QsVerifier<'_> {
    type Val = GrExt;

    fn wire(&self, i: usize) -> GrExt {
        self.q[i]
    }

    fn constant(&self, c: u128) -> GrExt {
        self.delta.scale_u128(c)
    }

    fn add(&self, a: &GrExt, b: &GrExt) -> GrExt {
        *a + *b
    }

    fn sub(&self, a: &GrExt, b: &GrExt) -> GrExt {
        *a - *b
    }

    fn dot(&self, vals: &[GrExt], coeffs: &[u128]) -> GrExt {
        let mut acc = GrExt::ZERO;
        for (val, &c) in vals.iter().zip(coeffs) {
            acc.add_scaled_assign(val, c);
        }
        acc
    }

    fn wire_dot(&self, start: usize, coeffs: &[u128]) -> GrExt {
        let mut acc = GrExt::ZERO;
        for (k, &c) in coeffs.iter().enumerate() {
            acc.add_scaled_assign(&self.q[start + k], c);
        }
        acc
    }

    fn wire_bitset_sum(&self, start: usize, len: usize, bits: &[u64]) -> GrExt {
        let mut acc = GrExt::ZERO;
        for k in 0..len {
            if bit_at(bits, k) {
                acc.add_assign(&self.q[start + k]);
            }
        }
        acc
    }

    fn mul_gate(&mut self, x: &GrExt, y: &GrExt, z: &GrExt) {
        let c = self.chi.next_ext();
        let t = x.mul_ext(y) - z.mul_ext(&self.delta);
        self.acc.add_assign(&c.mul_ext(&t));
    }

    fn zero_gate(&mut self, z: &GrExt) {
        let c = self.chi.next_ext();
        self.acc.sub_assign(&c.mul_ext(&z.mul_ext(&self.delta)));
    }
}

/// Prover finalization: subtract the dedicated mask `m1 = sum Y^d Z^l w[mask + 5l + d]`
/// (used by no other gate, so `(A1, A0)` is uniformly masked).
fn qs_prover_finish(p: &QsProver<'_>, mask_start: usize) -> (GrExt, GrExt) {
    let mut m1 = GrExt::ZERO;
    let mut v_mask = GrExt::ZERO;
    for l in 0..EXT_DEG {
        for d in 0..5 {
            let i = mask_start + 5 * l + d;
            m1.0[l].0[d] = p.w[i];
            v_mask.add_assign(&GrExt::basis(l, d).mul_ext(&p.v[i]));
        }
    }
    (p.a1 - m1, p.a0 - v_mask)
}

/// Verifier finalization: `acc + q_mask == A0 - A1 * Delta`.
fn qs_verifier_finish(vf: &QsVerifier<'_>, mask_start: usize, a1: &GrExt, a0: &GrExt) -> bool {
    let mut q_mask = GrExt::ZERO;
    for l in 0..EXT_DEG {
        for d in 0..5 {
            q_mask.add_assign(&GrExt::basis(l, d).mul_ext(&vf.q[mask_start + 5 * l + d]));
        }
    }
    vf.acc + q_mask == *a0 - a1.mul_ext(&vf.delta)
}

/// `sum_{k : bit k set} xs[k]` over the integers, or `None` on `i128` overflow (only reachable
/// with a witness that is not short, which the prover must refuse rather than panic on).
fn checked_bitset_sum(bits: &[u64], xs: &[i128]) -> Option<i128> {
    xs.iter()
        .enumerate()
        .filter(|&(k, _)| bit_at(bits, k))
        .try_fold(0i128, |acc, (_, &x)| acc.checked_add(x))
}

/// Bits of `value + offset` (`width` bits), or `None` if outside `[0, 2^width)`.
fn window_bits_of(value: i128, offset: u128, width: u32) -> Option<u128> {
    let shifted = value.checked_add(offset as i128)?;
    if shifted < 0 || (shifted as u128) >> width != 0 {
        return None;
    }
    Some(shifted as u128)
}

fn pow2_coeffs(width: u32) -> Vec<u128> {
    (0..width).map(|b| 1u128 << b).collect()
}

// Section 8: Order Well-Formedness Proof

/// Wire layout of the order witness.
#[derive(Clone, Copy, Debug)]
struct OrderLayout {
    num_ticks: usize,
    n: usize,
    buy_bits: usize,
    sell_bits: usize,
    buy_amt_bits: usize,
    buy_slack_bits: usize,
    sell_amt_bits: usize,
    sell_slack_bits: usize,
    m_buy: usize,
    m_sell: usize,
    /// `u`, `e0`, `e1` as consecutive full `Z_{2^128}` wires (`3n`).
    u: usize,
    e0: usize,
    e1: usize,
    qs_mask: usize,
    /// End of round-1 wires.
    round1_end: usize,
    /// `PROJECTION_ROWS * proj_width` boolean wires committed after the projection challenge.
    proj_bits: usize,
    proj_width: u32,
    total_wires: usize,
}

impl OrderLayout {
    fn new(params: &Rlwe128Params) -> Self {
        let num_ticks = params.num_ticks;
        let n = params.ring_degree();
        let proj_width = params.order_projection_bits();
        let buy_bits = 0;
        let sell_bits = buy_bits + num_ticks;
        let buy_amt_bits = sell_bits + num_ticks;
        let buy_slack_bits = buy_amt_bits + AMOUNT_RANGE_BITS;
        let sell_amt_bits = buy_slack_bits + AMOUNT_RANGE_BITS;
        let sell_slack_bits = sell_amt_bits + AMOUNT_RANGE_BITS;
        let m_buy = sell_slack_bits + AMOUNT_RANGE_BITS;
        let m_sell = m_buy + num_ticks;
        let u = m_sell + num_ticks;
        let e0 = u + n;
        let e1 = e0 + n;
        let qs_mask = e1 + n;
        let round1_end = qs_mask + QS_MASK_WIRES;
        let proj_bits = round1_end;
        let total_wires = proj_bits + PROJECTION_ROWS * proj_width as usize;
        Self {
            num_ticks,
            n,
            buy_bits,
            sell_bits,
            buy_amt_bits,
            buy_slack_bits,
            sell_amt_bits,
            sell_slack_bits,
            m_buy,
            m_sell,
            u,
            e0,
            e1,
            qs_mask,
            round1_end,
            proj_bits,
            proj_width,
            total_wires,
        }
    }
}

/// The complete order constraint system, written once for prover and verifier.
fn order_constraints<S: QsSide>(
    s: &mut S,
    lay: &OrderLayout,
    effective_cap: u128,
    proj: &[Vec<u64>],
) {
    let zero = s.constant(0);
    let one = s.constant(1);
    let bool_ranges = [
        (lay.buy_bits, lay.num_ticks),
        (lay.sell_bits, lay.num_ticks),
        (lay.buy_amt_bits, AMOUNT_RANGE_BITS),
        (lay.buy_slack_bits, AMOUNT_RANGE_BITS),
        (lay.sell_amt_bits, AMOUNT_RANGE_BITS),
        (lay.sell_slack_bits, AMOUNT_RANGE_BITS),
        (lay.proj_bits, PROJECTION_ROWS * lay.proj_width as usize),
    ];
    for (start, len) in bool_ranges {
        for i in start..(start + len) {
            let x = s.wire(i);
            let xm1 = s.sub(&x, &one);
            s.mul_gate(&x, &xm1, &zero);
        }
    }
    // Buy non-increasing: b[k+1] * (1 - b[k]) == 0. Sell non-decreasing: b[k] * (1 - b[k+1]) == 0.
    for k in 0..(lay.num_ticks - 1) {
        let x = s.wire(lay.buy_bits + k + 1);
        let cur = s.wire(lay.buy_bits + k);
        let y = s.sub(&one, &cur);
        s.mul_gate(&x, &y, &zero);
        let x = s.wire(lay.sell_bits + k);
        let nxt = s.wire(lay.sell_bits + k + 1);
        let y = s.sub(&one, &nxt);
        s.mul_gate(&x, &y, &zero);
    }
    let pow2_amt = pow2_coeffs(AMOUNT_RANGE_BITS as u32);
    let buy_amt = s.wire_dot(lay.buy_amt_bits, &pow2_amt);
    let buy_slack = s.wire_dot(lay.buy_slack_bits, &pow2_amt);
    let sell_amt = s.wire_dot(lay.sell_amt_bits, &pow2_amt);
    let sell_slack = s.wire_dot(lay.sell_slack_bits, &pow2_amt);
    let cap = s.constant(effective_cap);
    // amount + slack == effective_cap with both 36-bit, so amount <= cap over the integers.
    let t = s.add(&buy_amt, &buy_slack);
    let z = s.sub(&t, &cap);
    s.zero_gate(&z);
    let t = s.add(&sell_amt, &sell_slack);
    let z = s.sub(&t, &cap);
    s.zero_gate(&z);
    for k in 0..lay.num_ticks {
        let b = s.wire(lay.buy_bits + k);
        let m = s.wire(lay.m_buy + k);
        s.mul_gate(&b, &buy_amt, &m);
        let b = s.wire(lay.sell_bits + k);
        let m = s.wire(lay.m_sell + k);
        s.mul_gate(&b, &sell_amt, &m);
    }
    // Projection range proof: sum_b 2^b bit[r][b] - T == <R_r, (u, e0, e1)>.
    let pow2_proj = pow2_coeffs(lay.proj_width);
    let offset = s.constant(6 * lay.n as u128);
    for (r, row) in proj.iter().enumerate() {
        let bits_val = s.wire_dot(lay.proj_bits + r * lay.proj_width as usize, &pow2_proj);
        let y = s.wire_bitset_sum(lay.u, 3 * lay.n, row);
        let t = s.sub(&bits_val, &offset);
        let z = s.sub(&t, &y);
        s.zero_gate(&z);
    }
}

fn order_statement_seed(
    pk: &Rlwe128PublicKey,
    params: &Rlwe128Params,
    binding: &OrderBinding,
    note_balance: u64,
    ct: &Rlwe128Ciphertext,
) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/order-stmt/v2");
    h.update(&pk.pk_digest);
    params.encode(&mut h);
    binding.absorb(&mut h);
    h.update(&note_balance.to_le_bytes());
    ct.c0.absorb(&mut h);
    ct.c1.absorb(&mut h);
    h
}

/// Per-repetition RLWE linear tag `H(b*V_u + V_e0 + 2^80*V_m, a*V_u + V_e1)` (prover side) or
/// `H(Delta*c0 - (b*Q_u + Q_e0 + 2^80*Q_m), Delta*c1 - (a*Q_u + Q_e1))` (verifier side).
fn hash_rlwe_vole_tags(v_c0: &[[u128; 5]], v_c1: &[[u128; 5]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/rlwe-vole-tag/v2");
    for elem in v_c0.iter().chain(v_c1) {
        absorb_u128s(&mut h, elem);
    }
    *h.finalize().as_bytes()
}

fn order_rlwe_tag_prover(pk: &Rlwe128PublicKey, lay: &OrderLayout, v: &[GrExt], rep: usize) -> [u8; 32] {
    let n = lay.n;
    let v_u: Vec<Gr128_5> = (0..n).map(|i| v[lay.u + i].0[rep]).collect();
    let (mut v_c1, mut v_c0) = mul_ntt_by_gr128_poly(&pk.a_ntt, &pk.b_ntt, &v_u);
    for i in 0..n {
        let v_e0 = v[lay.e0 + i].0[rep];
        let v_e1 = v[lay.e1 + i].0[rep];
        for d in 0..5 {
            v_c0[i][d] = v_c0[i][d].wrapping_add(v_e0.0[d]);
            v_c1[i][d] = v_c1[i][d].wrapping_add(v_e1.0[d]);
        }
    }
    for k in 0..lay.num_ticks {
        let v_mb = v[lay.m_buy + k].0[rep];
        let v_ms = v[lay.m_sell + k].0[rep];
        for d in 0..5 {
            v_c0[k][d] = v_c0[k][d].wrapping_add(v_mb.0[d].wrapping_shl(DELTA_SHIFT));
            v_c0[lay.num_ticks + k][d] =
                v_c0[lay.num_ticks + k][d].wrapping_add(v_ms.0[d].wrapping_shl(DELTA_SHIFT));
        }
    }
    hash_rlwe_vole_tags(&v_c0, &v_c1)
}

fn order_rlwe_tag_verifier(
    pk: &Rlwe128PublicKey,
    lay: &OrderLayout,
    ct: &Rlwe128Ciphertext,
    q: &[GrExt],
    rep: usize,
    delta: Gr128_5,
) -> [u8; 32] {
    let n = lay.n;
    let q_u: Vec<Gr128_5> = (0..n).map(|i| q[lay.u + i].0[rep]).collect();
    let (prod_a, prod_b) = mul_ntt_by_gr128_poly(&pk.a_ntt, &pk.b_ntt, &q_u);
    let mut v_c0 = vec![[0u128; 5]; n];
    let mut v_c1 = vec![[0u128; 5]; n];
    for i in 0..n {
        let q_e0 = q[lay.e0 + i].0[rep];
        let q_e1 = q[lay.e1 + i].0[rep];
        let c0_d = delta.scale_u128(ct.c0.0[i]);
        let c1_d = delta.scale_u128(ct.c1.0[i]);
        for d in 0..5 {
            v_c0[i][d] = c0_d.0[d].wrapping_sub(prod_b[i][d].wrapping_add(q_e0.0[d]));
            v_c1[i][d] = c1_d.0[d].wrapping_sub(prod_a[i][d].wrapping_add(q_e1.0[d]));
        }
    }
    for k in 0..lay.num_ticks {
        let q_mb = q[lay.m_buy + k].0[rep];
        let q_ms = q[lay.m_sell + k].0[rep];
        for d in 0..5 {
            v_c0[k][d] = v_c0[k][d].wrapping_sub(q_mb.0[d].wrapping_shl(DELTA_SHIFT));
            v_c0[lay.num_ticks + k][d] =
                v_c0[lay.num_ticks + k][d].wrapping_sub(q_ms.0[d].wrapping_shl(DELTA_SHIFT));
        }
    }
    hash_rlwe_vole_tags(&v_c0, &v_c1)
}

/// Encrypt a monotone step order in 1 step (no commit-reveal) and attach a non-interactive
/// VOLE-in-the-Head well-formedness proof bound to `binding`.
pub fn encrypt_order(
    pk: &Rlwe128PublicKey,
    params: &Rlwe128Params,
    binding: OrderBinding,
    side: OrderSide,
    note_balance: u64,
    rng: &mut XofRng,
) -> Result<EncryptedOrder, Error> {
    params.validate()?;
    let n = params.ring_degree();
    if pk.a.degree() != n {
        return Err(Error::Shape);
    }
    let curve = StepCurvePlaintext::from_order_side(
        side,
        note_balance,
        params.num_ticks,
        params.max_order_amount,
    )?;
    let effective_cap = note_balance.min(params.max_order_amount) as u128;

    let u = sample_cbd2(n, rng);
    let e0 = sample_cbd2(n, rng);
    let e1 = sample_cbd2(n, rng);
    let ct = rlwe_encrypt_raw(pk, &curve.to_rlwe_poly(n), &u, &e0, &e1)?;

    let lay = OrderLayout::new(params);
    let mut w = vec![0u128; lay.total_wires];
    for k in 0..lay.num_ticks {
        w[lay.buy_bits + k] = curve.buy_bits[k] as u128;
        w[lay.sell_bits + k] = curve.sell_bits[k] as u128;
        w[lay.m_buy + k] = curve.buy_curve[k];
        w[lay.m_sell + k] = curve.sell_curve[k];
    }
    let buy_slack = effective_cap - curve.buy_amount;
    let sell_slack = effective_cap - curve.sell_amount;
    for r in 0..AMOUNT_RANGE_BITS {
        w[lay.buy_amt_bits + r] = (curve.buy_amount >> r) & 1;
        w[lay.buy_slack_bits + r] = (buy_slack >> r) & 1;
        w[lay.sell_amt_bits + r] = (curve.sell_amount >> r) & 1;
        w[lay.sell_slack_bits + r] = (sell_slack >> r) & 1;
    }
    for i in 0..n {
        w[lay.u + i] = u[i] as i128 as u128;
        w[lay.e0 + i] = e0[i] as i128 as u128;
        w[lay.e1 + i] = e1[i] as i128 as u128;
    }
    for i in 0..QS_MASK_WIRES {
        w[lay.qs_mask + i] = (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64);
    }

    let vole = vole_commit(lay.total_wires, rng);
    let mut masked: Vec<u128> = w.iter().zip(&vole.u0).map(|(&a, &b)| a.wrapping_sub(b)).collect();
    let tags: Vec<[u8; 32]> = (0..VOLE_REPS)
        .map(|rep| order_rlwe_tag_prover(pk, &lay, &vole.v, rep))
        .collect();

    let mut h = order_statement_seed(pk, params, &binding, note_balance, &ct);
    absorb_vole_round1(&mut h, &vole.tree_roots, &vole.mask_shifts, &masked[..lay.round1_end], &tags);
    let seed1: [u8; 32] = *h.finalize().as_bytes();

    let proj = projection_bitsets(&seed1, b"order-randomness", PROJECTION_ROWS, 3 * n);
    let randomness: Vec<i64> = u.iter().chain(&e0).chain(&e1).copied().collect();
    for (r, row) in proj.iter().enumerate() {
        let mut y: i128 = 0;
        for (k, &x) in randomness.iter().enumerate() {
            if bit_at(row, k) {
                y += x as i128;
            }
        }
        let val = window_bits_of(y, 6 * n as u128, lay.proj_width).ok_or(Error::Admission)?;
        for b in 0..lay.proj_width as usize {
            let i = lay.proj_bits + r * lay.proj_width as usize + b;
            w[i] = (val >> b) & 1;
            masked[i] = w[i].wrapping_sub(vole.u0[i]);
        }
    }
    let mut h2 = blake3::Hasher::new();
    h2.update(b"gr128-fba/order-round2/v2");
    h2.update(&seed1);
    absorb_u128s(&mut h2, &masked[lay.round1_end..]);
    let seed2: [u8; 32] = *h2.finalize().as_bytes();

    let mut prover = QsProver {
        w: &w,
        v: &vole.v,
        chi: ExtChiStream::new(&seed2),
        a1: GrExt::ZERO,
        a0: GrExt::ZERO,
    };
    order_constraints(&mut prover, &lay, effective_cap, &proj);
    let (qs_a1, qs_a0) = qs_prover_finish(&prover, lay.qs_mask);
    let deltas = derive_vole_deltas(&seed2, &qs_a1, &qs_a0);
    let openings = vole
        .trees
        .iter()
        .zip(&deltas)
        .map(|(tree, &j)| tree.open_except(j))
        .collect();

    Ok(EncryptedOrder {
        binding,
        note_balance,
        ciphertext: ct,
        proof: VoleithProof {
            tree_roots: vole.tree_roots,
            masked_witness: masked,
            mask_shifts: vole.mask_shifts,
            linear_tags: tags,
            qs_a1,
            qs_a0,
            openings,
        },
    })
}

/// Verify an encrypted order's VOLE-in-the-Head well-formedness proof against its binding.
pub fn verify_order_well_formedness(
    pk: &Rlwe128PublicKey,
    params: &Rlwe128Params,
    order: &EncryptedOrder,
) -> Result<(), Error> {
    params.validate()?;
    let n = params.ring_degree();
    if pk.a.degree() != n || order.ciphertext.c0.degree() != n || order.ciphertext.c1.degree() != n {
        return Err(Error::Shape);
    }
    let effective_cap = order.note_balance.min(params.max_order_amount) as u128;
    let lay = OrderLayout::new(params);
    let pf = &order.proof;
    check_vole_proof_shape(pf, lay.total_wires, VOLE_REPS)?;

    let mut h = order_statement_seed(pk, params, &order.binding, order.note_balance, &order.ciphertext);
    absorb_vole_round1(&mut h, &pf.tree_roots, &pf.mask_shifts, &pf.masked_witness[..lay.round1_end], &pf.linear_tags);
    let seed1: [u8; 32] = *h.finalize().as_bytes();
    let proj = projection_bitsets(&seed1, b"order-randomness", PROJECTION_ROWS, 3 * n);
    let mut h2 = blake3::Hasher::new();
    h2.update(b"gr128-fba/order-round2/v2");
    h2.update(&seed1);
    absorb_u128s(&mut h2, &pf.masked_witness[lay.round1_end..]);
    let seed2: [u8; 32] = *h2.finalize().as_bytes();
    let deltas = derive_vole_deltas(&seed2, &pf.qs_a1, &pf.qs_a0);

    let q = vole_reconstruct_q(pf, lay.total_wires, &deltas)?;
    for rep in 0..VOLE_REPS {
        let delta_l = Gr128_5::from_bits5(deltas[rep] as u8);
        if order_rlwe_tag_verifier(pk, &lay, &order.ciphertext, &q, rep, delta_l) != pf.linear_tags[rep] {
            return Err(Error::Admission);
        }
    }
    let mut verifier = QsVerifier {
        q: &q,
        delta: GrExt::from_delta_indices(&deltas),
        chi: ExtChiStream::new(&seed2),
        acc: GrExt::ZERO,
    };
    order_constraints(&mut verifier, &lay, effective_cap, &proj);
    if !qs_verifier_finish(&verifier, lay.qs_mask, &pf.qs_a1, &pf.qs_a0) {
        return Err(Error::Admission);
    }
    Ok(())
}


// Section 9: Admitted Batches and Verifiable, Batch-Bound Threshold Partial Decryption

/// One admitted order's public footprint in a batch transcript.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AdmittedEntry {
    order_nullifier: [u8; 32],
    burned_note_cm: [u8; 32],
    ciphertext_digest: [u8; 32],
}

/// A sealed batch of proof-verified orders: the ONLY object threshold decryption accepts.
///
/// Constructed exclusively by [`AdmittedBatch::seal`] (full re-verification) or
/// [`Rlwe128FlowPool::seal_admitted_batch`] (incrementally verified admission). It holds at
/// least `min_batch_size` orders with venue-unique nullifiers, and its ciphertext is the
/// homomorphic sum plus a transcript-derived encryption of zero. A caller therefore cannot ask
/// custodians to decrypt a chosen `(c0, c1)` such as `c1 = 2^62` (which would reveal
/// `s_tilde_j mod 2^66` above the smudging), nor a batch whose `sum u_i` cancels to zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedBatch {
    venue_id: [u8; 32],
    batch_epoch: u64,
    entries: Vec<AdmittedEntry>,
    transcript_digest: [u8; 32],
    ciphertext: Rlwe128Ciphertext,
}

impl AdmittedBatch {
    pub fn venue_id(&self) -> &[u8; 32] {
        &self.venue_id
    }

    pub fn batch_epoch(&self) -> u64 {
        self.batch_epoch
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn order_nullifiers(&self) -> Vec<[u8; 32]> {
        self.entries.iter().map(|e| e.order_nullifier).collect()
    }

    /// Binding digest of `(setup, venue, epoch, every admitted order)`.
    pub fn transcript_digest(&self) -> &[u8; 32] {
        &self.transcript_digest
    }

    /// The re-randomized aggregate ciphertext custodians decrypt (read-only).
    pub fn ciphertext(&self) -> &Rlwe128Ciphertext {
        &self.ciphertext
    }

    /// Re-verify every order and seal them into a decryptable batch.
    ///
    /// Checks `min_batch_size <= orders.len() <= max_batch_orders`, that every order is bound to
    /// `(venue_id, batch_epoch)`, that nullifiers are unique and absent from
    /// `spent_nullifiers`, and every order's well-formedness proof.
    pub fn seal(
        setup: &ThresholdSetup,
        venue_id: [u8; 32],
        batch_epoch: u64,
        orders: &[EncryptedOrder],
        spent_nullifiers: &HashSet<[u8; 32]>,
    ) -> Result<Self, Error> {
        let params = &setup.params;
        if orders.len() < params.min_batch_size || orders.len() > params.max_batch_orders {
            return Err(Error::Admission);
        }
        let n = params.ring_degree();
        let mut seen = HashSet::with_capacity(orders.len());
        let mut sum = Rlwe128Ciphertext::zero(n);
        let mut entries = Vec::with_capacity(orders.len());
        for order in orders {
            if order.binding.venue_id != venue_id || order.binding.batch_epoch != batch_epoch {
                return Err(Error::Admission);
            }
            let nf = order.binding.order_nullifier;
            if spent_nullifiers.contains(&nf) || !seen.insert(nf) {
                return Err(Error::Admission);
            }
            verify_order_well_formedness(&setup.pk, params, order)?;
            sum.add_assign(&order.ciphertext);
            entries.push(AdmittedEntry {
                order_nullifier: nf,
                burned_note_cm: order.binding.burned_note_cm,
                ciphertext_digest: order.ciphertext.digest(),
            });
        }
        Self::finalize(setup, venue_id, batch_epoch, entries, sum)
    }

    fn finalize(
        setup: &ThresholdSetup,
        venue_id: [u8; 32],
        batch_epoch: u64,
        entries: Vec<AdmittedEntry>,
        mut sum: Rlwe128Ciphertext,
    ) -> Result<Self, Error> {
        let mut h = blake3::Hasher::new();
        h.update(b"gr128-fba/admitted-batch/v1");
        h.update(&setup.setup_digest);
        h.update(&venue_id);
        h.update(&batch_epoch.to_le_bytes());
        h.update(&(entries.len() as u64).to_le_bytes());
        for e in &entries {
            h.update(&e.order_nullifier);
            h.update(&e.burned_note_cm);
            h.update(&e.ciphertext_digest);
        }
        let transcript_digest: [u8; 32] = *h.finalize().as_bytes();

        // Transcript-derived encryption of zero: `sum_i u_i + u_r` cannot be steered to zero (or
        // to any other value) because `u_r` is a hash of the very orders that would cancel it.
        let mut seed_h = blake3::Hasher::new();
        seed_h.update(b"gr128-fba/batch-rerandomizer/v1");
        seed_h.update(&transcript_digest);
        let mut rng = XofRng::from_seed(*seed_h.finalize().as_bytes());
        let n = setup.params.ring_degree();
        let u_r = sample_cbd2(n, &mut rng);
        let e0_r = sample_cbd2(n, &mut rng);
        let e1_r = sample_cbd2(n, &mut rng);
        let rerand = rlwe_encrypt_raw(&setup.pk, &Rlwe128Poly::zero(n), &u_r, &e0_r, &e1_r)?;
        sum.add_assign(&rerand);

        Ok(Self {
            venue_id,
            batch_epoch,
            entries,
            transcript_digest,
            ciphertext: sum,
        })
    }
}

/// Partial decryption with a proof of correct, bounded-noise decryption under the committed
/// share verification key.
#[derive(Clone, Debug)]
pub struct VerifiablePartialDecryption {
    pub custodian_id: usize,
    pub active_set_ids: Vec<usize>,
    pub d_poly: Rlwe128Poly,
    pub proof: VoleithProof,
}

/// Why a published partial decryption is slashable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlashReason {
    /// Custodian id, active set, or polynomial shape is malformed.
    Malformed,
    /// The decryption-correctness proof does not verify (e.g. `d_j` shifted by `2^80 * delta`).
    ProofRejected,
}

/// Self-contained evidence that custodian `custodian_id` published an invalid partial for the
/// batch `batch_digest`; anyone holding the public setup and batch re-checks it with
/// [`SlashEvidence::reconfirm`].
#[derive(Clone, Debug)]
pub struct SlashEvidence {
    pub custodian_id: usize,
    pub setup_digest: [u8; 32],
    pub batch_digest: [u8; 32],
    pub reason: SlashReason,
    pub partial: VerifiablePartialDecryption,
}

impl SlashEvidence {
    /// Deterministically re-run verification; `true` iff the evidence is valid (the partial is
    /// rejected for this setup and batch).
    pub fn reconfirm(&self, setup: &ThresholdSetup, batch: &AdmittedBatch) -> bool {
        self.setup_digest == setup.setup_digest
            && &self.batch_digest == batch.transcript_digest()
            && self.partial.custodian_id == self.custodian_id
            && verify_partial_decryption(setup, batch, &self.partial).is_err()
    }
}

/// Outcome of a failed threshold decryption.
#[derive(Clone, Debug)]
pub enum DecryptionFailure {
    /// At least one custodian published an invalid partial; each entry is slashable.
    Slash(Vec<SlashEvidence>),
    /// Protocol misuse not attributable to a single custodian.
    Protocol(Error),
}

/// Sample centered Irwin-Hall smudging noise: the sum of 12 uniforms on
/// `[-2^{sigma-1}, 2^{sigma-1})`, so `sigma_std = 2^sigma` and `|e| < 6 * 2^sigma`.
fn sample_smudge(n: usize, smudge_sigma_bits: u32, rng: &mut XofRng) -> Vec<i128> {
    let mask: u128 = (1u128 << smudge_sigma_bits) - 1;
    let half: i128 = 1i128 << (smudge_sigma_bits - 1);
    (0..n)
        .map(|_| {
            let mut acc: i128 = 0;
            for _ in 0..12 {
                let raw = ((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64)) & mask;
                acc += (raw as i128) - half;
            }
            acc
        })
        .collect()
}

/// Lagrange share-conversion coefficients `l_d = pi_0(lambda_{S,j} * Y^d)`, so that
/// `s_tilde_j = pi_0(lambda_{S,j} * s_j) = sum_d l_d * s_j^(d)`.
fn share_conversion_coeffs(custodian_id: usize, active_ids: &[usize]) -> Result<[u128; 5], Error> {
    if active_ids.is_empty() || active_ids.len() > MAX_CUSTODIANS {
        return Err(Error::Share);
    }
    if active_ids.windows(2).any(|w| w[0] >= w[1]) {
        return Err(Error::Share);
    }
    let pos = active_ids
        .iter()
        .position(|&id| id == custodian_id)
        .ok_or(Error::Share)?;
    let pts = active_ids
        .iter()
        .map(|&id| Gr128_5::teichmuller_point(id))
        .collect::<Result<Vec<_>, _>>()?;
    let lam = lagrange_coeffs_at_zero(&pts)?[pos];
    Ok(std::array::from_fn(|d| lam.mul_y_pow(d).const_term()))
}

/// Wire layout of the partial-decryption witness.
#[derive(Clone, Copy, Debug)]
struct PartialLayout {
    n: usize,
    /// Share limbs `s^(d)[m]` at `d * n + m` (`5n` round-1 wires).
    qs_mask: usize,
    round1_end: usize,
    e_bits: usize,
    e_width: u32,
    vk_bits: usize,
    vk_width: u32,
    total_wires: usize,
}

impl PartialLayout {
    fn new(params: &Rlwe128Params) -> Self {
        let n = params.ring_degree();
        let e_width = params.smudge_projection_bits();
        let vk_width = params.vk_projection_bits();
        let qs_mask = 5 * n;
        let round1_end = qs_mask + QS_MASK_WIRES;
        let e_bits = round1_end;
        let vk_bits = e_bits + PROJECTION_ROWS * e_width as usize;
        let total_wires = vk_bits + PROJECTION_ROWS * vk_width as usize;
        Self {
            n,
            qs_mask,
            round1_end,
            e_bits,
            e_width,
            vk_bits,
            vk_width,
            total_wires,
        }
    }
}

/// Public linear functionals of the two projection range proofs:
/// - `e_j = d_j - c1 * s_tilde`: `<R_r, e_j> = <R_r, d_j> - <adj(c1) * R_r, s_tilde>`;
/// - `e_vk = vk - a_b * s^(d)`: `<R2_r, e_vk> = <R2_r, vk> - sum_d <H_r^(d), s^(d)>` with
///   `H_r^(d) = sum_b adj(a_b) * R2_r[d, b]`.
struct PartialFunctionals {
    e_const: Vec<u128>,
    e_coeffs: Vec<Rlwe128Poly>,
    vk_const: Vec<u128>,
    vk_coeffs: Vec<[Rlwe128Poly; 5]>,
}

fn partial_functionals(
    setup: &ThresholdSetup,
    c1: &Rlwe128Poly,
    d_poly: &Rlwe128Poly,
    vk: &ShareVerificationKey,
    seed1: &[u8; 32],
) -> PartialFunctionals {
    let n = c1.degree();
    let proj_e = projection_bitsets(seed1, b"partial-smudge", PROJECTION_ROWS, n);
    let proj_vk = projection_bitsets(seed1, b"partial-share-vk", PROJECTION_ROWS, 5 * VK_ROWS_PER_LIMB * n);
    let c1_adj = NttPoly5::from_poly(&c1.adjoint());
    let mut e_const = Vec::with_capacity(PROJECTION_ROWS);
    let mut e_coeffs = Vec::with_capacity(PROJECTION_ROWS);
    for row in &proj_e {
        e_const.push(bitset_dot(row, 0, d_poly));
        e_coeffs.push(NttPoly5::from_poly(&bitset_poly(row, 0, n)).mul_to_poly(&c1_adj));
    }
    let mut vk_const = Vec::with_capacity(PROJECTION_ROWS);
    let mut vk_coeffs = Vec::with_capacity(PROJECTION_ROWS);
    for row in &proj_vk {
        let mut c = 0u128;
        for (k, vk_row) in vk.rows.iter().enumerate() {
            c = c.wrapping_add(bitset_dot(row, k * n, vk_row));
        }
        vk_const.push(c);
        let per_limb: [Rlwe128Poly; 5] = std::array::from_fn(|d| {
            let r_ntts: Vec<NttPoly5> = (0..VK_ROWS_PER_LIMB)
                .map(|b| NttPoly5::from_poly(&bitset_poly(row, (d * VK_ROWS_PER_LIMB + b) * n, n)))
                .collect();
            let pairs: Vec<(&NttPoly5, &NttPoly5)> =
                r_ntts.iter().zip(&setup.vk_a_adj_ntt).map(|(r, a)| (r, a)).collect();
            ntt_mul_sum(&pairs)
        });
        vk_coeffs.push(per_limb);
    }
    PartialFunctionals {
        e_const,
        e_coeffs,
        vk_const,
        vk_coeffs,
    }
}

fn partial_constraints<S: QsSide>(
    s: &mut S,
    lay: &PartialLayout,
    conv: &[u128; 5],
    f: &PartialFunctionals,
    e_offset: u128,
    vk_offset: u128,
) {
    let n = lay.n;
    let zero = s.constant(0);
    let one = s.constant(1);
    let nbits = PROJECTION_ROWS * (lay.e_width + lay.vk_width) as usize;
    for i in lay.e_bits..(lay.e_bits + nbits) {
        let x = s.wire(i);
        let xm1 = s.sub(&x, &one);
        s.mul_gate(&x, &xm1, &zero);
    }
    // s_tilde[m] = sum_d l_d * s^(d)[m].
    let s_tilde: Vec<S::Val> = (0..n)
        .map(|m| {
            let limbs: Vec<S::Val> = (0..5).map(|d| s.wire(d * n + m)).collect();
            s.dot(&limbs, conv)
        })
        .collect();
    let pow2_e = pow2_coeffs(lay.e_width);
    let e_off = s.constant(e_offset);
    for r in 0..PROJECTION_ROWS {
        // bits - T_e - <R_r, d> + <adj(c1) R_r, s_tilde> == 0.
        let bits_val = s.wire_dot(lay.e_bits + r * lay.e_width as usize, &pow2_e);
        let c = s.constant(f.e_const[r]);
        let lin = s.dot(&s_tilde, &f.e_coeffs[r].0);
        let t = s.sub(&bits_val, &e_off);
        let t = s.sub(&t, &c);
        let z = s.add(&t, &lin);
        s.zero_gate(&z);
    }
    let pow2_vk = pow2_coeffs(lay.vk_width);
    let vk_off = s.constant(vk_offset);
    for r in 0..PROJECTION_ROWS {
        let bits_val = s.wire_dot(lay.vk_bits + r * lay.vk_width as usize, &pow2_vk);
        let c = s.constant(f.vk_const[r]);
        let t = s.sub(&bits_val, &vk_off);
        let mut z = s.sub(&t, &c);
        for d in 0..5 {
            let lin = s.wire_dot(d * n, &f.vk_coeffs[r][d].0);
            z = s.add(&z, &lin);
        }
        s.zero_gate(&z);
    }
}

fn partial_statement_seed(
    setup: &ThresholdSetup,
    batch: &AdmittedBatch,
    custodian_id: usize,
    active_ids: &[usize],
    d_poly: &Rlwe128Poly,
) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    h.update(b"gr128-fba/partial-stmt/v1");
    h.update(&setup.setup_digest);
    h.update(batch.transcript_digest());
    h.update(&(custodian_id as u64).to_le_bytes());
    h.update(&(active_ids.len() as u64).to_le_bytes());
    for &id in active_ids {
        h.update(&(id as u64).to_le_bytes());
    }
    d_poly.absorb(&mut h);
    h
}

/// Custodian `share` computes its smudged partial decryption of an [`AdmittedBatch`] for the
/// sorted active quorum `active_ids` and proves it correct against its committed share key.
pub fn prove_partial_decryption(
    share: &CustodianKeyShare,
    setup: &ThresholdSetup,
    batch: &AdmittedBatch,
    active_ids: &[usize],
    rng: &mut XofRng,
) -> Result<VerifiablePartialDecryption, Error> {
    let params = &setup.params;
    let n = params.ring_degree();
    if active_ids.len() != params.threshold || share.secret_share.len() != n {
        return Err(Error::Share);
    }
    let vk = setup.share_vk(share.custodian_id).ok_or(Error::Share)?;
    let conv = share_conversion_coeffs(share.custodian_id, active_ids)?;
    let c1 = &batch.ciphertext.c1;

    let limbs: Vec<Rlwe128Poly> = (0..5).map(|d| share.limb_poly(d)).collect();
    let mut s_tilde = Rlwe128Poly::zero(n);
    for m in 0..n {
        let mut acc = 0u128;
        for d in 0..5 {
            acc = acc.wrapping_add(limbs[d].0[m].wrapping_mul(conv[d]));
        }
        s_tilde.0[m] = acc;
    }
    let smudge = sample_smudge(n, params.smudge_sigma_bits, rng);
    let mut d_poly = c1.mul_negacyclic(&s_tilde);
    for (slot, &e) in d_poly.0.iter_mut().zip(&smudge) {
        *slot = slot.wrapping_add(e as u128);
    }

    // Recompute the share-key errors e_vk = vk - a_b * s^(d) (centered).
    let vk_a_ntt: Vec<NttPoly5> = setup.vk_a.iter().map(NttPoly5::from_poly).collect();
    let mut e_vk: Vec<i128> = Vec::with_capacity(5 * VK_ROWS_PER_LIMB * n);
    for d in 0..5 {
        for (b, a_b) in vk_a_ntt.iter().enumerate() {
            let pred = limbs[d].mul_with_ntt(a_b);
            let row = &vk.rows[d * VK_ROWS_PER_LIMB + b];
            e_vk.extend(row.0.iter().zip(&pred.0).map(|(&x, &y)| x.wrapping_sub(y) as i128));
        }
    }

    let lay = PartialLayout::new(params);
    let mut w = vec![0u128; lay.total_wires];
    for d in 0..5 {
        w[d * n..(d + 1) * n].copy_from_slice(&limbs[d].0);
    }
    for i in 0..QS_MASK_WIRES {
        w[lay.qs_mask + i] = (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64);
    }
    let vole = vole_commit(lay.total_wires, rng);
    let mut masked: Vec<u128> = w.iter().zip(&vole.u0).map(|(&a, &b)| a.wrapping_sub(b)).collect();

    let mut h = partial_statement_seed(setup, batch, share.custodian_id, active_ids, &d_poly);
    absorb_vole_round1(&mut h, &vole.tree_roots, &vole.mask_shifts, &masked[..lay.round1_end], &[]);
    let seed1: [u8; 32] = *h.finalize().as_bytes();

    let funcs = partial_functionals(setup, c1, &d_poly, vk, &seed1);
    let e_offset = n as u128 * params.smudge_coeff_bound();
    let vk_offset = (2 * 5 * VK_ROWS_PER_LIMB * n) as u128;
    let proj_e = projection_bitsets(&seed1, b"partial-smudge", PROJECTION_ROWS, n);
    let proj_vk = projection_bitsets(&seed1, b"partial-share-vk", PROJECTION_ROWS, 5 * VK_ROWS_PER_LIMB * n);
    for r in 0..PROJECTION_ROWS {
        let y = checked_bitset_sum(&proj_e[r], &smudge).ok_or(Error::Deviation)?;
        let val = window_bits_of(y, e_offset, lay.e_width).ok_or(Error::Deviation)?;
        for b in 0..lay.e_width as usize {
            w[lay.e_bits + r * lay.e_width as usize + b] = (val >> b) & 1;
        }
        let y2 = checked_bitset_sum(&proj_vk[r], &e_vk).ok_or(Error::Deviation)?;
        let val2 = window_bits_of(y2, vk_offset, lay.vk_width).ok_or(Error::Deviation)?;
        for b in 0..lay.vk_width as usize {
            w[lay.vk_bits + r * lay.vk_width as usize + b] = (val2 >> b) & 1;
        }
    }
    for i in lay.round1_end..lay.total_wires {
        masked[i] = w[i].wrapping_sub(vole.u0[i]);
    }
    let mut h2 = blake3::Hasher::new();
    h2.update(b"gr128-fba/partial-round2/v1");
    h2.update(&seed1);
    absorb_u128s(&mut h2, &masked[lay.round1_end..]);
    let seed2: [u8; 32] = *h2.finalize().as_bytes();

    let mut prover = QsProver {
        w: &w,
        v: &vole.v,
        chi: ExtChiStream::new(&seed2),
        a1: GrExt::ZERO,
        a0: GrExt::ZERO,
    };
    partial_constraints(&mut prover, &lay, &conv, &funcs, e_offset, vk_offset);
    let (qs_a1, qs_a0) = qs_prover_finish(&prover, lay.qs_mask);
    let deltas = derive_vole_deltas(&seed2, &qs_a1, &qs_a0);
    let openings = vole
        .trees
        .iter()
        .zip(&deltas)
        .map(|(tree, &j)| tree.open_except(j))
        .collect();

    Ok(VerifiablePartialDecryption {
        custodian_id: share.custodian_id,
        active_set_ids: active_ids.to_vec(),
        d_poly,
        proof: VoleithProof {
            tree_roots: vole.tree_roots,
            masked_witness: masked,
            mask_shifts: vole.mask_shifts,
            linear_tags: Vec::new(),
            qs_a1,
            qs_a0,
            openings,
        },
    })
}

/// Verify a custodian's partial decryption of `batch`. On failure returns re-checkable
/// [`SlashEvidence`] naming the custodian.
pub fn verify_partial_decryption(
    setup: &ThresholdSetup,
    batch: &AdmittedBatch,
    partial: &VerifiablePartialDecryption,
) -> Result<(), SlashEvidence> {
    let evidence = |reason| SlashEvidence {
        custodian_id: partial.custodian_id,
        setup_digest: setup.setup_digest,
        batch_digest: batch.transcript_digest,
        reason,
        partial: partial.clone(),
    };
    let params = &setup.params;
    let n = params.ring_degree();
    let Some(vk) = setup.share_vk(partial.custodian_id) else {
        return Err(evidence(SlashReason::Malformed));
    };
    if partial.active_set_ids.len() != params.threshold || partial.d_poly.degree() != n {
        return Err(evidence(SlashReason::Malformed));
    }
    let Ok(conv) = share_conversion_coeffs(partial.custodian_id, &partial.active_set_ids) else {
        return Err(evidence(SlashReason::Malformed));
    };
    let lay = PartialLayout::new(params);
    let pf = &partial.proof;
    if check_vole_proof_shape(pf, lay.total_wires, 0).is_err() {
        return Err(evidence(SlashReason::Malformed));
    }

    let mut h = partial_statement_seed(setup, batch, partial.custodian_id, &partial.active_set_ids, &partial.d_poly);
    absorb_vole_round1(&mut h, &pf.tree_roots, &pf.mask_shifts, &pf.masked_witness[..lay.round1_end], &[]);
    let seed1: [u8; 32] = *h.finalize().as_bytes();
    let funcs = partial_functionals(setup, &batch.ciphertext.c1, &partial.d_poly, vk, &seed1);
    let mut h2 = blake3::Hasher::new();
    h2.update(b"gr128-fba/partial-round2/v1");
    h2.update(&seed1);
    absorb_u128s(&mut h2, &pf.masked_witness[lay.round1_end..]);
    let seed2: [u8; 32] = *h2.finalize().as_bytes();
    let deltas = derive_vole_deltas(&seed2, &pf.qs_a1, &pf.qs_a0);

    let Ok(q) = vole_reconstruct_q(pf, lay.total_wires, &deltas) else {
        return Err(evidence(SlashReason::ProofRejected));
    };
    let mut verifier = QsVerifier {
        q: &q,
        delta: GrExt::from_delta_indices(&deltas),
        chi: ExtChiStream::new(&seed2),
        acc: GrExt::ZERO,
    };
    let e_offset = n as u128 * params.smudge_coeff_bound();
    let vk_offset = (2 * 5 * VK_ROWS_PER_LIMB * n) as u128;
    partial_constraints(&mut verifier, &lay, &conv, &funcs, e_offset, vk_offset);
    if !qs_verifier_finish(&verifier, lay.qs_mask, &pf.qs_a1, &pf.qs_a0) {
        return Err(evidence(SlashReason::ProofRejected));
    }
    Ok(())
}

/// Decrypted aggregate demand & supply curves (the ONLY plaintext revealed by decryption).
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

/// Verify `t` partial decryptions from the quorum `active_ids` and recover ONLY the aggregate
/// buy/sell curves of `batch`. Every invalid partial is returned as slashable evidence.
pub fn combine_verified_partial_decryptions(
    setup: &ThresholdSetup,
    batch: &AdmittedBatch,
    active_ids: &[usize],
    partials: &[VerifiablePartialDecryption],
) -> Result<AggregateCurves, DecryptionFailure> {
    let params = &setup.params;
    let n = params.ring_degree();
    let num_ticks = params.num_ticks;
    if active_ids.len() != params.threshold
        || partials.len() != params.threshold
        || active_ids.windows(2).any(|w| w[0] >= w[1])
    {
        return Err(DecryptionFailure::Protocol(Error::Share));
    }
    let mut ids: Vec<usize> = partials.iter().map(|p| p.custodian_id).collect();
    ids.sort_unstable();
    if ids != active_ids || partials.iter().any(|p| p.active_set_ids != active_ids) {
        return Err(DecryptionFailure::Protocol(Error::Share));
    }
    let evidence: Vec<SlashEvidence> = partials
        .iter()
        .filter_map(|p| verify_partial_decryption(setup, batch, p).err())
        .collect();
    if !evidence.is_empty() {
        return Err(DecryptionFailure::Slash(evidence));
    }

    let mut noisy = batch.ciphertext.c0.clone();
    for p in partials {
        noisy.add_assign(&p.d_poly);
    }
    let decode = |x: u128| x.wrapping_add(ROUND_HALF) >> DELTA_SHIFT;
    let mut buy_demand = Vec::with_capacity(num_ticks);
    let mut sell_supply = Vec::with_capacity(num_ticks);
    for k in 0..num_ticks {
        let mb = decode(noisy.0[k]);
        let ms = decode(noisy.0[num_ticks + k]);
        if mb >= (1u128 << MSG_BITS) || ms >= (1u128 << MSG_BITS) {
            return Err(DecryptionFailure::Protocol(Error::Deviation));
        }
        buy_demand.push(mb as u64);
        sell_supply.push(ms as u64);
    }
    if (2 * num_ticks..n).any(|k| decode(noisy.0[k]) != 0) {
        return Err(DecryptionFailure::Protocol(Error::Deviation));
    }
    for k in 0..(num_ticks - 1) {
        if buy_demand[k + 1] > buy_demand[k] || sell_supply[k] > sell_supply[k + 1] {
            return Err(DecryptionFailure::Protocol(Error::Deviation));
        }
    }
    Ok(AggregateCurves {
        buy_demand,
        sell_supply,
    })
}


// Section 10: Hybrid Limit-Curve + Constant-Product AMM Clearing & Sqrt-Free `@farkas_cert`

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

    /// Exact integer constant-product feasibility of the net batch trade `(delta1, delta2)`.
    ///
    /// `delta_k > 0`: the batch RECEIVES asset `k` from the pool; `delta_k < 0`: the batch TENDERS
    /// `-delta_k` of asset `k`.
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
            let d1 = BigUint::from(delta1.unsigned_abs());
            let l2 = BigUint::from(delta2.unsigned_abs());
            if l2 >= r2 {
                return false;
            }
            (&d * &r1 + &n * &d1) * (&r2 - &l2) >= rhs
        } else if delta1 >= 0 && delta2 < 0 {
            let l1 = BigUint::from(delta1.unsigned_abs());
            let d2 = BigUint::from(delta2.unsigned_abs());
            if l1 >= r1 {
                return false;
            }
            (&d * &r2 + &n * &d2) * (&r1 - &l1) >= rhs
        } else {
            false
        }
    }

    /// The best feasible trade in which the batch receives exactly `delta1` of Asset 1.
    fn trade_for(&self, delta1: i128) -> Option<(i128, i128)> {
        let delta2 = match delta1 {
            0 => 0,
            1.. => {
                if delta1 >= self.r1 as i128 {
                    return None;
                }
                -(self.min_in2_for_out1(delta1 as u128)? as i128)
            }
            _ => self.out2_for_in1(delta1.unsigned_abs()) as i128,
        };
        self.is_trade_feasible(delta1, delta2).then_some((delta1, delta2))
    }

    /// Canonical Fenchel-conjugate branch of this pool at dual prices `(nu1, nu2)`.
    pub fn conjugate_branch(&self, nu1: &BigUint, nu2: &BigUint) -> PoolArbDirection {
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        if &n * nu2 * &r2 > &d * nu1 * &r1 {
            PoolArbDirection::Dir12
        } else if &n * nu1 * &r1 > &d * nu2 * &r2 {
            PoolArbDirection::Dir21
        } else {
            PoolArbDirection::Deadzone
        }
    }

    /// Optimal integer trade at dual price `(nu1, nu2)` maximizing `nu1*delta1 + nu2*delta2`.
    pub fn optimal_trade_at(&self, nu1: u128, nu2: u128) -> (i128, i128) {
        let r1 = BigUint::from(self.r1);
        let r2 = BigUint::from(self.r2);
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let b_nu1 = BigUint::from(nu1);
        let b_nu2 = BigUint::from(nu2);
        match self.conjugate_branch(&b_nu1, &b_nu2) {
            PoolArbDirection::Dir12 => {
                // Continuous optimum d1 = (sqrt(n*d*nu2*R1*R2 / nu1) - d*R1) / n.
                let root = ((&n * &d * &b_nu2 * &r1 * &r2) / &b_nu1).sqrt();
                let base = &d * &r1;
                if root <= base {
                    return (0, 0);
                }
                let d1_est = ((&root - &base) / &n).to_u128().unwrap_or(0);
                self.best_integer_dir12(nu1, nu2, d1_est)
            }
            PoolArbDirection::Dir21 => {
                let root = ((&n * &d * &b_nu1 * &r1 * &r2) / &b_nu2).sqrt();
                let base = &d * &r2;
                if root <= base {
                    return (0, 0);
                }
                let d2_est = ((&root - &base) / &n).to_u128().unwrap_or(0);
                self.best_integer_dir21(nu1, nu2, d2_est)
            }
            PoolArbDirection::Deadzone => (0, 0),
        }
    }

    /// Exact max integer asset-2 output `l2` for tendering `d1` of asset 1.
    pub fn out2_for_in1(&self, d1: u128) -> u128 {
        if d1 == 0 {
            return 0;
        }
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let bd1 = BigUint::from(d1);
        let num = &n * BigUint::from(self.r2) * &bd1;
        let den = &d * BigUint::from(self.r1) + &n * &bd1;
        (num / den).to_u128().unwrap_or(0)
    }

    /// Exact max integer asset-1 output `l1` for tendering `d2` of asset 2.
    pub fn out1_for_in2(&self, d2: u128) -> u128 {
        if d2 == 0 {
            return 0;
        }
        let n = BigUint::from(self.fee_num);
        let d = BigUint::from(self.fee_den);
        let bd2 = BigUint::from(d2);
        let num = &n * BigUint::from(self.r1) * &bd2;
        let den = &d * BigUint::from(self.r2) + &n * &bd2;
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
        let bl1 = BigUint::from(l1);
        let num = &d * BigUint::from(self.r2) * &bl1;
        let den = &n * (&r1 - &bl1);
        num.div_ceil(&den).to_u128()
    }

    fn best_integer_dir12(&self, nu1: u128, nu2: u128, d1_center: u128) -> (i128, i128) {
        let mut best_val = BigInt::zero();
        let mut best_trade = (0i128, 0i128);
        for d1 in d1_center.saturating_sub(2)..=d1_center.saturating_add(2) {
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
        for d2 in d2_center.saturating_sub(2)..=d2_center.saturating_add(2) {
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

/// Fenchel-conjugate branch of a constant-product pool at dual prices `nu`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolArbDirection {
    /// Pool buys Asset 1 / sells Asset 2 (`n_i * nu2 * R2 > d_i * nu1 * R1`).
    Dir12,
    /// Pool sells Asset 1 / buys Asset 2 (`n_i * nu1 * R1 > d_i * nu2 * R2`).
    Dir21,
    /// No-trade band (`n_i * nu2 * R2 <= d_i * nu1 * R1` and `n_i * nu1 * R1 <= d_i * nu2 * R2`).
    Deadzone,
}

/// Per-pool sqrt-free integer Fenchel dual witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolFarkasWitness {
    pub direction: PoolArbDirection,
    /// Exact floor witness `s_i` with `n_i * s_i^2 <= d_i*nu1*nu2*R1*R2 < n_i * (s_i + 1)^2`
    /// (`0` for `Deadzone`).
    pub sqrt_floor_s: BigUint,
    /// Primal Asset-1 trade `Delta_{i, 1}` executed against pool `i`.
    pub trade_delta1: i128,
    /// Primal Asset-2 trade `Delta_{i, 2}` executed against pool `i`.
    pub trade_delta2: i128,
}

/// Sqrt-free integer Fenchel dual optimality certificate (`@farkas_cert`) at the settlement dual
/// price `nu = (nu1, nu2)`: certifies global optimality within the protocol-fixed gap
/// [`MAX_FARKAS_GAP_QUOTE_UNITS`] and per-order complementary slackness at `nu`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerFarkasCert {
    /// Settlement dual price for Asset 1 (`nu1 > 0`).
    pub nu1: u128,
    /// Dual price for Asset 2 (`nu2 = alpha * grid.scale > 0`).
    pub nu2: u128,
    pub pool_witnesses: Vec<PoolFarkasWitness>,
    /// Per-tick primal buy fills `x_buy[k] in [0, bucket_buy(k)]`.
    pub buy_fills: Vec<u64>,
    /// Per-tick primal sell fills `x_sell[k] in [0, bucket_sell(k)]`.
    pub sell_fills: Vec<u64>,
    /// Common integer denominator `D_lcm = lcm_i(fee_num_i)`.
    pub common_denom: BigUint,
    /// `D_lcm * U(Psi)`.
    pub primal_utility_scaled: BigInt,
    /// `D_lcm * g_hat(nu, s)` (integer upper bound on the Fenchel dual).
    pub dual_upper_scaled: BigInt,
    /// Asset-2 budget surplus `nu1 * sum Delta1 + nu2 * sum Delta2 >= 0` of uniform-price
    /// settlement against the pools (in `nu2`-scaled units).
    pub asset2_surplus_scaled: BigInt,
}

/// `alpha * price_k` as a big integer (no `u128` overflow for any certificate-chosen `alpha`).
fn scaled_price(alpha: &BigUint, price: u64) -> BigInt {
    BigInt::from(alpha * BigUint::from(price))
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
    let alpha = BigUint::from(nu2 / (grid.scale as u128));
    let mut common_denom = BigUint::from(1u64);
    for pool in pools {
        pool.validate()?;
        common_denom = common_denom.lcm(&BigUint::from(pool.fee_num));
    }
    let b_nu1 = BigInt::from(nu1);
    let mut book_dual = BigInt::zero();
    for k in 0..grid.prices.len() {
        let pk = scaled_price(&alpha, grid.prices[k]);
        if pk > b_nu1 {
            book_dual += (&pk - &b_nu1) * BigInt::from(curves.buy_bucket(k));
        }
        if b_nu1 > pk {
            book_dual += (&b_nu1 - &pk) * BigInt::from(curves.sell_bucket(k));
        }
    }
    let mut dual_upper_scaled = book_dual * BigInt::from(common_denom.clone());
    let u_nu1 = BigUint::from(nu1);
    let u_nu2 = BigUint::from(nu2);
    let mut witnesses = Vec::with_capacity(pools.len());
    for (pool, &(d1, d2)) in pools.iter().zip(pool_trades) {
        let direction = pool.conjugate_branch(&u_nu1, &u_nu2);
        let (s, arb) = pool_arb_hat(pool, &u_nu1, &u_nu2, direction, None);
        dual_upper_scaled += arb * BigInt::from(&common_denom / BigUint::from(pool.fee_num));
        witnesses.push(PoolFarkasWitness {
            direction,
            sqrt_floor_s: s,
            trade_delta1: d1,
            trade_delta2: d2,
        });
    }
    Ok((common_denom, dual_upper_scaled, witnesses))
}

/// Exact floor witness and `n_i * arb_hat_i(nu, s)` for the given branch. With `claimed = Some(s)`
/// the caller's witness is used instead of recomputing the floor.
fn pool_arb_hat(
    pool: &AmmPool,
    nu1: &BigUint,
    nu2: &BigUint,
    direction: PoolArbDirection,
    claimed: Option<&BigUint>,
) -> (BigUint, BigInt) {
    let r1 = BigUint::from(pool.r1);
    let r2 = BigUint::from(pool.r2);
    let n = BigUint::from(pool.fee_num);
    let d = BigUint::from(pool.fee_den);
    let s = match (direction, claimed) {
        (PoolArbDirection::Deadzone, _) => BigUint::zero(),
        (_, Some(s)) => s.clone(),
        (_, None) => ((&d * nu1 * nu2 * &r1 * &r2) / &n).sqrt(),
    };
    let arb = match direction {
        PoolArbDirection::Dir12 => {
            BigInt::from(&n * nu2 * &r2 + &d * nu1 * &r1) - BigInt::from(2u64) * BigInt::from(&n * &s)
        }
        PoolArbDirection::Dir21 => {
            BigInt::from(&n * nu1 * &r1 + &d * nu2 * &r2) - BigInt::from(2u64) * BigInt::from(&n * &s)
        }
        PoolArbDirection::Deadzone => BigInt::zero(),
    };
    (s, arb)
}

/// Construct the `@farkas_cert` for a clearing allocation at the settlement price `nu1`.
pub fn prove_farkas_cert(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
    nu1: u128,
    buy_fills: &[u64],
    sell_fills: &[u64],
    pool_trades: &[(i128, i128)],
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
    let (common_denom, dual_upper_scaled, pool_witnesses) =
        eval_dual_and_witnesses(grid, curves, pools, nu1, nu2, pool_trades)?;
    let mut primal = BigInt::zero();
    for k in 0..b {
        primal += BigInt::from(grid.prices[k]) * BigInt::from(buy_fills[k]);
        primal -= BigInt::from(grid.prices[k]) * BigInt::from(sell_fills[k]);
    }
    let mut sum_d1 = BigInt::zero();
    let mut sum_d2 = BigInt::zero();
    for &(d1, d2) in pool_trades {
        primal += BigInt::from(nu2) * BigInt::from(d2);
        sum_d1 += BigInt::from(d1);
        sum_d2 += BigInt::from(d2);
    }
    let cert = IntegerFarkasCert {
        nu1,
        nu2,
        pool_witnesses,
        buy_fills: buy_fills.to_vec(),
        sell_fills: sell_fills.to_vec(),
        primal_utility_scaled: primal * BigInt::from(common_denom.clone()),
        common_denom,
        dual_upper_scaled,
        asset2_surplus_scaled: BigInt::from(nu1) * sum_d1 + BigInt::from(nu2) * sum_d2,
    };
    verify_farkas_cert(grid, curves, pools, &cert)?;
    Ok(cert)
}

/// **Per-order complementary slackness at the settlement price `nu`.**
///
/// Every bucket strictly in the money (`alpha * p_k > nu1` for buyers, `< nu1` for sellers) is
/// filled completely, every bucket strictly out of the money is filled zero, and only the bucket
/// priced exactly at `nu1` may be rationed, on one side: if its buyers and its sellers were both
/// left short, a unit of each would still cross. Those units carry no surplus, so the optimality
/// gap does not see them.
/// Together with the uniform price this pins each user's surplus `(p_k - nu1) * amount` at its
/// maximum, so a solver-inserted order cannot divert any user's surplus to itself.
pub fn verify_per_order_complementary_slackness(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    nu1: u128,
    nu2: u128,
    buy_fills: &[u64],
    sell_fills: &[u64],
) -> Result<(), Error> {
    let b = grid.prices.len();
    if grid.scale == 0
        || curves.buy_demand.len() != b
        || curves.sell_supply.len() != b
        || buy_fills.len() != b
        || sell_fills.len() != b
    {
        return Err(Error::Shape);
    }
    if nu1 == 0 || nu2 == 0 || nu2 % (grid.scale as u128) != 0 {
        return Err(Error::Certificate);
    }
    let alpha = BigUint::from(nu2 / (grid.scale as u128));
    let b_nu1 = BigInt::from(nu1);
    for k in 0..b {
        let (bb, sb) = (curves.buy_bucket(k), curves.sell_bucket(k));
        let (xb, xs) = (buy_fills[k], sell_fills[k]);
        if xb > bb || xs > sb {
            return Err(Error::Certificate);
        }
        let pk = scaled_price(&alpha, grid.prices[k]);
        let ok = match pk.cmp(&b_nu1) {
            std::cmp::Ordering::Greater => xb == bb && xs == 0,
            std::cmp::Ordering::Less => xs == sb && xb == 0,
            std::cmp::Ordering::Equal => xb == bb || xs == sb,
        };
        if !ok {
            return Err(Error::Certificate);
        }
    }
    Ok(())
}

/// Protocol-fixed maximum scaled gap `D_lcm * nu2 * MAX_FARKAS_GAP_QUOTE_UNITS * (1 + #pools)`.
fn max_farkas_gap_scaled(common_denom: &BigUint, nu2: u128, num_pools: usize) -> BigInt {
    BigInt::from(
        common_denom
            * BigUint::from(nu2)
            * BigUint::from(MAX_FARKAS_GAP_QUOTE_UNITS)
            * BigUint::from(1 + num_pools as u64),
    )
}

/// **Sqrt-free integer `@farkas_cert` verifier** (no floats, no `sqrt`, no unchecked overflow).
///
/// Checks: positive `nu` with `grid.scale | nu2`; per-order complementary slackness and fill
/// bounds; exact integer constant-product feasibility of every pool trade; Asset-1 conservation
/// `sum x_buy - sum x_sell == sum Delta1`; Asset-2 budget `nu1 * sum Delta1 + nu2 * sum Delta2
/// >= 0`; the canonical conjugate branch of each pool with an exact floor witness
/// `n s^2 <= d nu1 nu2 R1 R2 < n (s+1)^2` (or the two deadzone inequalities); exact
/// recomputation of primal and dual; and `0 <= dual - primal <= ` the protocol-fixed bound.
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
    verify_per_order_complementary_slackness(
        grid,
        curves,
        cert.nu1,
        cert.nu2,
        &cert.buy_fills,
        &cert.sell_fills,
    )?;
    let alpha = BigUint::from(cert.nu2 / (grid.scale as u128));
    let b_nu1 = BigInt::from(cert.nu1);
    let b_nu2 = BigInt::from(cert.nu2);
    let u_nu1 = BigUint::from(cert.nu1);
    let u_nu2 = BigUint::from(cert.nu2);

    let mut net_book_asset1 = BigInt::zero();
    let mut primal_unscaled = BigInt::zero();
    let mut book_dual = BigInt::zero();
    for k in 0..b {
        let (xb, xs) = (BigInt::from(cert.buy_fills[k]), BigInt::from(cert.sell_fills[k]));
        net_book_asset1 += &xb - &xs;
        let pk = scaled_price(&alpha, grid.prices[k]);
        primal_unscaled += &pk * (&xb - &xs);
        if pk > b_nu1 {
            book_dual += (&pk - &b_nu1) * BigInt::from(curves.buy_bucket(k));
        }
        if b_nu1 > pk {
            book_dual += (&b_nu1 - &pk) * BigInt::from(curves.sell_bucket(k));
        }
    }

    let mut common_denom = BigUint::from(1u64);
    for pool in pools {
        pool.validate()?;
        common_denom = common_denom.lcm(&BigUint::from(pool.fee_num));
    }
    if cert.common_denom != common_denom {
        return Err(Error::Certificate);
    }
    let mut dual_upper_scaled = book_dual * BigInt::from(common_denom.clone());
    let mut sum_d1 = BigInt::zero();
    let mut sum_d2 = BigInt::zero();
    for (pool, wit) in pools.iter().zip(&cert.pool_witnesses) {
        if !pool.is_trade_feasible(wit.trade_delta1, wit.trade_delta2) {
            return Err(Error::Certificate);
        }
        sum_d1 += BigInt::from(wit.trade_delta1);
        sum_d2 += BigInt::from(wit.trade_delta2);
        if wit.direction != pool.conjugate_branch(&u_nu1, &u_nu2) {
            return Err(Error::Certificate);
        }
        let n = BigUint::from(pool.fee_num);
        match wit.direction {
            PoolArbDirection::Dir12 | PoolArbDirection::Dir21 => {
                let rad = BigUint::from(pool.fee_den)
                    * &u_nu1
                    * &u_nu2
                    * BigUint::from(pool.r1)
                    * BigUint::from(pool.r2);
                let s = &wit.sqrt_floor_s;
                let s1 = s + BigUint::from(1u64);
                if &n * s * s > rad || &n * &s1 * &s1 <= rad {
                    return Err(Error::Certificate);
                }
            }
            PoolArbDirection::Deadzone => {
                if !wit.sqrt_floor_s.is_zero() {
                    return Err(Error::Certificate);
                }
            }
        }
        let (_, arb) = pool_arb_hat(pool, &u_nu1, &u_nu2, wit.direction, Some(&wit.sqrt_floor_s));
        dual_upper_scaled += arb * BigInt::from(&common_denom / &n);
    }
    primal_unscaled += &b_nu2 * &sum_d2;
    if net_book_asset1 != sum_d1 {
        return Err(Error::Certificate);
    }
    let asset2 = &b_nu1 * &sum_d1 + &b_nu2 * &sum_d2;
    if asset2 < BigInt::zero() || asset2 != cert.asset2_surplus_scaled {
        return Err(Error::Certificate);
    }
    let primal_utility_scaled = primal_unscaled * BigInt::from(common_denom.clone());
    if cert.primal_utility_scaled != primal_utility_scaled
        || cert.dual_upper_scaled != dual_upper_scaled
        || dual_upper_scaled < primal_utility_scaled
    {
        return Err(Error::Certificate);
    }
    let gap = dual_upper_scaled - primal_utility_scaled;
    if gap > max_farkas_gap_scaled(&common_denom, cert.nu2, pools.len()) {
        return Err(Error::Certificate);
    }
    Ok(())
}

/// Where the uniform settlement price landed on the grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClearingPoint {
    /// `nu1 == p_k`: the bucket at tick `k` is the only one that may be rationed.
    AtTick(usize),
    /// `p_below < nu1 < p_{below + 1}` (spread bridged by AMM pools): every limit bucket is
    /// either strictly in or strictly out of the money, so none is rationed.
    BetweenTicks { below: usize },
}

/// Public clearing outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchClearingResult {
    /// Decrypted aggregate curves (the only plaintext revealed by threshold decryption).
    pub aggregate_curves: AggregateCurves,
    /// Uniform settlement dual price `nu1` (in `grid.scale` units).
    pub clearing_nu1: u128,
    pub clearing_point: ClearingPoint,
    /// Total cleared Asset-1 volume across limit buyers + AMM pools.
    pub cleared_volume: u64,
    /// Executed integer AMM pool trades `(delta1, delta2)`.
    pub pool_trades: Vec<(i128, i128)>,
    /// Verified `@farkas_cert` (including per-order complementary slackness).
    pub farkas_cert: IntegerFarkasCert,
}

/// An order's trade in units of Asset 1, `credited <= charged <= credited + 1`. A buyer receives
/// `credited` and pays for `charged`; a seller delivers `charged` and is paid for `credited`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OrderFill {
    pub credited: u64,
    pub charged: u64,
}

impl BatchClearingResult {
    /// What the order trades, computed from the order and the public result: its pro-rata share of
    /// the certificate's fill of its own limit bucket, rounded against the order on both legs.
    /// Buckets in the money are filled completely by complementary slackness (so every in-the-money
    /// order fills 100%, including at a between-tick price), out-of-the-money buckets are filled
    /// zero, and only the bucket at `nu1` is rationed.
    ///
    /// The other orders of the bucket are private, so the units that rounding leaves over cannot be
    /// dealt out among them. Summed over all orders, sellers deliver at least the certified amount and
    /// are paid for at most it, and buyers receive at most the certified amount and pay for at least
    /// it: the venue is never short of either asset, by less than a unit an order. Whoever holds all
    /// the orders deals every unit with [`Self::allocate_slot_priority_fills`].
    pub fn order_fill(&self, side: OrderSide) -> OrderFill {
        let pro_rata = |amount: u64, fill: u64, bucket: u64| -> OrderFill {
            if bucket == 0 {
                return OrderFill::default();
            }
            let share = amount as u128 * fill as u128;
            let bounded = |x: u128| x.min(amount as u128) as u64;
            OrderFill {
                credited: bounded(share / bucket as u128),
                charged: bounded(share.div_ceil(bucket as u128)),
            }
        };
        let curves = &self.aggregate_curves;
        let cert = &self.farkas_cert;
        match side {
            OrderSide::Empty => OrderFill::default(),
            OrderSide::Buy { max_tick, amount } => {
                let t = usize::from(max_tick);
                if t >= cert.buy_fills.len() {
                    return OrderFill::default();
                }
                pro_rata(amount, cert.buy_fills[t], curves.buy_bucket(t))
            }
            OrderSide::Sell { min_tick, amount } => {
                let t = usize::from(min_tick);
                if t >= cert.sell_fills.len() {
                    return OrderFill::default();
                }
                pro_rata(amount, cert.sell_fills[t], curves.sell_bucket(t))
            }
        }
    }

    /// The units each order trades when all orders of the batch are at hand, in slot order: every
    /// certified unit is dealt, the bucket at the price serving each side in slot order
    /// ([`allocate_bucket_side_aware`]). [`Error::Admission`] unless the orders add up to the
    /// aggregate curves.
    pub fn allocate_slot_priority_fills(&self, orders: &[OrderSide]) -> Result<Vec<u64>, Error> {
        let curves = &self.aggregate_curves;
        let cert = &self.farkas_cert;
        let ticks = curves.buy_demand.len();
        if [curves.sell_supply.len(), cert.buy_fills.len(), cert.sell_fills.len()] != [ticks; 3] {
            return Err(Error::Shape);
        }
        // Per tick, the slots of its orders and their `(sell, amount)`.
        let mut buckets = vec![(vec![], vec![]); ticks];
        for (slot, order) in orders.iter().enumerate() {
            let (tick, sell, amount) = match *order {
                OrderSide::Empty => continue,
                OrderSide::Buy { max_tick, amount } => (max_tick, false, amount),
                OrderSide::Sell { min_tick, amount } => (min_tick, true, amount),
            };
            let (slots, bucket) = buckets.get_mut(usize::from(tick)).ok_or(Error::Admission)?;
            slots.push(slot);
            bucket.push((sell, amount));
        }
        let mut fills = vec![0; orders.len()];
        for (t, (slots, bucket)) in buckets.iter().enumerate() {
            let side = |sell: bool| -> u128 {
                bucket.iter().filter(|o| o.0 == sell).map(|o| u128::from(o.1)).sum()
            };
            if side(false) != u128::from(curves.buy_bucket(t)) || side(true) != u128::from(curves.sell_bucket(t)) {
                return Err(Error::Admission);
            }
            let traded = allocate_bucket_side_aware(bucket, cert.buy_fills[t], cert.sell_fills[t])?;
            for (&slot, traded) in slots.iter().zip(traded) {
                fills[slot] = traded;
            }
        }
        Ok(fills)
    }
}

/// Clear aggregate monotone buy/sell curves together with constant-product AMM pools at the
/// uniform settlement price, returning exact integer fills, pool trades, and a verified
/// [`IntegerFarkasCert`].
pub fn clear_hybrid_batch(
    grid: &PriceGrid,
    curves: &AggregateCurves,
    pools: &[AmmPool],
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

    // Excess demand is non-increasing in nu1; binary search the smallest nu1 in [p_0, p_{B-1}]
    // whose strict excess (buyers above minus sellers at-or-below minus AMM supply) is <= 0.
    let excess_lo = |nu1: u128| -> i128 {
        let mut buy_strict: i128 = 0;
        let mut sell_incl: i128 = 0;
        for k in 0..b {
            let pk = grid.prices[k] as u128;
            if pk > nu1 {
                buy_strict += curves.buy_bucket(k) as i128;
            }
            if pk <= nu1 {
                sell_incl += curves.sell_bucket(k) as i128;
            }
        }
        let amm_supply: i128 = pools.iter().map(|p| p.optimal_trade_at(nu1, nu2).0).sum();
        buy_strict - sell_incl - amm_supply
    };
    let mut lo = grid.prices[0] as u128;
    let mut hi = grid.prices[b - 1] as u128;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if excess_lo(mid) <= 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let nu1_star = lo;
    let mut pool_trades: Vec<(i128, i128)> =
        pools.iter().map(|p| p.optimal_trade_at(nu1_star, nu2)).collect();

    let mut buy_fills = vec![0u64; b];
    let mut sell_fills = vec![0u64; b];
    let mut buy_strict_sum: i128 = 0;
    let mut sell_strict_sum: i128 = 0;
    let mut exact_tick: Option<usize> = None;
    for k in 0..b {
        let pk = grid.prices[k] as u128;
        if pk > nu1_star {
            buy_fills[k] = curves.buy_bucket(k);
            buy_strict_sum += buy_fills[k] as i128;
        } else if pk < nu1_star {
            sell_fills[k] = curves.sell_bucket(k);
            sell_strict_sum += sell_fills[k] as i128;
        } else {
            exact_tick = Some(k);
        }
    }

    let clearing_point = if let Some(k_star) = exact_tick {
        let amm_supply: i128 = pool_trades.iter().map(|&(d1, _)| d1).sum();
        let marg_buy_cap = curves.buy_bucket(k_star) as i128;
        let marg_sell_cap = curves.sell_bucket(k_star) as i128;
        // (buy_strict + x_b) - (sell_strict + x_s) == amm_supply; maximize x_b + x_s.
        let target_diff = amm_supply + sell_strict_sum - buy_strict_sum;
        let clamped_diff = target_diff.clamp(-marg_sell_cap, marg_buy_cap);
        let amm_adj = clamped_diff - target_diff;
        if amm_adj != 0 {
            adjust_pool_trades_exact(pools, &mut pool_trades, amm_adj, nu1_star, nu2)?;
        }
        let (xb, xs) = if clamped_diff >= 0 {
            let t = (marg_buy_cap - clamped_diff).min(marg_sell_cap);
            (clamped_diff + t, t)
        } else {
            let need_s = -clamped_diff;
            let t = marg_buy_cap.min(marg_sell_cap - need_s);
            (t, need_s + t)
        };
        buy_fills[k_star] = xb as u64;
        sell_fills[k_star] = xs as u64;
        ClearingPoint::AtTick(k_star)
    } else {
        // Spread bridged solely by AMM pools: net limit demand must equal AMM supply exactly.
        let amm_supply: i128 = pool_trades.iter().map(|&(d1, _)| d1).sum();
        let amm_adj = (buy_strict_sum - sell_strict_sum) - amm_supply;
        if amm_adj != 0 {
            adjust_pool_trades_exact(pools, &mut pool_trades, amm_adj, nu1_star, nu2)?;
        }
        let below = grid
            .prices
            .iter()
            .rposition(|&p| (p as u128) < nu1_star)
            .ok_or(Error::Certificate)?;
        ClearingPoint::BetweenTicks { below }
    };

    let total_buy_filled: u64 = buy_fills.iter().sum();
    let total_amm_in1: u64 = pool_trades
        .iter()
        .map(|&(d1, _)| if d1 < 0 { d1.unsigned_abs() as u64 } else { 0 })
        .sum();
    let farkas_cert = prove_farkas_cert(
        grid,
        curves,
        pools,
        nu1_star,
        &buy_fills,
        &sell_fills,
        &pool_trades,
    )?;
    Ok(BatchClearingResult {
        aggregate_curves: curves.clone(),
        clearing_nu1: nu1_star,
        clearing_point,
        cleared_volume: total_buy_filled + total_amm_in1,
        pool_trades,
        farkas_cert,
    })
}

/// Add `remaining` units of Asset 1 to the pools' trades, each pool staying on its constant-product
/// curve. The clearing price is the least one with no excess demand, so the pools' optimal trades at
/// the price one unit lower bracket the units to add: every pool moves toward that trade and no
/// further. What a price at the end of the grid leaves over goes to one pool that can take it, and
/// the certificate's gap bound decides whether that is close enough.
fn adjust_pool_trades_exact(
    pools: &[AmmPool],
    trades: &mut [(i128, i128)],
    mut remaining: i128,
    nu1: u128,
    nu2: u128,
) -> Result<(), Error> {
    if nu1 > 1 {
        for (pool, trade) in pools.iter().zip(trades.iter_mut()) {
            let room = pool.optimal_trade_at(nu1 - 1, nu2).0 - trade.0;
            let step = if remaining < 0 { room.clamp(remaining, 0) } else { room.clamp(0, remaining) };
            if step != 0
                && let Some(moved) = pool.trade_for(trade.0 + step)
            {
                *trade = moved;
                remaining -= step;
            }
        }
    }
    for (pool, trade) in pools.iter().zip(trades.iter_mut()) {
        if remaining == 0 {
            break;
        }
        if let Some(moved) = pool.trade_for(trade.0 + remaining) {
            *trade = moved;
            remaining = 0;
        }
    }
    if remaining == 0 { Ok(()) } else { Err(Error::Certificate) }
}

// Section 11: End-to-End `Rlwe128FlowPool` (Admit -> Seal -> Verified Decrypt -> Clear -> Cert)

/// Stateful 1-step dark batch flow pool for one venue.
///
/// 1. `submit_order` checks the order's venue/epoch binding and venue-unique nullifier, verifies
///    its proof, and homomorphically accumulates it.
/// 2. `seal_admitted_batch` (at least `min_batch_size` orders) yields the [`AdmittedBatch`] the
///    custodians decrypt, marks its nullifiers spent and advances the epoch.
/// 3. `clear_batch` verifies all `t` partial decryptions (slashing evidence on failure), decodes
///    ONLY the aggregate curves, clears against limit curves + AMM pools and emits a verified
///    `@farkas_cert`.
#[derive(Clone, Debug)]
pub struct Rlwe128FlowPool {
    pub setup: ThresholdSetup,
    pub venue_id: [u8; 32],
    pub price_grid: PriceGrid,
    pub amm_pools: Vec<AmmPool>,
    batch_epoch: u64,
    spent_nullifiers: HashSet<[u8; 32]>,
    pending_sum: Rlwe128Ciphertext,
    pending: Vec<AdmittedEntry>,
}

impl Rlwe128FlowPool {
    pub fn new(
        setup: ThresholdSetup,
        venue_id: [u8; 32],
        price_grid: PriceGrid,
        amm_pools: Vec<AmmPool>,
    ) -> Result<Self, Error> {
        setup.params.validate()?;
        price_grid.validate()?;
        if price_grid.prices.len() != setup.params.num_ticks {
            return Err(Error::Shape);
        }
        for pool in &amm_pools {
            pool.validate()?;
        }
        let n = setup.params.ring_degree();
        Ok(Self {
            setup,
            venue_id,
            price_grid,
            amm_pools,
            batch_epoch: 0,
            spent_nullifiers: HashSet::new(),
            pending_sum: Rlwe128Ciphertext::zero(n),
            pending: Vec::new(),
        })
    }

    /// Epoch that newly submitted orders must be bound to.
    pub fn batch_epoch(&self) -> u64 {
        self.batch_epoch
    }

    pub fn admitted_count(&self) -> usize {
        self.pending.len()
    }

    /// Nullifiers spent by sealed batches of this venue.
    pub fn spent_nullifiers(&self) -> &HashSet<[u8; 32]> {
        &self.spent_nullifiers
    }

    /// Admit an encrypted order into the current epoch.
    pub fn submit_order(&mut self, order: &EncryptedOrder) -> Result<(), Error> {
        if self.pending.len() >= self.setup.params.max_batch_orders {
            return Err(Error::Admission);
        }
        if order.binding.venue_id != self.venue_id || order.binding.batch_epoch != self.batch_epoch {
            return Err(Error::Admission);
        }
        let nf = order.binding.order_nullifier;
        if self.spent_nullifiers.contains(&nf) || self.pending.iter().any(|e| e.order_nullifier == nf) {
            return Err(Error::Admission);
        }
        verify_order_well_formedness(&self.setup.pk, &self.setup.params, order)?;
        self.pending_sum.add_assign(&order.ciphertext);
        self.pending.push(AdmittedEntry {
            order_nullifier: nf,
            burned_note_cm: order.binding.burned_note_cm,
            ciphertext_digest: order.ciphertext.digest(),
        });
        Ok(())
    }

    /// Seal the current epoch's admitted orders into an [`AdmittedBatch`].
    pub fn seal_admitted_batch(&mut self) -> Result<AdmittedBatch, Error> {
        if self.pending.len() < self.setup.params.min_batch_size {
            return Err(Error::Admission);
        }
        let n = self.setup.params.ring_degree();
        let entries = std::mem::take(&mut self.pending);
        let sum = std::mem::replace(&mut self.pending_sum, Rlwe128Ciphertext::zero(n));
        let batch = AdmittedBatch::finalize(&self.setup, self.venue_id, self.batch_epoch, entries, sum)?;
        for e in &batch.entries {
            self.spent_nullifiers.insert(e.order_nullifier);
        }
        self.batch_epoch += 1;
        Ok(batch)
    }

    /// Verify the quorum's partial decryptions of `batch`, decode the aggregate curves, and clear.
    pub fn clear_batch(
        &self,
        batch: &AdmittedBatch,
        active_ids: &[usize],
        partials: &[VerifiablePartialDecryption],
    ) -> Result<BatchClearingResult, DecryptionFailure> {
        if batch.venue_id != self.venue_id {
            return Err(DecryptionFailure::Protocol(Error::Admission));
        }
        let curves = combine_verified_partial_decryptions(&self.setup, batch, active_ids, partials)?;
        clear_hybrid_batch(&self.price_grid, &curves, &self.amm_pools)
            .map_err(DecryptionFailure::Protocol)
    }
}


// Section 12: Unit & Adversarial Tests

#[cfg(test)]
mod tests {
    use super::*;

    fn test_rng(seed: u64) -> XofRng {
        let mut s = [0u8; 32];
        s[..8].copy_from_slice(&seed.to_le_bytes());
        XofRng::from_seed(s)
    }

    /// Fast unit-test parameters (INSECURE `n = 1024` profile).
    fn fast_params(threshold: usize, num_custodians: usize) -> Rlwe128Params {
        Rlwe128Params::with_profile(RlweProfile::InsecureUnitTestN1024, threshold, num_custodians)
            .unwrap()
    }

    fn binding(venue_id: [u8; 32], batch_epoch: u64, i: u64) -> OrderBinding {
        let tag = |label: &[u8]| -> [u8; 32] {
            let mut h = blake3::Hasher::new();
            h.update(label);
            h.update(&i.to_le_bytes());
            *h.finalize().as_bytes()
        };
        OrderBinding {
            venue_id,
            batch_epoch,
            order_nullifier: tag(b"test-nullifier"),
            burned_note_cm: tag(b"test-note-cm"),
        }
    }

    /// Schoolbook negacyclic multiplication in `Z_{2^128}[X] / (X^n + 1)`.
    fn poly_mul_negacyclic_schoolbook(a: &Rlwe128Poly, b: &Rlwe128Poly) -> Rlwe128Poly {
        let n = a.degree();
        let mut out = vec![0u128; n];
        for i in 0..n {
            let ai = a.0[i];
            if ai == 0 {
                continue;
            }
            for j in 0..n {
                let prod = ai.wrapping_mul(b.0[j]);
                let k = i + j;
                if k < n {
                    out[k] = out[k].wrapping_add(prod);
                } else {
                    out[k - n] = out[k - n].wrapping_sub(prod);
                }
            }
        }
        Rlwe128Poly(out)
    }

    fn dot_mod(a: &Rlwe128Poly, b: &Rlwe128Poly) -> u128 {
        a.0.iter().zip(&b.0).fold(0u128, |acc, (&x, &y)| acc.wrapping_add(x.wrapping_mul(y)))
    }

    fn random_ext(rng: &mut XofRng) -> GrExt {
        let mut bytes = vec![0u8; EXT_BYTES];
        rng.fill(&mut bytes);
        GrExt::from_bytes(&bytes)
    }

    fn all_partials(
        setup: &ThresholdSetup,
        shares: &[CustodianKeyShare],
        batch: &AdmittedBatch,
        active_ids: &[usize],
        rng: &mut XofRng,
    ) -> Vec<VerifiablePartialDecryption> {
        active_ids
            .iter()
            .map(|&id| prove_partial_decryption(&shares[id - 1], setup, batch, active_ids, rng).unwrap())
            .collect()
    }

    /// Plaintext aggregate curves of a list of orders.
    fn curves_of(orders: &[OrderSide], num_ticks: usize) -> AggregateCurves {
        let mut buy_demand = vec![0u64; num_ticks];
        let mut sell_supply = vec![0u64; num_ticks];
        for side in orders {
            match *side {
                OrderSide::Buy { max_tick, amount } => {
                    for k in 0..=usize::from(max_tick) {
                        buy_demand[k] += amount;
                    }
                }
                OrderSide::Sell { min_tick, amount } => {
                    for k in usize::from(min_tick)..num_ticks {
                        sell_supply[k] += amount;
                    }
                }
                OrderSide::Empty => {}
            }
        }
        AggregateCurves {
            buy_demand,
            sell_supply,
        }
    }

    /// Every order strictly in the money at `nu1` fills completely; strictly out fills zero.
    fn assert_in_the_money_orders_fill(result: &BatchClearingResult, grid: &PriceGrid, orders: &[OrderSide]) {
        let nu1 = result.clearing_nu1;
        for &side in orders {
            let OrderFill { credited: f, charged } = result.order_fill(side);
            assert!(charged == f || charged == f + 1);
            match side {
                OrderSide::Buy { max_tick, amount } => {
                    let p = grid.prices[usize::from(max_tick)] as u128;
                    assert!(f <= amount);
                    if p > nu1 {
                        assert_eq!(f, amount, "in-the-money buyer at tick {max_tick} under-filled");
                    } else if p < nu1 {
                        assert_eq!(f, 0);
                    }
                }
                OrderSide::Sell { min_tick, amount } => {
                    let p = grid.prices[usize::from(min_tick)] as u128;
                    assert!(f <= amount);
                    if p < nu1 {
                        assert_eq!(f, amount, "in-the-money seller at tick {min_tick} under-filled");
                    } else if p > nu1 {
                        assert_eq!(f, 0);
                    }
                }
                OrderSide::Empty => assert_eq!(f, 0),
            }
        }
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
        // INCLUDING stealth zero-divisor corruptions (+2^64 and +2^127) and mixed unit errors.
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
    fn gr128_ntt_matches_schoolbook_and_adjoint_all_degrees() {
        let mut rng = test_rng(0x4e54_5431_3238);
        for n in [1024usize, 2048, 4096, 8192] {
            let a = Rlwe128Poly::random(n, &mut rng);
            let mut b = Rlwe128Poly::random(n, &mut rng);
            b.0[0] = u128::MAX;
            b.0[1] = 1u128 << 127;
            b.0[n - 1] = u128::MAX;
            assert_eq!(a.mul_negacyclic(&b), poly_mul_negacyclic_schoolbook(&a, &b), "n = {n}");
        }
        // Adjoint identity <r, c * x> == <adj(c) * r, x> and NTT multiply-accumulate.
        let n = 1024;
        let c = Rlwe128Poly::random(n, &mut rng);
        let r = Rlwe128Poly::random(n, &mut rng);
        let x = Rlwe128Poly::random(n, &mut rng);
        assert_eq!(dot_mod(&r, &c.mul_negacyclic(&x)), dot_mod(&c.adjoint().mul_negacyclic(&r), &x));
        let (cn, rn, xn) = (NttPoly5::from_poly(&c), NttPoly5::from_poly(&r), NttPoly5::from_poly(&x));
        assert_eq!(
            ntt_mul_sum(&[(&cn, &rn), (&xn, &cn)]),
            c.mul_negacyclic(&r).add(&x.mul_negacyclic(&c))
        );
    }

    #[test]
    fn gr128_extension_ring_axioms_and_modulus() {
        let mut rng = test_rng(0x4558_5431_3330);
        for _ in 0..8 {
            let a = random_ext(&mut rng);
            let b = random_ext(&mut rng);
            let c = random_ext(&mut rng);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a * b, b * a);
            assert_eq!(GrExt::one() * a, a);
            assert_eq!(a.scale_u128(3), a + a + a);
        }
        // Z^13 * Z^13 = Z^26 = -(Z^20 + Z + Y^3).
        let z13 = GrExt::basis(13, 0);
        let mut expected = GrExt::ZERO;
        expected.0[20] = -Gr128_5::ONE;
        expected.0[1] = -Gr128_5::ONE;
        expected.0[0] = -EXT_MOD_CONST;
        assert_eq!(z13 * z13, expected);
        // Distinct combined challenges differ by a unit: their difference is nonzero mod 2.
        let d1 = GrExt::from_delta_indices(&[3; VOLE_REPS]);
        let mut idx = [3usize; VOLE_REPS];
        idx[25] = 4;
        let d2 = GrExt::from_delta_indices(&idx);
        let diff = d1 - d2;
        assert!(diff.0.iter().any(|c| c.mod2_bits() != 0));
    }

    #[test]
    fn gr128_64_trader_batch_clearing_and_farkas_cert() {
        let mut rng = test_rng(0x4642_4136_3400);
        let params = fast_params(9, 13);
        let (setup, shares) = keygen_threshold(&params, &mut rng).unwrap();
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let amm_pools = vec![
            AmmPool {
                r1: 80_000,
                r2: 160_000,
                fee_num: 997,
                fee_den: 1000,
            },
            AmmPool {
                r1: 120_000,
                r2: 252_000,
                fee_num: 9995,
                fee_den: 10000,
            },
        ];
        let venue = [0x64; 32];
        let mut pool =
            Rlwe128FlowPool::new(setup.clone(), venue, grid.clone(), amm_pools.clone()).unwrap();

        let mut trader_orders = Vec::with_capacity(64);
        let mut encrypted = Vec::with_capacity(64);
        for i in 0..64u64 {
            let (side, balance) = if i % 2 == 0 {
                let max_tick = (60 + (i * 5) % 140) as u8;
                let amount = 500 + (i * 137) % 4_500;
                (OrderSide::Buy { max_tick, amount }, amount + 10_000)
            } else {
                let min_tick = (40 + (i * 7) % 150) as u8;
                let amount = 400 + (i * 193) % 4_200;
                (OrderSide::Sell { min_tick, amount }, amount + 10_000)
            };
            trader_orders.push(side);
            let enc = encrypt_order(&setup.pk, &params, binding(venue, 0, i), side, balance, &mut rng)
                .unwrap();
            pool.submit_order(&enc).unwrap();
            encrypted.push(enc);
        }
        assert_eq!(pool.admitted_count(), 64);
        let batch = pool.seal_admitted_batch().unwrap();
        assert_eq!(pool.batch_epoch(), 1);
        assert_eq!(batch.len(), 64);
        // Custodians independently re-verify every order and obtain the identical batch.
        let reseal = AdmittedBatch::seal(&setup, venue, 0, &encrypted, &HashSet::new()).unwrap();
        assert_eq!(reseal, batch);

        let active_ids = vec![1, 2, 4, 5, 7, 9, 10, 12, 13];
        let partials = all_partials(&setup, &shares, &batch, &active_ids, &mut rng);
        let result = pool.clear_batch(&batch, &active_ids, &partials).unwrap();

        // Exact aggregate curve recovery.
        assert_eq!(result.aggregate_curves, curves_of(&trader_orders, MAX_TICKS));
        assert!(result.cleared_volume > 0);
        verify_farkas_cert(&grid, &result.aggregate_curves, &amm_pools, &result.farkas_cert).unwrap();
        let cert = &result.farkas_cert;
        verify_per_order_complementary_slackness(
            &grid,
            &result.aggregate_curves,
            cert.nu1,
            cert.nu2,
            &cert.buy_fills,
            &cert.sell_fills,
        )
        .unwrap();
        assert!(cert.asset2_surplus_scaled >= BigInt::zero());
        assert_in_the_money_orders_fill(&result, &grid, &trader_orders);
        // Per-bucket conservation of individual fills.
        for k in 0..MAX_TICKS {
            let buy_sum: u64 = trader_orders
                .iter()
                .filter(|s| matches!(s, OrderSide::Buy { max_tick, .. } if usize::from(*max_tick) == k))
                .map(|&s| result.order_fill(s).credited)
                .sum();
            assert!(buy_sum <= cert.buy_fills[k]);
            let sell_sum: u64 = trader_orders
                .iter()
                .filter(|s| matches!(s, OrderSide::Sell { min_tick, .. } if usize::from(*min_tick) == k))
                .map(|&s| result.order_fill(s).charged)
                .sum();
            assert!(sell_sum >= cert.sell_fills[k]);
        }

        // Between-tick clearing for the same 64 traders: limits re-spread so the book does not
        // cross, a deep AMM bridges the spread, and the price lands strictly between two ticks.
        let spread_orders: Vec<OrderSide> = trader_orders
            .iter()
            .enumerate()
            .map(|(i, side)| match *side {
                OrderSide::Buy { amount, .. } => OrderSide::Buy {
                    max_tick: (150 + (i * 3) % 100) as u8,
                    amount,
                },
                OrderSide::Sell { amount, .. } => OrderSide::Sell {
                    min_tick: ((i * 3) % 100) as u8,
                    amount,
                },
                OrderSide::Empty => OrderSide::Empty,
            })
            .collect();
        let deep_amm = vec![AmmPool {
            r1: 1_000_000,
            r2: 2_200_000,
            fee_num: 997,
            fee_den: 1000,
        }];
        let spread_curves = curves_of(&spread_orders, MAX_TICKS);
        let spread = clear_hybrid_batch(&grid, &spread_curves, &deep_amm).unwrap();
        let ClearingPoint::BetweenTicks { below } = spread.clearing_point else {
            panic!("expected between-tick clearing, got {:?}", spread.clearing_point);
        };
        assert_in_the_money_orders_fill(&spread, &grid, &spread_orders);
        for &side in &spread_orders {
            let amount = match side {
                OrderSide::Buy { amount, .. } | OrderSide::Sell { amount, .. } => amount,
                OrderSide::Empty => 0,
            };
            assert_eq!(spread.order_fill(side), OrderFill { credited: amount, charged: amount }, "between-tick order not fully filled");
        }
        // A buyer at the first tick above the price (k* + 1) is strictly in the money: 100% fill.
        let mut with_marginal = spread_orders.clone();
        let edge_buyer = OrderSide::Buy {
            max_tick: (below + 1) as u8,
            amount: 100,
        };
        with_marginal.push(edge_buyer);
        let edge = clear_hybrid_batch(&grid, &curves_of(&with_marginal, MAX_TICKS), &deep_amm).unwrap();
        assert_eq!(edge.clearing_point, ClearingPoint::BetweenTicks { below });
        assert_eq!(edge.order_fill(edge_buyer), OrderFill { credited: 100, charged: 100 });
        assert_in_the_money_orders_fill(&edge, &grid, &with_marginal);
    }

    #[test]
    fn a_key_share_does_not_print_its_secret() {
        let share = CustodianKeyShare {
            custodian_id: 3,
            eval_point: Gr128_5::teichmuller_points()[2],
            secret_share: vec![Gr128_5([987_654_321; 5])],
        };
        assert!(!format!("{share:?}").contains("987654321"));
    }

    #[test]
    fn rationed_orders_never_leave_the_venue_short() {
        let grid = PriceGrid::linear(3, 10, 10, 1).unwrap();
        let sum = |r: &BatchClearingResult, orders: &[OrderSide]| {
            orders.iter().map(|&o| r.order_fill(o)).fold((0, 0), |(c, d), f| (c + f.credited, d + f.charged))
        };
        let buys = |amount| vec![OrderSide::Buy { max_tick: 1, amount }; 3];
        let sells = |amount| vec![OrderSide::Sell { min_tick: 1, amount }; 3];
        for (buys, sells, volume) in [
            // Five units among three sellers of four, then among three buyers of four.
            (vec![OrderSide::Buy { max_tick: 1, amount: 5 }], sells(4), 5),
            (buys(4), vec![OrderSide::Sell { min_tick: 1, amount: 5 }], 5),
        ] {
            let orders = [buys.clone(), sells.clone()].concat();
            let r = clear_hybrid_batch(&grid, &curves_of(&orders, 3), &[]).unwrap();
            assert_eq!(r.cleared_volume, volume);
            let ((received, paid_for), (paid, delivered)) = (sum(&r, &buys), sum(&r, &sells));
            assert!(delivered >= received, "short of Asset 1: {delivered} < {received}");
            assert!(paid_for >= paid, "short of Asset 2: {paid_for} < {paid}");
        }
    }

    #[test]
    fn side_aware_slot_priority_deals_every_certified_unit() {
        let mut rng = test_rng(0x5349_4445);
        let deep = AmmPool { r1: 100_000, r2: 220_000, fee_num: 997, fee_den: 1000 };
        // Buyers rationed at the price, sellers rationed at the price, and neither.
        let mut seen = [0; 3];
        for i in 0..400u64 {
            let ticks = 1 + (rng.next_u64() % 6) as usize;
            let grid = PriceGrid::linear(ticks, 10_000, 21_000, 400).unwrap();
            let pools: &[AmmPool] = if i % 2 == 0 { &[] } else { &[deep] };
            let orders: Vec<OrderSide> = (0..1 + rng.next_u64() % 12)
                .map(|_| {
                    let (tick, amount) = ((rng.next_u64() % ticks as u64) as u8, 1 + rng.next_u64() % 1000);
                    match rng.next_u64() % 5 {
                        0 => OrderSide::Empty,
                        1 | 2 => OrderSide::Buy { max_tick: tick, amount },
                        _ => OrderSide::Sell { min_tick: tick, amount },
                    }
                })
                .collect();
            let curves = curves_of(&orders, ticks);
            // A book the pools cannot balance on this grid does not clear.
            let Ok(r) = clear_hybrid_batch(&grid, &curves, pools) else {
                assert!(!pools.is_empty());
                continue;
            };
            let fills = r.allocate_slot_priority_fills(&orders).unwrap();
            let mut dealt = [0u64; 2];
            // A side stops being served at its first order at the price that is left short.
            let mut closed = [false; 2];
            for (&o, &fill) in orders.iter().zip(&fills) {
                let (sell, tick, amount) = match o {
                    OrderSide::Empty => {
                        assert_eq!(fill, 0);
                        continue;
                    }
                    OrderSide::Buy { max_tick, amount } => (false, max_tick, amount),
                    OrderSide::Sell { min_tick, amount } => (true, min_tick, amount),
                };
                dealt[usize::from(sell)] += fill;
                let price = u128::from(grid.prices[usize::from(tick)]);
                if price == r.clearing_nu1 {
                    let closed = &mut closed[usize::from(sell)];
                    assert!(fill <= amount && !(*closed && fill > 0));
                    *closed |= fill < amount;
                } else {
                    assert_eq!(fill, if (price < r.clearing_nu1) == sell { amount } else { 0 });
                }
            }
            assert!(!(closed[0] && closed[1]), "units that cross at the price trade");
            assert_eq!(dealt[0], r.farkas_cert.buy_fills.iter().sum::<u64>());
            assert_eq!(dealt[1], r.farkas_cert.sell_fills.iter().sum::<u64>());
            seen[if closed[0] { 0 } else if closed[1] { 1 } else { 2 }] += 1;
            // Orders that are not the batch's.
            let extra = [&orders[..], &[OrderSide::Buy { max_tick: 0, amount: 1 }]].concat();
            assert_eq!(r.allocate_slot_priority_fills(&extra), Err(Error::Admission));
        }
        assert!(seen.iter().all(|&n| n > 30), "{seen:?}");
    }

    #[test]
    fn side_aware_certificate_that_leaves_crossing_units_at_the_price_is_refused() {
        let grid = PriceGrid::linear(3, 10, 10, 1).unwrap();
        let orders = [OrderSide::Sell { min_tick: 1, amount: 5 }, OrderSide::Buy { max_tick: 1, amount: 5 }];
        let curves = curves_of(&orders, 3);
        let r = clear_hybrid_batch(&grid, &curves, &[]).unwrap();
        assert_eq!(r.allocate_slot_priority_fills(&orders).unwrap(), [5, 5]);
        // The surplus at the price is zero, so the optimality gap of any smaller volume is too.
        for traded in 0..5 {
            let fills = [0, traded, 0];
            assert_eq!(
                prove_farkas_cert(&grid, &curves, &[], r.clearing_nu1, &fills, &fills, &[]),
                Err(Error::Certificate)
            );
        }
    }

    #[test]
    fn a_shallow_pool_first_in_the_list_does_not_stop_clearing() {
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let shallow = AmmPool { r1: 1_000, r2: 2_200, fee_num: 997, fee_den: 1000 };
        let deep = AmmPool { r1: 100_000_000, r2: 220_000_000, fee_num: 997, fee_den: 1000 };
        let orders = [
            OrderSide::Buy { max_tick: 240, amount: 1_234_567 },
            OrderSide::Sell { min_tick: 3, amount: 7_890 },
        ];
        let curves = curves_of(&orders, MAX_TICKS);
        for pools in [[shallow, deep], [deep, shallow]] {
            let r = clear_hybrid_batch(&grid, &curves, &pools).unwrap();
            assert!(matches!(r.clearing_point, ClearingPoint::BetweenTicks { .. }));
            verify_farkas_cert(&grid, &curves, &pools, &r.farkas_cert).unwrap();
        }
    }

    #[test]
    fn gr128_negative_wrap_spoofing_cross_batch_replay_and_min_batch() {
        let mut rng = test_rng(0x5350_4f4f_4601);
        let params = fast_params(5, 7);
        let (setup, _) = keygen_threshold(&params, &mut rng).unwrap();
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let venue = [0x11; 32];
        let mut pool = Rlwe128FlowPool::new(setup.clone(), venue, grid.clone(), vec![]).unwrap();

        // 1. Plaintext validator rejects u128::MAX spoofing, (2^48 - 1) wrap spoofing, and
        //    non-monotone curves.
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
        spoof_max.buy_curve[0] = u128::MAX;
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
        spoof_nonmono.sell_bits[60] = 0;
        spoof_nonmono.sell_curve[60] = 0;
        assert_eq!(
            validate_step_curve_plaintext(&spoof_nonmono, MAX_TICKS, params.max_order_amount),
            Err(Error::Admission)
        );

        // 2. Cryptographic admission rejects ciphertext, balance, witness and binding tampering.
        let side = OrderSide::Buy {
            max_tick: 120,
            amount: 750,
        };
        let honest = encrypt_order(&setup.pk, &params, binding(venue, 0, 1), side, 1_000, &mut rng).unwrap();
        let mut tampered_neg = honest.clone();
        tampered_neg.ciphertext.c0.0[10] =
            tampered_neg.ciphertext.c0.0[10].wrapping_add(u128::MAX.wrapping_shl(DELTA_SHIFT));
        assert_eq!(pool.submit_order(&tampered_neg), Err(Error::Admission));
        let mut tampered_bal = honest.clone();
        tampered_bal.note_balance = 100;
        assert_eq!(pool.submit_order(&tampered_bal), Err(Error::Admission));
        let mut tampered_w = honest.clone();
        tampered_w.proof.masked_witness[0] = tampered_w.proof.masked_witness[0].wrapping_add(1);
        assert_eq!(pool.submit_order(&tampered_w), Err(Error::Admission));
        let mut tampered_a1 = honest.clone();
        tampered_a1.proof.qs_a1.0[7].0[2] ^= 1;
        assert_eq!(pool.submit_order(&tampered_a1), Err(Error::Admission));
        let mut fresh_nullifier = honest.clone();
        fresh_nullifier.binding.order_nullifier = [0xee; 32];
        assert_eq!(pool.submit_order(&fresh_nullifier), Err(Error::Admission));
        let mut other_note = honest.clone();
        other_note.binding.burned_note_cm = [0xdd; 32];
        assert_eq!(pool.submit_order(&other_note), Err(Error::Admission));

        // 3. Honest order admitted once; duplicates rejected.
        pool.submit_order(&honest).unwrap();
        assert_eq!(pool.submit_order(&honest), Err(Error::Admission));

        // 4. Minimum batch size: 7 orders cannot be sealed (default floor 8).
        let mut epoch0 = vec![honest.clone()];
        for i in 2..=7u64 {
            let o = encrypt_order(&setup.pk, &params, binding(venue, 0, i), side, 1_000, &mut rng).unwrap();
            pool.submit_order(&o).unwrap();
            epoch0.push(o);
        }
        assert_eq!(pool.seal_admitted_batch(), Err(Error::Admission));
        assert_eq!(
            AdmittedBatch::seal(&setup, venue, 0, &epoch0, &HashSet::new()),
            Err(Error::Admission)
        );
        let o8 = encrypt_order(&setup.pk, &params, binding(venue, 0, 8), side, 1_000, &mut rng).unwrap();
        pool.submit_order(&o8).unwrap();
        let batch0 = pool.seal_admitted_batch().unwrap();
        assert_eq!(batch0.len(), 8);
        assert_eq!(pool.batch_epoch(), 1);

        // 5. Cross-batch replay: the epoch-0 order cannot enter epoch 1, neither verbatim nor
        //    re-labelled (the proof is bound to its epoch and the nullifier is spent).
        assert_eq!(pool.submit_order(&honest), Err(Error::Admission));
        let mut relabelled = honest.clone();
        relabelled.binding.batch_epoch = 1;
        assert_eq!(pool.submit_order(&relabelled), Err(Error::Admission));
        assert!(pool.spent_nullifiers().contains(&honest.binding.order_nullifier));
        let mut spent = HashSet::new();
        spent.insert(honest.binding.order_nullifier);
        epoch0.push(o8);
        assert_eq!(
            AdmittedBatch::seal(&setup, venue, 0, &epoch0, &spent),
            Err(Error::Admission)
        );
        // Another venue rejects the order outright.
        let mut other_venue = Rlwe128FlowPool::new(setup.clone(), [0x22; 32], grid, vec![]).unwrap();
        assert_eq!(other_venue.submit_order(&honest), Err(Error::Admission));

        // 6. Parameter floor: min_batch_size < 2 is rejected.
        let mut bad = params;
        bad.min_batch_size = 1;
        assert_eq!(bad.validate(), Err(Error::Shape));
        bad.min_batch_size = MIN_BATCH_SIZE_FLOOR;
        assert_eq!(bad.validate(), Ok(()));
    }

    #[test]
    fn gr128_smudged_partial_decryption_hides_batch_noise_and_secret() {
        let mut rng = test_rng(0x534d_5544_4745);
        let params = fast_params(5, 9);
        let n = params.ring_degree();
        let (setup, shares) = keygen_threshold(&params, &mut rng).unwrap();
        let venue = [0x33; 32];
        let side = OrderSide::Buy {
            max_tick: 80,
            amount: 1_000,
        };
        let orders: Vec<EncryptedOrder> = (0..16u64)
            .map(|i| encrypt_order(&setup.pk, &params, binding(venue, 0, i), side, 5_000, &mut rng).unwrap())
            .collect();
        let batch = AdmittedBatch::seal(&setup, venue, 0, &orders, &HashSet::new()).unwrap();
        let ct = batch.ciphertext();

        // Reconstruct the raw secret key ONLY in test to measure e_batch.
        let active_ids = vec![1, 3, 5, 7, 9];
        let pts: Vec<Gr128_5> = active_ids.iter().map(|&id| Gr128_5::teichmuller_point(id).unwrap()).collect();
        let lam = lagrange_coeffs_at_zero(&pts).unwrap();
        let mut s_true = vec![0u128; n];
        for m in 0..n {
            let mut acc = Gr128_5::ZERO;
            for (&id, &w) in active_ids.iter().zip(&lam) {
                acc = acc + w * shares[id - 1].secret_share[m];
            }
            s_true[m] = acc.const_term();
        }
        let raw_dec = ct.c0.add(&ct.c1.mul_negacyclic(&Rlwe128Poly(s_true)));
        let mut max_e_batch: u128 = 0;
        let mut sum_sq_e_batch: f64 = 0.0;
        for k in 0..n {
            let msg = if k <= 80 { 16_000u128 } else { 0u128 };
            let err = raw_dec.0[k].wrapping_sub(msg << DELTA_SHIFT) as i128;
            max_e_batch = max_e_batch.max(err.unsigned_abs());
            sum_sq_e_batch += (err as f64) * (err as f64);
        }
        assert!(max_e_batch < (1u128 << 20), "batch noise exceeded 2^20: {max_e_batch}");

        let partials = all_partials(&setup, &shares, &batch, &active_ids, &mut rng);
        let conv = share_conversion_coeffs(active_ids[0], &active_ids).unwrap();
        let mut s_tilde_0 = vec![0u128; n];
        for m in 0..n {
            for d in 0..5 {
                s_tilde_0[m] = s_tilde_0[m]
                    .wrapping_add(shares[active_ids[0] - 1].secret_share[m].0[d].wrapping_mul(conv[d]));
            }
        }
        let smudge_obs = partials[0].d_poly.sub(&ct.c1.mul_negacyclic(&Rlwe128Poly(s_tilde_0)));
        let mut sum_sq_smudge: f64 = 0.0;
        let mut max_smudge: u128 = 0;
        for k in 0..n {
            let e = smudge_obs.signed_coeff(k);
            max_smudge = max_smudge.max(e.unsigned_abs());
            sum_sq_smudge += (e as f64) * (e as f64);
        }
        let rms_smudge = (sum_sq_smudge / n as f64).sqrt();
        let target_sigma = (1u128 << params.smudge_sigma_bits) as f64;
        assert!(rms_smudge > 0.85 * target_sigma && rms_smudge < 1.15 * target_sigma);
        let tv_bound = sum_sq_e_batch.sqrt() / (2.0 * target_sigma);
        assert!(tv_bound < 2.0f64.powi(-40), "TV hiding bound {tv_bound:e} did not beat 2^-40");
        assert!(max_smudge < params.smudge_coeff_bound());

        let agg = combine_verified_partial_decryptions(&setup, &batch, &active_ids, &partials).unwrap();
        for k in 0..MAX_TICKS {
            assert_eq!(agg.buy_demand[k], if k <= 80 { 16_000 } else { 0 });
            assert_eq!(agg.sell_supply[k], 0);
        }
        let active_ids_2 = vec![2, 4, 6, 8, 9];
        let partials_2 = all_partials(&setup, &shares, &batch, &active_ids_2, &mut rng);
        let agg_2 = combine_verified_partial_decryptions(&setup, &batch, &active_ids_2, &partials_2).unwrap();
        assert_eq!(agg, agg_2);
    }

    #[test]
    fn gr128_shifted_custodian_partial_is_slashed() {
        let mut rng = test_rng(0x5348_4946_5421);
        let params = fast_params(3, 5);
        let (setup, shares) = keygen_threshold(&params, &mut rng).unwrap();
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let venue = [0x55; 32];
        let mut pool = Rlwe128FlowPool::new(setup.clone(), venue, grid, vec![]).unwrap();
        let make_batch = |pool: &mut Rlwe128FlowPool, rng: &mut XofRng, base: u64| {
            let epoch = pool.batch_epoch();
            for i in 0..8u64 {
                let side = if i % 2 == 0 {
                    OrderSide::Buy {
                        max_tick: 140,
                        amount: 300 + i,
                    }
                } else {
                    OrderSide::Sell {
                        min_tick: 90,
                        amount: 200 + i,
                    }
                };
                let o = encrypt_order(&setup.pk, &params, binding(venue, epoch, base + i), side, 1_000, rng)
                    .unwrap();
                pool.submit_order(&o).unwrap();
            }
            pool.seal_admitted_batch().unwrap()
        };
        let batch = make_batch(&mut pool, &mut rng, 0);
        let active_ids = vec![1, 3, 5];
        let partials = all_partials(&setup, &shares, &batch, &active_ids, &mut rng);
        for p in &partials {
            verify_partial_decryption(&setup, &batch, p).unwrap();
        }

        // 1. The last custodian adds 2^80 * X^3 (one phantom unit of demand at tick 3).
        let mut shifted = partials.clone();
        shifted[2].d_poly.0[3] = shifted[2].d_poly.0[3].wrapping_add(DELTA_MSG);
        match pool.clear_batch(&batch, &active_ids, &shifted) {
            Err(DecryptionFailure::Slash(evidence)) => {
                assert_eq!(evidence.len(), 1);
                assert_eq!(evidence[0].custodian_id, 5);
                assert_eq!(evidence[0].reason, SlashReason::ProofRejected);
                assert!(evidence[0].reconfirm(&setup, &batch));
            }
            other => panic!("shifted partial was not slashed: {other:?}"),
        }
        // A 2^127 top-bit shift is caught as well.
        let mut top_bit = partials.clone();
        top_bit[0].d_poly.0[0] ^= 1u128 << 127;
        assert!(verify_partial_decryption(&setup, &batch, &top_bit[0]).is_err());

        // 2. Evidence against an honest partial never reconfirms.
        let fake = SlashEvidence {
            custodian_id: 1,
            setup_digest: setup.setup_digest,
            batch_digest: *batch.transcript_digest(),
            reason: SlashReason::ProofRejected,
            partial: partials[0].clone(),
        };
        assert!(!fake.reconfirm(&setup, &batch));

        // 3. A partial is bound to its batch: replaying it against the next batch fails.
        let batch_next = make_batch(&mut pool, &mut rng, 100);
        assert!(verify_partial_decryption(&setup, &batch_next, &partials[0]).is_err());

        // 4. A custodian cannot decrypt with another custodian's share under its own id: the
        //    committed share key pins the share.
        let mut impostor = shares[1].clone();
        impostor.custodian_id = 1;
        assert_eq!(
            prove_partial_decryption(&impostor, &setup, &batch, &active_ids, &mut rng).err(),
            Some(Error::Deviation)
        );

        // 5. Honest quorum still decrypts exactly.
        let result = pool.clear_batch(&batch, &active_ids, &partials).unwrap();
        assert_eq!(result.aggregate_curves.buy_demand[0], (0..8u64).step_by(2).map(|i| 300 + i).sum::<u64>());
    }

    #[test]
    fn gr128_farkas_cert_soundness_tamper_and_surplus_theft_rejection() {
        let grid = PriceGrid::linear(64, 10_000, 10_000, 200).unwrap();
        let pools = vec![
            AmmPool {
                r1: 50_000,
                r2: 75_000,
                fee_num: 997,
                fee_den: 1000,
            },
            AmmPool {
                r1: 40_000,
                r2: 72_000,
                fee_num: 997,
                fee_den: 1000,
            },
        ];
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
        let clearing = clear_hybrid_batch(&grid, &curves, &pools).unwrap();
        let cert = &clearing.farkas_cert;
        verify_farkas_cert(&grid, &curves, &pools, cert).unwrap();
        assert!(cert.asset2_surplus_scaled >= BigInt::zero());
        let active_idx = cert
            .pool_witnesses
            .iter()
            .position(|w| w.direction != PoolArbDirection::Deadzone)
            .expect("at least one pool must be active");
        let rejects = |c: &IntegerFarkasCert| verify_farkas_cert(&grid, &curves, &pools, c) == Err(Error::Certificate);

        let mut bad = cert.clone();
        bad.pool_witnesses[active_idx].sqrt_floor_s += BigUint::from(1u64);
        assert!(rejects(&bad), "inflated sqrt witness");
        let mut bad = cert.clone();
        bad.pool_witnesses[active_idx].sqrt_floor_s -= BigUint::from(1u64);
        assert!(rejects(&bad), "non-floor sqrt witness");
        let mut bad = cert.clone();
        bad.pool_witnesses[active_idx].direction = PoolArbDirection::Deadzone;
        assert!(rejects(&bad), "false deadzone");
        let mut bad = cert.clone();
        bad.pool_witnesses[active_idx].direction = match cert.pool_witnesses[active_idx].direction {
            PoolArbDirection::Dir12 => PoolArbDirection::Dir21,
            _ => PoolArbDirection::Dir12,
        };
        assert!(rejects(&bad), "wrong conjugate branch");
        let mut bad = cert.clone();
        bad.pool_witnesses[active_idx].trade_delta2 += 10;
        assert!(rejects(&bad), "constant-product violation");
        let mut bad = cert.clone();
        bad.buy_fills[0] = bad.buy_fills[0].saturating_add(1);
        assert!(rejects(&bad), "fill above bucket / conservation");
        let mut bad = cert.clone();
        bad.dual_upper_scaled -= BigInt::from(1);
        assert!(rejects(&bad), "dual tamper");
        let mut bad = cert.clone();
        bad.asset2_surplus_scaled += BigInt::from(1);
        assert!(rejects(&bad), "asset-2 budget tamper");
        // Attacker-chosen huge alpha cannot overflow: big-integer arithmetic rejects cleanly.
        let mut bad = cert.clone();
        bad.nu2 = (grid.scale as u128) << 100;
        bad.nu1 = u128::MAX;
        assert!(verify_farkas_cert(&grid, &curves, &pools, &bad).is_err());

        // Solver surplus theft: insert a solver buy order at the highest tick priced at or below
        // nu1 and move fill from an in-the-money user bucket onto it. Totals, conservation and
        // pool trades are unchanged, but per-order complementary slackness rejects it.
        let nu1 = cert.nu1;
        let k_in = (0..64)
            .find(|&k| (grid.prices[k] as u128) > nu1 && cert.buy_fills[k] > 0)
            .expect("an in-the-money buy bucket");
        let k_solver = (0..64).rev().find(|&k| (grid.prices[k] as u128) <= nu1).unwrap();
        let stolen = cert.buy_fills[k_in].min(500);
        let mut curves_with_solver = curves.clone();
        for k in 0..=k_solver {
            curves_with_solver.buy_demand[k] += stolen;
        }
        let mut buy_fills = cert.buy_fills.clone();
        buy_fills[k_in] -= stolen;
        buy_fills[k_solver] += stolen;
        assert_eq!(
            verify_per_order_complementary_slackness(
                &grid,
                &curves_with_solver,
                nu1,
                cert.nu2,
                &buy_fills,
                &cert.sell_fills
            ),
            Err(Error::Certificate)
        );
        assert_eq!(
            prove_farkas_cert(
                &grid,
                &curves_with_solver,
                &pools,
                nu1,
                &buy_fills,
                &cert.sell_fills,
                &clearing.pool_trades
            ),
            Err(Error::Certificate)
        );
    }

    #[test]
    fn gr128_standard128_n8192_end_to_end() {
        let mut rng = test_rng(0x5354_4431_3238);
        let params = Rlwe128Params::new(2, 3).unwrap();
        assert_eq!(params.profile, RlweProfile::Standard128);
        assert_eq!(params.ring_degree(), STANDARD128_RING_DEGREE);
        assert_eq!(params.min_batch_size, DEFAULT_MIN_BATCH_SIZE);
        assert_eq!(params.order_projection_bits(), 17);
        assert_eq!(params.smudge_projection_bits(), 73);
        assert_eq!(params.vk_projection_bits(), 19);
        assert_eq!(params.batch_noise_bound(), (1025u128 * (4 * 8192 + 1)) << 17);
        assert!(params.batch_noise_bound() < (1u128 << 43));
        // The largest committee still decodes: 31 partials in the 2^73 window plus the batch noise stay below 2^79.
        assert!(Rlwe128Params::new(MAX_CUSTODIANS, MAX_CUSTODIANS).is_ok());
        let (setup, shares) = keygen_threshold(&params, &mut rng).unwrap();
        let grid = PriceGrid::linear(MAX_TICKS, 10_000, 10_000, 100).unwrap();
        let venue = [0x81; 32];
        let mut pool = Rlwe128FlowPool::new(setup.clone(), venue, grid, vec![]).unwrap();
        let mut sides = Vec::new();
        let mut orders = Vec::new();
        for i in 0..DEFAULT_MIN_BATCH_SIZE as u64 {
            let side = if i % 2 == 0 {
                OrderSide::Buy {
                    max_tick: (100 + i * 7) as u8,
                    amount: 1_000 + 13 * i,
                }
            } else {
                OrderSide::Sell {
                    min_tick: (90 + i * 3) as u8,
                    amount: 900 + 17 * i,
                }
            };
            let o = encrypt_order(&setup.pk, &params, binding(venue, 0, i), side, 5_000, &mut rng).unwrap();
            pool.submit_order(&o).unwrap();
            sides.push(side);
            orders.push(o);
        }
        let batch = pool.seal_admitted_batch().unwrap();
        assert_eq!(AdmittedBatch::seal(&setup, venue, 0, &orders, &HashSet::new()).unwrap(), batch);
        let active_ids = vec![1, 3];
        let partials = all_partials(&setup, &shares, &batch, &active_ids, &mut rng);
        let result = pool.clear_batch(&batch, &active_ids, &partials).unwrap();
        assert_eq!(result.aggregate_curves, curves_of(&sides, MAX_TICKS));
        let mut shifted = partials.clone();
        shifted[1].d_poly.0[5] = shifted[1].d_poly.0[5].wrapping_add(DELTA_MSG);
        assert!(matches!(
            combine_verified_partial_decryptions(&setup, &batch, &active_ids, &shifted),
            Err(DecryptionFailure::Slash(ref ev)) if ev.len() == 1 && ev[0].custodian_id == 3
        ));
    }
}
