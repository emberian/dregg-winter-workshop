//! `#![no_std]` Zero-Allocator **`TTRP-PikkuFold`** Epoch Folding Scheme over
//! `R_{q_49} = Z_{q_49}[X] / (X^256 + 1)` (`q_49 = 2^49 - 2911`).
//!
//! Eliminates `ZCLB`'s `O(N)` `713 MiB` PDA bottleneck at `N = 2^28` (`268M` weights) with:
//! * **Exact Subalgebra-Native Ring Folding (`F_{q_49^4}` / `F_{q_49^8} ⊂ R_{q_49}`)**:
//!   Because `q_49 == 33 (mod 64)`, `X^256 + 1 = prod_{m=0}^{15} (X^16 - w32^{2m+1}) (mod q_49)`
//!   and `w32 = 122546805118407` is a quadratic non-residue with `(-1) = (w32^2)^8`.
//!   Thus `K_8 = F_{q_49}[Y]/(Y^8 - w32)` (`392` bits, `49 B` packed, `254.7b` QROM at `t=2^64`)
//!   and `K_4 = F_{q_49}[Z]/(Z^4 - w32)` (`196` bits, `25 B` packed, `106.7b` QROM at `t=2^40`)
//!   embed explicitly as subalgebras of `R_{q_49}`, so terminal ring evaluations `u_acc, u_fresh`
//!   live directly in `R_{q_49}` (`1,568 B` each) and commute algebraically with `C_{80,0}` folding:
//!   `u_acc' = u_acc + c * u_fresh` and `cm_acc' = cm_acc + c * cm_fresh`.
//! * **Full-Rank `O(log N)` Tensor-Train / 3-Layer LRP Random Projections (`m_JL = 320 / 544`)**:
//!   `Pi = Pi_ring ⊗ H_coeff` (`G = 10` groups x `32` coeff rows = `320` for `Everyday80`;
//!   `G = 17` x `32` = `544` for `Standard128`), bound via `N_tr` (`4` / `6`) trace-dual equations
//!   `const_term(T_t) == <lambda_t, p_JL> (mod q_49)` and verified in `O(log N)` SBF time.
//! * **Exact `i64` Q16 Fixed-Point Spectral-Norm Checker (`||c||_op <= 18.0`)**:
//!   64-trial rejection sampler over `[LS18]` Cor. 1.2 deterministic unit challenges `C_{80,0}`
//!   (`80` pure ternary `±1` entries, `||Delta c||_inf <= 2 < 2.0885`, `299.2b` entropy after
//!   64-trial aborting-RO loss), checked in exact `i64` Q16 fixed-point with zero floats.
//! * **`LEASH (ePrint 2026/2898)`-Safe Deterministic Norm Accumulation + `[CDHZ25]` Periodic Decider**:
//!   Worst-case additive norm update `B_acc' = B_acc + 18 * B_fresh` (no Gaussian heuristics) and
//!   an explicit `[CDHZ25]` straight-line decider checkpoint hook resetting the window every `T_max`
//!   epochs.
//!
//! Both security tiers at `N = 2^28` (`v_rings = 20`). The sizes are of the fold alone. The fresh commitment that it folds travels with it, 9,408 bytes at
//! `Standard128`, and the envelope of both is 17,070. The fixture of that size folds a zero commitment and a repeated tile, not a real witness, and the decider
//! that a chain of folds ends in is not built (`docs/notes/pikku-handoff.md`, `docs/notes/last-proof.md`):
//! * **`Everyday80` (Default):** `delta_0 <= 1.0045` (`kappa = 4`, `beta >= 350`, `>= 90b` quantum),
//!   `m_JL = 320`, `K_4` (`196b`), `256b` FS -> **`5,580 B` (`5.45 KiB`)** fold proof, **`14.2 KiB`** PDA.
//! * **`Standard128` (Reference):** `delta_0 <= 1.003409` (`kappa = 6` TTRP / `kappa = 4` LRP,
//!   `beta >= 499`, `>= 128.2b` quantum), `m_JL = 544`, `K_8` (`392b`), `384b` dual-SHA256 FS ->
//!   **`7,630 B` (`7.45 KiB`)** fold proof, **`18.3 KiB`** PDA.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::radix8_ajtai::{
    DEG256, Q49, Q49_C, Q49_LOG2_X100, Q49_MASK, RING256_Q49_BYTES,
    negacyclic_add_sparse_ternary_q49, reduce_q49_u64, unpack_ring256_q49,
};
#[cfg(feature = "alloc")]
use crate::radix8_ajtai::pack_ring256_q49;
use crate::ring71::{SecurityTier, sis_rank_pow2_for_tier};

// ---------------------------------------------------------------------------------------------
// Verified F_{q_49} algebraic constants (q_49 = 2^49 - 2911 == 33 mod 64)

/// Primitive 32nd root of unity modulo `q_49` (`w32^16 == -1 mod q_49`, quadratic non-residue).
pub const W32_Q49: u64 = 122_546_805_118_407;
/// `w32^2 mod q_49`: primitive 16th root of unity (`w16^8 == -1 mod q_49`).
pub const W16_Q49: u64 = 69_565_020_411_273;
/// `w32^-1 mod q_49`.
pub const W32_INV_Q49: u64 = 254_362_286_557_914;
/// `16^-1 mod q_49`.
pub const INV16_Q49: u64 = 527_765_581_329_751;
/// `2^-1 mod q_49`.
pub const INV2_Q49: u64 = 281_474_976_709_201;

/// Exact `[LS18]` Cor. 1.2 deterministic unit challenge weight `C_{80,0}` on `X^256 + 1, q_49`.
pub const CHAL256_WEIGHT: usize = 80;
/// Maximum rejection-sampling trials (6 bits aborting-RO entropy loss: `305.2b -> 299.2b`).
pub const CHAL256_MAX_TRIALS: u8 = 64;
/// Certified spectral operator-norm ceiling `||c||_op <= 18.0`.
pub const CHAL256_OP_BOUND: u16 = 18;
/// Exact `i64` Q16 fixed-point squared threshold `(18 * 65536 - 57)^2 = 1_391_434_927_281`.
///
/// Rounding each quarter-wave cosine entry to the nearest integer in Q16 incurs error `<= 0.5 / 2^16`.
/// Across `80` ternary `±1` coefficients, `|Re_q16/2^16 - Re| <= 40/2^16` and
/// `|Im_q16/2^16 - Im| <= 40/2^16`, so `|c(zeta)| <= |c_q16(zeta)|/2^16 + sqrt(2)*40/2^16`.
/// Since `ceil(sqrt(2)*40) = 57`, `Re_q16^2 + Im_q16^2 <= (18 * 65536 - 57)^2` strictly implies
/// `|c(zeta)| <= 18.0` for all 256 primitive 512th roots of unity (`||c||_op <= 18.0`).
pub const OP18_Q16_ERR_MARGIN: i64 = 57;
pub const OP18_Q16_MAX_SQ: i64 = (18 * 65_536 - OP18_Q16_ERR_MARGIN) * (18 * 65_536 - OP18_Q16_ERR_MARGIN);

/// Exact quarter-wave Q16 cosine table `round(cos(t * pi / 256) * 65536)` for `t in 0..=128` (`516 B`).
pub const COS_Q16_QUARTER: [i32; 129] = [
    65536, 65531, 65516, 65492, 65457, 65413, 65358, 65294, 65220, 65137, 65043, 64940,
    64827, 64704, 64571, 64429, 64277, 64115, 63944, 63763, 63572, 63372, 63162, 62943,
    62714, 62476, 62228, 61971, 61705, 61429, 61145, 60851, 60547, 60235, 59914, 59583,
    59244, 58896, 58538, 58172, 57798, 57414, 57022, 56621, 56212, 55794, 55368, 54934,
    54491, 54040, 53581, 53114, 52639, 52156, 51665, 51166, 50660, 50146, 49624, 49095,
    48559, 48015, 47464, 46906, 46341, 45769, 45190, 44604, 44011, 43412, 42806, 42194,
    41576, 40951, 40320, 39683, 39040, 38391, 37736, 37076, 36410, 35738, 35062, 34380,
    33692, 33000, 32303, 31600, 30893, 30182, 29466, 28745, 28020, 27291, 26558, 25821,
    25080, 24335, 23586, 22834, 22078, 21320, 20557, 19792, 19024, 18253, 17479, 16703,
    15924, 15143, 14359, 13573, 12785, 11996, 11204, 10411, 9616, 8820, 8022, 7224,
    6424, 5623, 4821, 4019, 3216, 2412, 1608, 804, 0,
];

/// Exact Q16 cosine `round(cos((t mod 512) * pi / 256) * 65536)`.
#[inline(always)]
pub const fn cos_q16(t: usize) -> i64 {
    let idx = t & 511;
    let v = if idx <= 128 {
        COS_Q16_QUARTER[idx]
    } else if idx <= 256 {
        -COS_Q16_QUARTER[256 - idx]
    } else if idx <= 384 {
        -COS_Q16_QUARTER[idx - 256]
    } else {
        COS_Q16_QUARTER[512 - idx]
    };
    v as i64
}

/// Exact Q16 sine `round(sin((t mod 512) * pi / 256) * 65536) == cos_q16(t - 128)`.
#[inline(always)]
pub const fn sin_q16(t: usize) -> i64 {
    cos_q16(t.wrapping_sub(128))
}

// ---------------------------------------------------------------------------------------------
// Base field `Fq49` and subalgebra extension fields `K4` (`Everyday80`) & `K8` (`Standard128`)

/// Fast 49-bit pseudo-Mersenne multiplication `(a * b) mod q_49` using 4 native 64-bit muls
/// (zero `__multi3` software calls on Solana SBF, zero divisions).
#[inline]
pub const fn fq49_mul(a: u64, b: u64) -> u64 {
    let al = a & 0xFFFF_FFFF;
    let ah = a >> 32;
    let bl = b & 0xFFFF_FFFF;
    let bh = b >> 32;
    let ll = al.wrapping_mul(bl);
    let lh = al.wrapping_mul(bh);
    let hl = ah.wrapping_mul(bl);
    let hh = ah.wrapping_mul(bh);
    // `ah, bh < 2^17`, so `lh + hl + (ll >> 32) < 2^50 < 2^64`.
    let mid_sum = lh.wrapping_add(hl).wrapping_add(ll >> 32);
    let lo64 = (ll & 0xFFFF_FFFF) | (mid_sum << 32);
    let hi64 = hh.wrapping_add(mid_sum >> 32);
    // Product `< 2^98`: split at bit 49 -> `p_lo < 2^49`, `p_hi < 2^49`.
    let p_lo = lo64 & Q49_MASK;
    let p_hi = (lo64 >> 49) | (hi64 << 15);
    // `p_lo + p_hi * 2911 < 2^49 + 2^49 * 2911 < 2^61 < u64::MAX`.
    let s = p_lo + p_hi * Q49_C;
    let r = (s & Q49_MASK) + (s >> 49) * Q49_C;
    if r >= Q49 { r - Q49 } else { r }
}

#[inline(always)]
pub const fn fq49_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q49 { s - Q49 } else { s }
}

#[inline(always)]
pub const fn fq49_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q49 - b }
}

#[inline(always)]
pub const fn fq49_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { Q49 - a }
}

#[inline(always)]
pub const fn fq49_from_i64(x: i64) -> u64 {
    let abs = reduce_q49_u64(x.unsigned_abs());
    if x >= 0 { abs } else { fq49_neg(abs) }
}

pub const fn fq49_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = fq49_mul(acc, base);
        }
        base = fq49_mul(base, base);
        exp >>= 1;
    }
    acc
}

pub const fn fq49_inv(a: u64) -> u64 {
    if a == 0 { 0 } else { fq49_pow(a, Q49 - 2) }
}

/// Element of `K_8 = F_{q_49}[Y] / (Y^8 - w32)` (`392` bits, `49 B` packed).
///
/// For `Everyday80`, elements of `K_4 = F_{q_49}[Z] / (Z^4 - w32)` (`196` bits, `25 B` packed)
/// embed identically into the even coordinates `[z0, 0, z1, 0, z2, 0, z3, 0]` (`Z = Y^2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct K8(pub [u64; 8]);

pub const K8_PACKED_BYTES: usize = 49; // 8 * 49 = 392 bits
pub const K4_PACKED_BYTES: usize = 25; // ceil(4 * 49 / 8) = 25 bytes (196 bits)

impl K8 {
    pub const ZERO: Self = Self([0; 8]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);

    #[inline(always)]
    pub const fn from_base(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub const fn from_k4(z: [u64; 4]) -> Self {
        Self([z[0], 0, z[1], 0, z[2], 0, z[3], 0])
    }

    #[inline(always)]
    pub const fn to_k4(self) -> [u64; 4] {
        [self.0[0], self.0[2], self.0[4], self.0[6]]
    }

    /// Constant term `a_0 = (1/8) Tr_{K_8 / F_{q_49}}(self)`.
    #[inline(always)]
    pub const fn const_term(self) -> u64 {
        self.0[0]
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([
            fq49_add(self.0[0], rhs.0[0]),
            fq49_add(self.0[1], rhs.0[1]),
            fq49_add(self.0[2], rhs.0[2]),
            fq49_add(self.0[3], rhs.0[3]),
            fq49_add(self.0[4], rhs.0[4]),
            fq49_add(self.0[5], rhs.0[5]),
            fq49_add(self.0[6], rhs.0[6]),
            fq49_add(self.0[7], rhs.0[7]),
        ])
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self([
            fq49_sub(self.0[0], rhs.0[0]),
            fq49_sub(self.0[1], rhs.0[1]),
            fq49_sub(self.0[2], rhs.0[2]),
            fq49_sub(self.0[3], rhs.0[3]),
            fq49_sub(self.0[4], rhs.0[4]),
            fq49_sub(self.0[5], rhs.0[5]),
            fq49_sub(self.0[6], rhs.0[6]),
            fq49_sub(self.0[7], rhs.0[7]),
        ])
    }

    #[inline(always)]
    pub const fn mul_base(self, s: u64) -> Self {
        Self([
            fq49_mul(self.0[0], s),
            fq49_mul(self.0[1], s),
            fq49_mul(self.0[2], s),
            fq49_mul(self.0[3], s),
            fq49_mul(self.0[4], s),
            fq49_mul(self.0[5], s),
            fq49_mul(self.0[6], s),
            fq49_mul(self.0[7], s),
        ])
    }

    /// Karatsuba multiplication in `K_4 = F_{q_49}[Z]/(Z^4 - w32)` (`9` `fq49_mul`s) when inputs
    /// lie in the `K_4` subfield (`odd` slots zero).
    #[inline(never)]
    pub const fn mul_k4(self, rhs: Self) -> Self {
        let (a0, a1, a2, a3) = (self.0[0], self.0[2], self.0[4], self.0[6]);
        let (b0, b1, b2, b3) = (rhs.0[0], rhs.0[2], rhs.0[4], rhs.0[6]);
        // Split `(a0 + a1 Z) + Z^2 (a2 + a3 Z)`:
        // p0 = (a0, a1) * (b0, b1) (3 muls)
        let p00 = fq49_mul(a0, b0);
        let p02 = fq49_mul(a1, b1);
        let p01 = fq49_sub(fq49_sub(fq49_mul(fq49_add(a0, a1), fq49_add(b0, b1)), p00), p02);
        // p2 = (a2, a3) * (b2, b3) (3 muls)
        let p20 = fq49_mul(a2, b2);
        let p22 = fq49_mul(a3, b3);
        let p21 = fq49_sub(fq49_sub(fq49_mul(fq49_add(a2, a3), fq49_add(b2, b3)), p20), p22);
        // p1 = (a0+a2, a1+a3) * (b0+b2, b1+b3) - p0 - p2 (3 muls)
        let sa0 = fq49_add(a0, a2);
        let sa1 = fq49_add(a1, a3);
        let sb0 = fq49_add(b0, b2);
        let sb1 = fq49_add(b1, b3);
        let q0 = fq49_mul(sa0, sb0);
        let q2 = fq49_mul(sa1, sb1);
        let q1 = fq49_sub(fq49_sub(fq49_mul(fq49_add(sa0, sa1), fq49_add(sb0, sb1)), q0), q2);
        let m0 = fq49_sub(fq49_sub(q0, p00), p20);
        let m1 = fq49_sub(fq49_sub(q1, p01), p21);
        let m2 = fq49_sub(fq49_sub(q2, p02), p22);
        // Degree-6 polynomial `c0..c6`:
        let c0 = p00;
        let c1 = p01;
        let c2 = fq49_add(p02, m0);
        let c3 = m1;
        let c4 = fq49_add(m2, p20);
        let c5 = p21;
        let c6 = p22;
        // Reduce mod `Z^4 - w32`:
        Self([
            fq49_add(c0, fq49_mul(c4, W32_Q49)),
            0,
            fq49_add(c1, fq49_mul(c5, W32_Q49)),
            0,
            fq49_add(c2, fq49_mul(c6, W32_Q49)),
            0,
            c3,
            0,
        ])
    }

    /// Karatsuba multiplication in `K_8 = F_{q_49}[Y]/(Y^8 - w32)` (`27` `fq49_mul`s).
    #[inline(never)]
    pub const fn mul_k8(self, rhs: Self) -> Self {
        #[inline(always)]
        const fn mul4_poly(a: [u64; 4], b: [u64; 4]) -> [u64; 7] {
            let p00 = fq49_mul(a[0], b[0]);
            let p02 = fq49_mul(a[1], b[1]);
            let p01 = fq49_sub(fq49_sub(fq49_mul(fq49_add(a[0], a[1]), fq49_add(b[0], b[1])), p00), p02);
            let p20 = fq49_mul(a[2], b[2]);
            let p22 = fq49_mul(a[3], b[3]);
            let p21 = fq49_sub(fq49_sub(fq49_mul(fq49_add(a[2], a[3]), fq49_add(b[2], b[3])), p20), p22);
            let sa0 = fq49_add(a[0], a[2]);
            let sa1 = fq49_add(a[1], a[3]);
            let sb0 = fq49_add(b[0], b[2]);
            let sb1 = fq49_add(b[1], b[3]);
            let q0 = fq49_mul(sa0, sb0);
            let q2 = fq49_mul(sa1, sb1);
            let q1 = fq49_sub(fq49_sub(fq49_mul(fq49_add(sa0, sa1), fq49_add(sb0, sb1)), q0), q2);
            [
                p00,
                p01,
                fq49_add(p02, fq49_sub(fq49_sub(q0, p00), p20)),
                fq49_sub(fq49_sub(q1, p01), p21),
                fq49_add(fq49_sub(fq49_sub(q2, p02), p22), p20),
                p21,
                p22,
            ]
        }

        let a_lo = [self.0[0], self.0[1], self.0[2], self.0[3]];
        let a_hi = [self.0[4], self.0[5], self.0[6], self.0[7]];
        let b_lo = [rhs.0[0], rhs.0[1], rhs.0[2], rhs.0[3]];
        let b_hi = [rhs.0[4], rhs.0[5], rhs.0[6], rhs.0[7]];
        let a_sum = [
            fq49_add(a_lo[0], a_hi[0]),
            fq49_add(a_lo[1], a_hi[1]),
            fq49_add(a_lo[2], a_hi[2]),
            fq49_add(a_lo[3], a_hi[3]),
        ];
        let b_sum = [
            fq49_add(b_lo[0], b_hi[0]),
            fq49_add(b_lo[1], b_hi[1]),
            fq49_add(b_lo[2], b_hi[2]),
            fq49_add(b_lo[3], b_hi[3]),
        ];
        let p0 = mul4_poly(a_lo, b_lo);
        let p2 = mul4_poly(a_hi, b_hi);
        let ps = mul4_poly(a_sum, b_sum);
        let mut c = [0u64; 15];
        let mut i = 0usize;
        while i < 7 {
            c[i] = fq49_add(c[i], p0[i]);
            let mid = fq49_sub(fq49_sub(ps[i], p0[i]), p2[i]);
            c[i + 4] = fq49_add(c[i + 4], mid);
            c[i + 8] = fq49_add(c[i + 8], p2[i]);
            i += 1;
        }
        Self([
            fq49_add(c[0], fq49_mul(c[8], W32_Q49)),
            fq49_add(c[1], fq49_mul(c[9], W32_Q49)),
            fq49_add(c[2], fq49_mul(c[10], W32_Q49)),
            fq49_add(c[3], fq49_mul(c[11], W32_Q49)),
            fq49_add(c[4], fq49_mul(c[12], W32_Q49)),
            fq49_add(c[5], fq49_mul(c[13], W32_Q49)),
            fq49_add(c[6], fq49_mul(c[14], W32_Q49)),
            c[7],
        ])
    }

    #[inline(always)]
    pub const fn mul_for_tier(self, rhs: Self, tier: SecurityTier) -> Self {
        match tier {
            SecurityTier::Everyday80 => self.mul_k4(rhs),
            SecurityTier::Standard128 => self.mul_k8(rhs),
        }
    }

    /// Pack into `25` bytes (`Everyday80` `K_4`) or `49` bytes (`Standard128` `K_8`).
    pub fn pack_for_tier(self, tier: SecurityTier, out: &mut [u8]) {
        match tier {
            SecurityTier::Everyday80 => {
                let mut acc = 0u128;
                let mut bits = 0u32;
                let mut pos = 0usize;
                for &v in &[self.0[0], self.0[2], self.0[4], self.0[6]] {
                    acc |= (v as u128) << bits;
                    bits += 49;
                    while bits >= 8 {
                        out[pos] = acc as u8;
                        pos += 1;
                        acc >>= 8;
                        bits -= 8;
                    }
                }
                if bits > 0 {
                    out[pos] = acc as u8;
                }
            }
            SecurityTier::Standard128 => {
                let mut acc = 0u128;
                let mut bits = 0u32;
                let mut pos = 0usize;
                for &v in &self.0 {
                    acc |= (v as u128) << bits;
                    bits += 49;
                    while bits >= 8 {
                        out[pos] = acc as u8;
                        pos += 1;
                        acc >>= 8;
                        bits -= 8;
                    }
                }
            }
        }
    }

    /// Unpack canonical `K_4` (`25 B`, rejecting non-zero trailing pad bits or `>= q_49`) or
    /// `K_8` (`49 B`, rejecting `>= q_49`).
    pub fn unpack_for_tier(tier: SecurityTier, bytes: &[u8]) -> Option<Self> {
        match tier {
            SecurityTier::Everyday80 => {
                if bytes.len() < K4_PACKED_BYTES {
                    return None;
                }
                let mut acc = 0u128;
                let mut bits = 0u32;
                let mut pos = 0usize;
                let mut limbs = [0u64; 4];
                for limb in &mut limbs {
                    while bits < 49 {
                        acc |= (bytes[pos] as u128) << bits;
                        pos += 1;
                        bits += 8;
                    }
                    let v = (acc as u64) & Q49_MASK;
                    if v >= Q49 {
                        return None;
                    }
                    *limb = v;
                    acc >>= 49;
                    bits -= 49;
                }
                // 4 trailing pad bits must be zero for canonical encoding.
                if acc != 0 {
                    return None;
                }
                Some(Self::from_k4(limbs))
            }
            SecurityTier::Standard128 => {
                if bytes.len() < K8_PACKED_BYTES {
                    return None;
                }
                let mut acc = 0u128;
                let mut bits = 0u32;
                let mut pos = 0usize;
                let mut limbs = [0u64; 8];
                for limb in &mut limbs {
                    while bits < 49 {
                        acc |= (bytes[pos] as u128) << bits;
                        pos += 1;
                        bits += 8;
                    }
                    let v = (acc as u64) & Q49_MASK;
                    if v >= Q49 {
                        return None;
                    }
                    *limb = v;
                    acc >>= 49;
                    bits -= 49;
                }
                Some(Self(limbs))
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Exact `R_{q_49} <-> K_8^{32}` subalgebra isomorphism & `O(256)` 16-pt radix-2 negacyclic CRT

/// Precomputed 16-point negacyclic CRT tables over `F_{q_49}` (`const`, zero runtime init).
struct Crt16Tables {
    w32_pows: [u64; 16],
    w32_inv_pows_div16: [u64; 16],
    fwd_stage_w: [[u64; 8]; 4],
    inv_stage_w: [[u64; 8]; 4],
    scale_dual: [[u64; 8]; 16],
    scale_even: [[u64; 8]; 16],
    scale_even_inv: [[u64; 8]; 16],
}

const BITREV4: [usize; 16] = [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15];

const CRT16: Crt16Tables = {
    let mut w32_pows = [0u64; 16];
    let mut w32_inv_pows_div16 = [0u64; 16];
    let mut cur = 1u64;
    let mut cur_inv = INV16_Q49;
    let mut q = 0usize;
    while q < 16 {
        w32_pows[q] = cur;
        w32_inv_pows_div16[q] = cur_inv;
        cur = fq49_mul(cur, W32_Q49);
        cur_inv = fq49_mul(cur_inv, W32_INV_Q49);
        q += 1;
    }

    let w16_inv = fq49_inv(W16_Q49);
    let mut fwd_stage_w = [[1u64; 8]; 4];
    let mut inv_stage_w = [[1u64; 8]; 4];
    let mut s = 0usize;
    while s < 4 {
        let half = 1usize << s;
        let step = (16 / (2 * half)) as u64;
        let wf = fq49_pow(W16_Q49, step);
        let wi = fq49_pow(w16_inv, step);
        let mut cf = 1u64;
        let mut ci = 1u64;
        let mut j = 0usize;
        while j < half {
            fwd_stage_w[s][j] = cf;
            inv_stage_w[s][j] = ci;
            cf = fq49_mul(cf, wf);
            ci = fq49_mul(ci, wi);
            j += 1;
        }
        s += 1;
    }

    // Odd inverses mod 16 for `(2m + 1) * s == 1 (mod 16)`:
    const INV_ODD16: [usize; 16] = [1, 11, 13, 7, 9, 3, 5, 15, 1, 11, 13, 7, 9, 3, 5, 15];
    let mut scale_dual = [[0u64; 8]; 16];
    let mut scale_even = [[0u64; 8]; 16];
    let mut scale_even_inv = [[0u64; 8]; 16];
    let mut m = 0usize;
    while m < 16 {
        let odd = 2 * m + 1;
        let sm = INV_ODD16[m];
        let t = (odd * sm - 1) / 16;
        let cm = if (t & 1) == 0 { 1u64 } else { W16_Q49 };
        let wm = fq49_pow(W32_Q49, odd as u64);
        let mut k = 0usize;
        while k < 8 {
            let q_exp = (sm * k) >> 3;
            let sc = fq49_mul(fq49_pow(cm, k as u64), fq49_pow(wm, q_exp as u64));
            scale_even[m][k] = sc;
            scale_dual[m][k] = if k == 0 { sc } else { fq49_mul(sc, W32_INV_Q49) };
            scale_even_inv[m][k] = fq49_inv(sc);
            k += 1;
        }
        m += 1;
    }

    Crt16Tables {
        w32_pows,
        w32_inv_pows_div16,
        fwd_stage_w,
        inv_stage_w,
        scale_dual,
        scale_even,
        scale_even_inv,
    }
};

/// The two 16-point transforms differ only in twiddles. Specializing
/// the four strides removes all fifteen unit-twiddle multiplications.
#[inline(never)]
fn dft16(a: &mut [u64; 16], twiddles: &[[u64; 8]; 4]) {
    #[inline(always)]
    fn pass<const HALF: usize>(a: &mut [u64;16], w: &[u64;8]) {
        for i in 0..(8 / HALF) {
            for j in 0..HALF {
                let k = i * (2 * HALF) + j;
                let u = a[k];
                let mut v = a[k + HALF];
                if j != 0 { v = fq49_mul(v, w[j]); }
                a[k] = fq49_add(u,v);
                a[k + HALF] = fq49_sub(u,v);
            }
        }
    }
    pass::<1>(a, &twiddles[0]);
    pass::<2>(a, &twiddles[1]);
    pass::<4>(a, &twiddles[2]);
    pass::<8>(a, &twiddles[3]);
}

/// Transform `u in R_{q_49}` into its `32` `K_8` coordinates (`out[2*m]` even, `out[2*m+1]` odd)
/// using `16` 4-stage butterflies (`272` butterfly products total; zero large stack buffers).
#[inline(never)]
pub fn ring_to_k8_coords(u: &[u64; DEG256], out: &mut [K8; 32]) {
    let mut r = 0usize;
    while r < 16 {
        let mut lane = [0u64; 16];
        let mut q = 0usize;
        while q < 16 {
            lane[BITREV4[q]] = fq49_mul(u[16 * q + r], CRT16.w32_pows[q]);
            q += 1;
        }
        dft16(&mut lane, &CRT16.fwd_stage_w);
        let parity = r & 1;
        let half_r = (r >> 1) as u8;
        let mut m = 0usize;
        while m < 16 {
            // Find `k` with `perm_even[m][k] == half_r`: since `p = (s_m * k) & 7`, `k = (odd_m * half_r) & 7`!
            let k = ((2 * m + 1) * (half_r as usize)) & 7;
            out[2 * m + parity].0[k] = fq49_mul(lane[m], CRT16.scale_even_inv[m][k]);
            m += 1;
        }
        r += 1;
    }
}

/// Transform an `F_{q_49}`-linear functional `h[0..256]` into its `32` `K_8` trace-dual coordinates
/// `ys[0..32]` so that `sum_{idx=0}^{31} coords(u)[idx] * ys[idx]` is `K_8`-linear (and `K_4`-linear
/// on even slots!) AND has constant term `== sum_c h[c] * u[c] (mod q_49)`.
#[inline(never)]
pub fn dual_k8_functional(h: &[u64; DEG256], ys: &mut [K8; 32]) {
    let mut r = 0usize;
    while r < 16 {
        let mut lane = [0u64; 16];
        let mut q = 0usize;
        while q < 16 {
            lane[BITREV4[q]] = fq49_mul(h[16 * q + r], CRT16.w32_inv_pows_div16[q]);
            q += 1;
        }
        dft16(&mut lane, &CRT16.inv_stage_w);
        let parity = r & 1;
        let half_r = r >> 1;
        let mut m = 0usize;
        while m < 16 {
            let k = ((2 * m + 1) * half_r) & 7;
            let dst_slot = (8 - k) & 7;
            ys[2 * m + parity].0[dst_slot] = fq49_mul(lane[m], CRT16.scale_dual[m][k]);
            m += 1;
        }
        r += 1;
    }
}

/// Reconstruct `u in R_{q_49}` from its `32` `K_8` coordinates (`k8_coords_to_ring(ring_to_k8_coords(u)) == u`).
#[inline(never)]
pub fn k8_coords_to_ring(coords: &[K8; 32], out: &mut [u64; DEG256]) {
    let mut r = 0usize;
    while r < 16 {
        let parity = r & 1;
        let half_r = r >> 1;
        let mut lane = [0u64; 16];
        let mut m = 0usize;
        while m < 16 {
            let k = ((2 * m + 1) * half_r) & 7;
            lane[BITREV4[m]] = fq49_mul(coords[2 * m + parity].0[k], CRT16.scale_even[m][k]);
            m += 1;
        }
        // Inverse 16-pt DFT: `u[16*q + r] = inv16 * sum_m slot[m][r] * w32^{-(2m+1)*q}`
        //                                 = (inv16 * w32^{-q}) * sum_m slot[m][r] * w16^{-m*q}.
        dft16(&mut lane, &CRT16.inv_stage_w);
        let mut q = 0usize;
        while q < 16 {
            out[16 * q + r] = fq49_mul(lane[q], CRT16.w32_inv_pows_div16[q]);
            q += 1;
        }
        r += 1;
    }
}

/// Evaluate `<coords_u, ys>` in `K_4` (even slots for `Everyday80`) or `K_8` (`Standard128`).
#[inline(never)]
pub fn dot_k8_32(coords_u: &[K8; 32], ys: &[K8; 32], tier: SecurityTier) -> K8 {
    let mut acc = K8::ZERO;
    let mut i = 0usize;
    while i < 32 {
        let p = coords_u[i].mul_k8(ys[i]);
        acc = acc.add(p);
        i += 1;
    }
    match tier {
        SecurityTier::Everyday80 => K8::from_k4(acc.to_k4()),
        SecurityTier::Standard128 => acc,
    }
}

/// Batch all `32` `K_8` coordinates of `u` using powers of `alpha in K` (`phi_alpha(u)`).
///
/// Notice: because `u_acc' = u_acc + c * u_fresh` in `R_{q_49}` and `r_sc in K^{v_rings}`,
/// `phi_alpha` is `K`-linear: `phi_alpha(embed(lam) * u) = lam * phi_alpha(u)`!
/// For `Everyday80` (`K_4`), projecting each coordinate `coords[i]` onto its even `K_4` slots
/// `even_k4(coords[i])` + odd `K_4` slots `odd_k4(coords[i])` (`64` `K_4`-coordinates!) is
/// `K_4`-linear and injective across all `256` `F_{q_49}` coordinates of `u`!
#[inline(never)]
pub fn phi_alpha_ring(coords: &[K8; 32], alpha: K8, tier: SecurityTier) -> K8 {
    match tier {
        SecurityTier::Standard128 => {
            // Horner evaluation `sum_{i=0}^{31} coords[i] * alpha^i` in `K_8` (`31` `K_8` muls).
            let mut acc = coords[31];
            let mut i = 31usize;
            while i > 0 {
                i -= 1;
                acc = acc.mul_k8(alpha).add(coords[i]);
            }
            acc
        }
        SecurityTier::Everyday80 => {
            // All `64` `K_4` coordinates of `R_{q_49}`: for each `i`, `even = [c0,c2,c4,c6]` and
            // `odd = [c1,c3,c5,c7]` are both `K_4`-linear projections (`63` `K_4` muls).
            let mut acc = K8::ZERO;
            let mut i = 32usize;
            while i > 0 {
                i -= 1;
                let odd = K8::from_k4([coords[i].0[1], coords[i].0[3], coords[i].0[5], coords[i].0[7]]);
                let even = K8::from_k4(coords[i].to_k4());
                acc = acc.mul_k4(alpha).add(odd);
                acc = acc.mul_k4(alpha).add(even);
            }
            acc
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Zero-dependency `#![no_std]` SHA-256 & Ethereum Keccak-256 + `Hash32` trait

/// Hash oracle mode for `TTRP-PikkuFold` Fiat-Shamir transcripts, commitment digests, and Merkle
/// bindings:
/// * `Sha256`: FIPS 180-4 SHA-256 (`SoftwareSha256` on host, `sol_sha256` syscall on Solana SBF).
/// * `Keccak256`: Ethereum-native 24-round `0x01`-padded `Keccak-f[1600]` (`SoftwareKeccak256` on
///   host, `30`-gas native `KECCAK256` opcode in Lean-emitted EVM `PikkuFoldVerifier.bin`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum PikkuFoldHashMode {
    #[default]
    Sha256 = 0,
    Keccak256 = 1,
}

impl PikkuFoldHashMode {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Sha256),
            1 => Some(Self::Keccak256),
            _ => None,
        }
    }

    /// Domain-separated 4-byte wire magic (`PKF1` for SHA-256, `PKFK` for Keccak-256).
    pub const fn proof_magic(self) -> [u8; 4] {
        match self {
            Self::Sha256 => PIKKUFOLD_PROOF_MAGIC,
            Self::Keccak256 => PIKKUFOLD_KECCAK_PROOF_MAGIC,
        }
    }

    /// Domain-separated Fiat-Shamir protocol banner so SHA-256 and Keccak-256 proofs never cross-verify.
    pub const fn fs_protocol_tag(self) -> &'static [u8] {
        match self {
            Self::Sha256 => b"dsig/ttrp-pikkufold/v1",
            Self::Keccak256 => b"dsig/ttrp-pikkufold-keccak/v1",
        }
    }
}

/// Pluggable 32-byte hash oracle (`SoftwareSha256` / `sol_sha256` on SBF, `SoftwareKeccak256` on EVM).
pub trait Hash32 {
    const MODE: PikkuFoldHashMode = PikkuFoldHashMode::Sha256;
    fn hash_slices(slices: &[&[u8]]) -> [u8; 32];
}

/// Pure `#![no_std]` FIPS 180-4 SHA-256 (zero external crate dependencies, bit-exact with `sol_sha256`).
pub struct SoftwareSha256;

/// Pure `#![no_std]` Ethereum Keccak-256 (`24`-round `0x01`-padded `Keccak-f[1600]`, bit-exact with
/// EVM `KECCAK256` opcode and `Jaune.Bytes.keccak`).
pub struct SoftwareKeccak256;

impl Hash32 for SoftwareKeccak256 {
    const MODE: PikkuFoldHashMode = PikkuFoldHashMode::Keccak256;

    #[inline(never)]
    fn hash_slices(slices: &[&[u8]]) -> [u8; 32] {
        let mut h = dsig_field::keccak::Keccak256::new();
        for &sl in slices {
            h.update(sl);
        }
        h.finalize()
    }
}

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[inline(never)]
fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    let mut i = 0usize;
    while i < 16 {
        w[i] = u32::from_be_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
        i += 1;
    }
    while i < 64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        i += 1;
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    let mut j = 0usize;
    while j < 64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[j]).wrapping_add(w[j]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        j += 1;
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

impl Hash32 for SoftwareSha256 {
    #[inline(never)]
    fn hash_slices(slices: &[&[u8]]) -> [u8; 32] {
        let mut state: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
            0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
        ];
        let mut block = [0u8; 64];
        let mut used = 0usize;
        let mut total_bytes = 0u64;
        for &sl in slices {
            total_bytes += sl.len() as u64;
            let mut off = 0usize;
            while off < sl.len() {
                let take = (64 - used).min(sl.len() - off);
                block[used..used + take].copy_from_slice(&sl[off..off + take]);
                used += take;
                off += take;
                if used == 64 {
                    sha256_compress(&mut state, &block);
                    used = 0;
                }
            }
        }
        block[used] = 0x80;
        used += 1;
        if used > 56 {
            let mut z = used;
            while z < 64 {
                block[z] = 0;
                z += 1;
            }
            sha256_compress(&mut state, &block);
            used = 0;
        }
        let mut z = used;
        while z < 56 {
            block[z] = 0;
            z += 1;
        }
        let bit_len = total_bytes * 8;
        block[56..64].copy_from_slice(&bit_len.to_be_bytes());
        sha256_compress(&mut state, &block);
        let mut out = [0u8; 32];
        let mut i = 0usize;
        while i < 8 {
            out[4 * i..4 * i + 4].copy_from_slice(&state[i].to_be_bytes());
            i += 1;
        }
        out
    }
}

/// Tier-parameterized Fiat-Shamir duplex transcript:
/// * `Everyday80`: 256-bit single-SHA256 state (`123.4b` BHT at `t = 2^40`).
/// * `Standard128`: **384-bit dual-SHA256 state** (`state[0..48]` updated by two domain-separated
///   SHA-256 calls -> **`179.4b` BHT QROM at `t = 2^64`**!).
pub struct FsTranscript<H: Hash32> {
    tier: SecurityTier,
    state: [u8; 48],
    counter: u64,
    buf: [u8; 32],
    used: usize,
    _h: core::marker::PhantomData<H>,
}

impl<H: Hash32> FsTranscript<H> {
    #[inline(never)]
    pub fn new(tier: SecurityTier, protocol: &[u8]) -> Self {
        let mut state = [0u8; 48];
        let h0 = H::hash_slices(&[b"dsig/pikkufold-fs/v1/lo", &[tier as u8], protocol]);
        state[..32].copy_from_slice(&h0);
        if tier == SecurityTier::Standard128 {
            let h1 = H::hash_slices(&[b"dsig/pikkufold-fs/v1/hi", &[tier as u8], protocol]);
            state[32..48].copy_from_slice(&h1[..16]);
        }
        Self {
            tier,
            state,
            counter: 0,
            buf: [0u8; 32],
            used: 32,
            _h: core::marker::PhantomData,
        }
    }

    #[inline(never)]
    pub fn absorb_tagged(&mut self, tag: u8, data: &[u8]) {
        let len_le = (data.len() as u32).to_le_bytes();
        let st_len = if self.tier == SecurityTier::Standard128 { 48 } else { 32 };
        let h0 = H::hash_slices(&[&[b'A', tag, 0], &self.state[..st_len], &len_le, data]);
        if self.tier == SecurityTier::Standard128 {
            let h1 = H::hash_slices(&[&[b'A', tag, 1], &self.state[..st_len], &len_le, data]);
            self.state[..32].copy_from_slice(&h0);
            self.state[32..48].copy_from_slice(&h1[..16]);
        } else {
            self.state[..32].copy_from_slice(&h0);
        }
        self.counter = 0;
        self.used = 32;
    }

    #[inline(never)]
    pub fn next_u64(&mut self) -> u64 {
        if self.used >= 32 {
            let st_len = if self.tier == SecurityTier::Standard128 { 48 } else { 32 };
            let ctr = self.counter.to_le_bytes();
            self.buf = H::hash_slices(&[b"S", &self.state[..st_len], &ctr]);
            self.counter += 1;
            self.used = 0;
        }
        let v = u64::from_le_bytes([
            self.buf[self.used],
            self.buf[self.used + 1],
            self.buf[self.used + 2],
            self.buf[self.used + 3],
            self.buf[self.used + 4],
            self.buf[self.used + 5],
            self.buf[self.used + 6],
            self.buf[self.used + 7],
        ]);
        self.used += 8;
        v
    }

    #[inline(never)]
    pub fn challenge_fq49(&mut self) -> u64 {
        loop {
            let v = self.next_u64() & Q49_MASK;
            if v < Q49 {
                return v;
            }
        }
    }

    #[inline(never)]
    pub fn challenge_k(&mut self) -> K8 {
        match self.tier {
            SecurityTier::Everyday80 => K8::from_k4([
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
            ]),
            SecurityTier::Standard128 => K8([
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
                self.challenge_fq49(),
            ]),
        }
    }

    #[inline(never)]
    pub fn squeeze_32(&mut self, domain: &[u8]) -> [u8; 32] {
        let st_len = if self.tier == SecurityTier::Standard128 { 48 } else { 32 };
        let ctr = self.counter.to_le_bytes();
        self.counter += 1;
        H::hash_slices(&[b"D", domain, &self.state[..st_len], &ctr])
    }
}

// ---------------------------------------------------------------------------------------------
// Deterministic `C_{80,0}` Challenge Sampler & Exact `i64` Q16 Spectral-Norm Checker (`||c||_op <= 18`)

/// Sparse ternary challenge `c in C_{80,0} ⊂ Z_{q_49}[X] / (X^256 + 1)` (`80` distinct indices
/// with signs in `{-1, +1}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chal256 {
    pub indices: [u8; CHAL256_WEIGHT],
    pub pos: [bool; CHAL256_WEIGHT],
}

impl Chal256 {
    /// Deterministically sample a `C_{80,0}` challenge from `(seed, trial)` using Fisher-Yates
    /// without bias (exactly `80` distinct indices in `0..256` and `80` unbiased signs).
    #[inline(never)]
    pub fn sample<H: Hash32>(seed: &[u8; 32], trial: u8) -> Self {
        let mut perm = [0u8; DEG256];
        let mut i = 0usize;
        while i < DEG256 {
            perm[i] = i as u8;
            i += 1;
        }
        let mut indices = [0u8; CHAL256_WEIGHT];
        let mut pos = [false; CHAL256_WEIGHT];
        let mut blk_idx = 0u32;
        let mut blk = H::hash_slices(&[b"dsig/c80/v1", seed, &[trial], &blk_idx.to_le_bytes()]);
        let mut boff = 0usize;

        let next_u16 = |blk: &mut [u8; 32], boff: &mut usize, blk_idx: &mut u32| -> u16 {
            if *boff + 2 > 32 {
                *blk_idx += 1;
                *blk = H::hash_slices(&[b"dsig/c80/v1", seed, &[trial], &blk_idx.to_le_bytes()]);
                *boff = 0;
            }
            let v = u16::from_le_bytes([blk[*boff], blk[*boff + 1]]);
            *boff += 2;
            v
        };

        let mut k = 0usize;
        while k < CHAL256_WEIGHT {
            let rem = (DEG256 - k) as u16;
            let limit = (u16::MAX / rem) * rem;
            let r = loop {
                let cand = next_u16(&mut blk, &mut boff, &mut blk_idx);
                if cand < limit {
                    break (cand % rem) as usize;
                }
            };
            let pick = k + r;
            let tmp = perm[k];
            perm[k] = perm[pick];
            perm[pick] = tmp;
            indices[k] = perm[k];
            k += 1;
        }
        // Unbiased signs from 10 fresh bytes (`80` bits).
        let sign_blk = H::hash_slices(&[b"dsig/c80/signs/v1", seed, &[trial]]);
        let mut s = 0usize;
        while s < CHAL256_WEIGHT {
            pos[s] = ((sign_blk[s >> 3] >> (s & 7)) & 1) == 1;
            s += 1;
        }
        Self { indices, pos }
    }

    /// Exact maximum squared Q16 spectral magnitude `max_{j in 0..128} |c_q16(zeta_{512}^{2j+1})|^2`.
    #[inline(never)]
    pub fn max_op_norm_sq_q16(&self) -> i64 {
        // Pair odd exponents t and 256-t: the second value is the
        // conjugate of the difference of the even and odd parts at t.
        // The integer cosine table has these same exact symmetries.
        const ROOTS: [(i32, i32); 512] = {
            let mut roots = [(0, 0); 512];
            let mut i = 0;
            while i < 512 {
                roots[i] = (cos_q16(i) as i32, sin_q16(i) as i32);
                i += 1;
            }
            roots
        };
        let mut exps = [0usize; CHAL256_WEIGHT];
        let mut even = 0;
        let mut odd = CHAL256_WEIGHT;
        for (&idx, &positive) in self.indices.iter().zip(&self.pos) {
            // Adding 256 negates every odd power and preserves parity.
            let exp = idx as usize + if positive { 0 } else { 256 };
            if idx & 1 == 0 {
                exps[even] = exp;
                even += 1;
            } else {
                odd -= 1;
                exps[odd] = exp;
            }
        }
        let mut max_sq = 0;
        for j in 0..64 {
            let sum = |indices: &[usize]| {
                let (mut re, mut im) = (0i64, 0i64);
                for &i in indices {
                    let (x,y) = ROOTS[(i * (2 * j + 1)) & 511];
                    re += x as i64;
                    im += y as i64;
                }
                (re, im)
            };
            let (a,b) = sum(&exps[..even]);
            let (c,d) = sum(&exps[even..]);
            // max(|u+v|², |u-v|²) = |u|² + |v|² + 2|u.v|.
            max_sq = max_sq.max(a*a + b*b + c*c + d*d + 2*(a*c+b*d).abs());
        }
        max_sq
    }

    /// Exact float-free check certifying `||c||_op <= 18.0` across all 256 primitive 512th roots.
    #[inline(always)]
    pub fn check_op_norm_le_18_q16(&self) -> bool {
        self.max_op_norm_sq_q16() <= OP18_Q16_MAX_SQ
    }

    /// 64-trial rejection sampler returning `(trial_nonce, chal)` with `||chal||_op <= 18.0`.
    pub fn sample_rejected_op18<H: Hash32>(seed: &[u8; 32]) -> Option<(u8, Self)> {
        let mut trial = 0u8;
        while trial < CHAL256_MAX_TRIALS {
            let c = Self::sample::<H>(seed, trial);
            if c.check_op_norm_le_18_q16() {
                return Some((trial, c));
            }
            trial += 1;
        }
        None
    }
}

// ---------------------------------------------------------------------------------------------
// Deployed `PikkuFoldParams` (mirrored 1-for-1 in `lean/Dsig/Crypto/PikkuFoldSound.lean`)

/// Random-projection structure for the `O(log N)` norm check.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ProjectionMode {
    /// Tensor-Train Random Projection (`TTRP 2026/2146`, 4-bit TT cores, `S_JL = 1024`).
    #[default]
    Ttrp = 0,
    /// 3-Layer Local Random Projection (`PikkuFold 2026/1809`, `S_JL = 32`, enables `kappa = 4`
    /// even at `Standard128`!).
    Lrp3Layer = 1,
}

impl ProjectionMode {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Ttrp),
            1 => Some(Self::Lrp3Layer),
            _ => None,
        }
    }

    pub const fn jl_slack(self) -> u64 {
        match self {
            // Both `Ttrp` and `Lrp3Layer` currently execute the TTRP Kronecker-TT projection
            // path (`eval_ttrp_ring_mle`), so both MUST size Module-SIS rank `kappa` with TTRP's
            // sound extraction slack `S_JL = 1024` (`kappa = 6` at `v_rings = 20`, never
            // under-sizing `kappa = 4` on a TTRP execution path!).
            Self::Ttrp | Self::Lrp3Layer => 1024,
        }
    }
}

pub const J_COEFF_ROWS: usize = 32;
pub const MAX_V_RINGS: usize = 20; // N = 2^20 * 256 = 2^28 weights
pub const MAX_G_GROUPS: usize = 17; // m_JL = 17 * 32 = 544
pub const MAX_N_TRACE: usize = 6;
pub const MAX_KAPPA: usize = 6;
pub const PIKKUFOLD_PROOF_MAGIC: [u8; 4] = *b"PKF1";
pub const PIKKUFOLD_KECCAK_PROOF_MAGIC: [u8; 4] = *b"PKFK";
pub const PIKKUFOLD_PROOF_HDR_LEN: usize = 64;
pub const PIKKUFOLD_ACC_MAGIC: [u8; 4] = *b"PKA1";

/// Concrete deployed parameters for `TTRP-PikkuFold` over `Z_{q_49}[X] / (X^256 + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PikkuFoldParams {
    pub tier: SecurityTier,
    pub proj_mode: ProjectionMode,
    pub hash_mode: PikkuFoldHashMode,
    pub v_rings: u8,
    pub kappa: u8,
    pub g_groups: u8,
    pub n_trace: u8,
    pub t_max: u16,
    pub op_bound: u16,
    pub b_fresh: u64,
}

impl PikkuFoldParams {
    /// Storage for the two dense, fresh sumcheck tables alone. Excludes
    /// equality tables, folding temporaries and both witnesses.
    pub const fn dense_fresh_table_bytes(&self) -> usize {
        2 * self.n_trace as usize * (1usize << self.v_rings) * core::mem::size_of::<K8>()
    }

    /// The **`Everyday80`** profile (`delta_0 <= 1.0045`, `m_JL = 320`,
    /// `K_4` `196b`, `256b` FS, `>= 80b` quantum Core-SVP & QROM).
    /// At `v_rings = 20` (`N = 2^28` ternary weights): `kappa = 4`, `5,580 B` (`5.45 KiB`) proof.
    pub const fn everyday80(v_rings: u8) -> Self {
        Self::build(SecurityTier::Everyday80, ProjectionMode::Ttrp, v_rings, 64)
    }

    /// Post-quantum / QROM-128 reference profile: **`Standard128`** (`delta_0 <= 1.003409`,
    /// `beta >= 499`, `>= 128.2b` CL21 quantum Core-SVP, `m_JL = 544`, `K_8` `392b`, `384b` FS).
    /// At `v_rings = 20` (`N = 2^28` ternary weights): `kappa = 6` (`delta_0 = 1.00285`),
    /// `7,630 B` (`7.45 KiB`) fold proof (`< 9.7 KiB` combined with `BPS2-QROM`).
    pub const fn standard128(v_rings: u8) -> Self {
        Self::build(SecurityTier::Standard128, ProjectionMode::Ttrp, v_rings, 64)
    }

    /// `Standard128` with `Lrp3Layer` tag sized with TTRP's sound `S_JL = 1024` (`kappa = 6` at
    /// `N = 2^28`, `kappa = 4` for `v_rings <= 12`, `>= 128.2b` CL21 quantum Core-SVP).
    pub const fn standard128_lrp(v_rings: u8) -> Self {
        Self::build(SecurityTier::Standard128, ProjectionMode::Lrp3Layer, v_rings, 64)
    }

    /// EVM-native Keccak-256 `Everyday80` profile (`PKFK`).
    pub const fn everyday80_keccak(v_rings: u8) -> Self {
        Self::build_with_hash(
            SecurityTier::Everyday80,
            ProjectionMode::Ttrp,
            PikkuFoldHashMode::Keccak256,
            v_rings,
            64,
        )
    }

    /// EVM-native Keccak-256 `Standard128` TTRP profile (`>= 128.2b` quantum Core-SVP, `PKFK`).
    pub const fn standard128_keccak(v_rings: u8) -> Self {
        Self::build_with_hash(
            SecurityTier::Standard128,
            ProjectionMode::Ttrp,
            PikkuFoldHashMode::Keccak256,
            v_rings,
            64,
        )
    }

    /// EVM-native Keccak-256 `Standard128` LRP-tagged profile sized with TTRP's sound `S_JL = 1024`
    /// (`kappa = 4` for `v_rings <= 12`, `kappa = 6` at `N = 2^28`, `>= 128.2b` QROM/SVP, `PKFK`).
    pub const fn standard128_lrp_keccak(v_rings: u8) -> Self {
        Self::build_with_hash(
            SecurityTier::Standard128,
            ProjectionMode::Lrp3Layer,
            PikkuFoldHashMode::Keccak256,
            v_rings,
            64,
        )
    }

    /// Construct exact deterministic `LEASH`-safe parameters for `(tier, proj_mode, v_rings, t_max)`
    /// using the default Solana SHA-256 hash mode.
    pub const fn build(
        tier: SecurityTier,
        proj_mode: ProjectionMode,
        v_rings: u8,
        t_max: u16,
    ) -> Self {
        Self::build_with_hash(tier, proj_mode, PikkuFoldHashMode::Sha256, v_rings, t_max)
    }

    /// Construct exact deterministic `LEASH`-safe parameters for `(tier, proj_mode, hash_mode, v_rings, t_max)`.
    pub const fn build_with_hash(
        tier: SecurityTier,
        proj_mode: ProjectionMode,
        hash_mode: PikkuFoldHashMode,
        v_rings: u8,
        t_max: u16,
    ) -> Self {
        assert!(v_rings >= 1 && (v_rings as usize) <= MAX_V_RINGS);
        assert!(t_max >= 1);
        // Honest ternary `l_2` bound `sqrt(2^(v_rings + 8))` rounded up.
        let total_bits = (v_rings as u32) + 8;
        let b_fresh = 1u64 << total_bits.div_ceil(2);
        let op_bound = CHAL256_OP_BOUND;
        // Worst-case deterministic `LEASH`-safe accumulated norm over `t_max` folds:
        // `B_acc_max = t_max * op_bound * b_fresh`, extracted SIS collision:
        // `beta_sis = 2 * S_JL * B_acc_max`.
        let max_b_acc = (t_max as u128) * (op_bound as u128) * (b_fresh as u128);
        let beta_sis = 2u128 * (proj_mode.jl_slack() as u128) * max_b_acc;
        let beta_sq = beta_sis * beta_sis;
        let kappa = sis_rank_pow2_for_tier(beta_sq, DEG256, Q49_LOG2_X100, 4, tier) as u8;
        let (g_groups, n_trace) = match tier {
            SecurityTier::Everyday80 => (10u8, 4u8),
            SecurityTier::Standard128 => (17u8, 6u8),
        };
        Self {
            tier,
            proj_mode,
            hash_mode,
            v_rings,
            kappa,
            g_groups,
            n_trace,
            t_max,
            op_bound,
            b_fresh,
        }
    }

    pub const fn m_jl(&self) -> usize {
        (self.g_groups as usize) * J_COEFF_ROWS
    }

    pub const fn ext_bytes(&self) -> usize {
        match self.tier {
            SecurityTier::Everyday80 => K4_PACKED_BYTES,
            SecurityTier::Standard128 => K8_PACKED_BYTES,
        }
    }

    pub const fn fs_bits(&self) -> u16 {
        match self.tier {
            SecurityTier::Everyday80 => 256,
            SecurityTier::Standard128 => 384,
        }
    }

    /// Exact worst-case deterministic accumulated `l_2` ceiling across `t_max` epochs.
    pub const fn max_b_acc(&self) -> u64 {
        (self.t_max as u64) * (self.op_bound as u64) * self.b_fresh
    }

    /// Exact extracted two-transcript Module-SIS norm `beta_sis = 2 * S_JL * max_b_acc`.
    pub const fn extracted_beta_sis(&self) -> u128 {
        2u128 * (self.proj_mode.jl_slack() as u128) * (self.max_b_acc() as u128)
    }

    /// Packed byte length of one commitment `cm in R_{q_49}^kappa`.
    pub const fn cm_packed_bytes(&self) -> usize {
        (self.kappa as usize) * RING256_Q49_BYTES
    }

    /// Exact wire byte length of one `PKF1` epoch fold proof.
    pub const fn proof_wire_bytes(&self) -> usize {
        PIKKUFOLD_PROOF_HDR_LEN
            + (self.n_trace as usize) * self.ext_bytes()
            + (self.v_rings as usize) * 2 * self.ext_bytes()
            + self.m_jl() * 4
            + 2 * RING256_Q49_BYTES
    }

    /// Canonical 16-byte descriptor bound into Fiat-Shamir transcripts.
    pub const fn descriptor_bytes(&self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0] = self.tier as u8;
        out[1] = self.proj_mode as u8;
        out[2] = self.v_rings;
        out[3] = self.kappa;
        out[4] = self.g_groups;
        out[5] = self.n_trace;
        let tm = self.t_max.to_le_bytes();
        out[6] = tm[0];
        out[7] = tm[1];
        let bf = self.b_fresh.to_le_bytes();
        out[8] = bf[0];
        out[9] = bf[1];
        out[10] = bf[2];
        out[11] = bf[3];
        out[12] = bf[4];
        out[13] = bf[5];
        out[14] = bf[6];
        out[15] = bf[7];
        out
    }
}

// ---------------------------------------------------------------------------------------------
// Zero-Alloc Solana PDA Accumulator Layout (`PKA1`, `14.2 KiB` Everyday80 / `18.3 KiB` Standard128)

pub const PKA_OFF_MAGIC: usize = 0; // 4 B
pub const PKA_OFF_TIER: usize = 4; // 1 B
pub const PKA_OFF_PROJ_MODE: usize = 5; // 1 B
pub const PKA_OFF_V_RINGS: usize = 6; // 1 B
pub const PKA_OFF_KAPPA: usize = 7; // 1 B
pub const PKA_OFF_T_MAX: usize = 8; // 2 B
pub const PKA_OFF_DECIDER_READY: usize = 10; // 1 B (1 once decider checkpoint applied)
pub const PKA_OFF_RESERVED: usize = 11; // 1 B
pub const PKA_OFF_EPOCH_COUNT: usize = 12; // 4 B (u32)
pub const PKA_OFF_DECIDER_WINDOWS: usize = 16; // 4 B (u32 completed periodic decider windows)
pub const PKA_OFF_HASH_MODE: usize = 20; // 1 B (0 = Sha256, 1 = Keccak256; bytes 21..24 zeroed)
pub const PKA_OFF_B_ACC: usize = 24; // 8 B (u64 deterministic LEASH-safe norm ceiling)
pub const PKA_OFF_AUTHORITY: usize = 32; // 32 B
pub const PKA_OFF_CRS_SEED: usize = 64; // 32 B
pub const PKA_OFF_LAST_BPS2_BIND: usize = 96; // 32 B (chained BPS2 session/eval binding digest)
pub const PKA_OFF_DECIDER_DIGEST: usize = 128; // 32 B ([CDHZ25] straight-line periodic decider digest)
pub const PKA_OFF_R_ACC: usize = 160; // 20 * 49 = 980 B (current evaluation point in K^{v_rings})
pub const PKA_OFF_U_ACC: usize = 1140; // 256 * 8 = 2048 B (unpacked u_acc in R_{q_49} for 0-unpack folding)
pub const PKA_OFF_CM_ACC: usize = 3188; // kappa * 256 * 8 B (8,192 B for kappa=4; 12,288 B for kappa=6)

/// Exact PDA byte size for a `PKA1` epoch accumulator:
/// * `Everyday80` (`kappa = 4`): `3,188 + 8,192 + 3,072 (scratch) = 14,452 B` (`14.1 KiB` < `18 KiB`!).
/// * `Standard128` (`kappa = 6`): `3,188 + 12,288 + 3,072 (scratch) = 18,548 B` (`18.1 KiB` < `24 KiB`!).
/// (Includes `3,072 B` scratch tail so SBF verification uses `0 B` heap and `< 2 KiB` per stack frame!)
pub const fn pka_state_bytes(kappa: usize) -> usize {
    PKA_OFF_CM_ACC + kappa * DEG256 * 8 + 3072
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PikkuFoldError {
    AccountTooSmall,
    CorruptState,
    InvalidParams,
    InvalidProof,
    NonCanonicalField,
    CmFreshDigestMismatch,
    EpochMismatch,
    EpochCapExceeded,
    JlNormExceeded,
    TraceConstantMismatch,
    SumcheckBoundaryMismatch,
    ChallengeOpNormExceeded,
    DeciderDigestMismatch,
}

/// Initialize a fresh zeroed `PKA1` epoch accumulator account (zero allocations).
#[inline(never)]
pub fn init_pka_state(
    state: &mut [u8],
    authority: &[u8; 32],
    crs_seed: &[u8; 32],
    params: PikkuFoldParams,
) -> Result<(), PikkuFoldError> {
    let need = pka_state_bytes(params.kappa as usize);
    if state.len() < need {
        return Err(PikkuFoldError::AccountTooSmall);
    }
    if state[..4] != [0; 4] {
        return Err(PikkuFoldError::CorruptState);
    }
    if params.v_rings == 0
        || (params.v_rings as usize) > MAX_V_RINGS
        || params.kappa == 0
        || (params.kappa as usize) > MAX_KAPPA
        || params.t_max == 0
    {
        return Err(PikkuFoldError::InvalidParams);
    }
    state[PKA_OFF_MAGIC..PKA_OFF_MAGIC + 4].copy_from_slice(&PIKKUFOLD_ACC_MAGIC);
    state[PKA_OFF_TIER] = params.tier as u8;
    state[PKA_OFF_PROJ_MODE] = params.proj_mode as u8;
    state[PKA_OFF_V_RINGS] = params.v_rings;
    state[PKA_OFF_KAPPA] = params.kappa;
    state[PKA_OFF_T_MAX..PKA_OFF_T_MAX + 2].copy_from_slice(&params.t_max.to_le_bytes());
    state[PKA_OFF_DECIDER_READY] = 0;
    state[PKA_OFF_RESERVED] = 0;
    state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4].copy_from_slice(&0u32.to_le_bytes());
    state[PKA_OFF_DECIDER_WINDOWS..PKA_OFF_DECIDER_WINDOWS + 4].copy_from_slice(&0u32.to_le_bytes());
    state[PKA_OFF_HASH_MODE] = params.hash_mode as u8;
    state[PKA_OFF_HASH_MODE + 1..PKA_OFF_B_ACC].fill(0);
    state[PKA_OFF_B_ACC..PKA_OFF_B_ACC + 8].copy_from_slice(&0u64.to_le_bytes());
    state[PKA_OFF_AUTHORITY..PKA_OFF_AUTHORITY + 32].copy_from_slice(authority);
    state[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32].copy_from_slice(crs_seed);
    state[PKA_OFF_LAST_BPS2_BIND..PKA_OFF_LAST_BPS2_BIND + 32].fill(0);
    state[PKA_OFF_DECIDER_DIGEST..PKA_OFF_DECIDER_DIGEST + 32].fill(0);
    // `r_acc`, `u_acc`, and `cm_acc` start zeroed (representing `w_acc = 0`).
    state[PKA_OFF_R_ACC..need].fill(0);
    Ok(())
}

/// Read the validated [`PikkuFoldParams`] stored inside an initialized `PKA1` account.
pub fn read_pka_params(state: &[u8]) -> Result<PikkuFoldParams, PikkuFoldError> {
    if state.len() < PKA_OFF_CM_ACC || state[..4] != PIKKUFOLD_ACC_MAGIC {
        return Err(PikkuFoldError::CorruptState);
    }
    let tier = SecurityTier::from_u8(state[PKA_OFF_TIER]).ok_or(PikkuFoldError::CorruptState)?;
    let proj_mode =
        ProjectionMode::from_u8(state[PKA_OFF_PROJ_MODE]).ok_or(PikkuFoldError::CorruptState)?;
    let hash_mode =
        PikkuFoldHashMode::from_u8(state[PKA_OFF_HASH_MODE]).ok_or(PikkuFoldError::CorruptState)?;
    let v_rings = state[PKA_OFF_V_RINGS];
    let t_max = u16::from_le_bytes([state[PKA_OFF_T_MAX], state[PKA_OFF_T_MAX + 1]]);
    if v_rings == 0 || (v_rings as usize) > MAX_V_RINGS || t_max == 0 {
        return Err(PikkuFoldError::CorruptState);
    }
    let params = PikkuFoldParams::build_with_hash(tier, proj_mode, hash_mode, v_rings, t_max);
    if state[PKA_OFF_KAPPA] != params.kappa || state.len() < pka_state_bytes(params.kappa as usize) {
        return Err(PikkuFoldError::CorruptState);
    }
    Ok(params)
}

/// Digest of the current accumulated commitment `cm_acc` inside `state` (used to bind FS transcripts
/// and `[CDHZ25]` periodic decider checkpoints).
#[inline(never)]
pub fn pka_cm_acc_digest<H: Hash32>(state: &[u8], kappa: usize) -> [u8; 32] {
    let end = PKA_OFF_CM_ACC + kappa * DEG256 * 8;
    let windows = &state[PKA_OFF_DECIDER_WINDOWS..PKA_OFF_DECIDER_WINDOWS + 4];
    if windows == [0; 4] {
        // Genesis also serves the independent single-fold EVM envelope.
        return H::hash_slices(&[b"dsig/pka-cm-acc/v1", &state[PKA_OFF_CM_ACC..end]]);
    }
    // Epoch numbers restart at zero. Carry the previous checkpoint into
    // every challenge, pre-mutation state check and published receipt.
    H::hash_slices(&[
        b"dsig/pka-cm-acc/window/v1", windows,
        &state[PKA_OFF_DECIDER_DIGEST..PKA_OFF_R_ACC], &state[PKA_OFF_CM_ACC..end],
    ])
}

/// Digest of the current accumulated evaluation `u_acc` inside `state`.
#[inline(never)]
pub fn pka_u_acc_digest<H: Hash32>(state: &[u8]) -> [u8; 32] {
    H::hash_slices(&[b"dsig/pka-u-acc/v1", &state[PKA_OFF_U_ACC..PKA_OFF_U_ACC + DEG256 * 8]])
}

/// Direct, non-succinct check at the checkpoint authority. Supply the
/// actual program state and **private** accumulated integer opening.
/// Reconstruct the seeded CRS, exact norm and the polynomial evaluation
/// at the recorded point. The digest identifies the verified statement
/// and must only be authorized by the party that ran this check. SBF does
/// not see the opening and cannot infer that policy from a digest.
#[cfg(feature = "alloc")]
pub fn verify_checkpoint_opening<H: Hash32>(
    state: &[u8],
    opening: &[[i64; DEG256]],
) -> Result<[u8; 32], PikkuFoldError> {
    use crate::radix8_ajtai::{Radix8AjtaiCrs, Radix8Modulus, negacyclic_mul_256_q49};

    let p = read_pka_params(state)?;
    let epochs = u32::from_le_bytes(state[PKA_OFF_EPOCH_COUNT..PKA_OFF_DECIDER_WINDOWS].try_into().unwrap());
    let bound = u64::from_le_bytes(state[PKA_OFF_B_ACC..PKA_OFF_AUTHORITY].try_into().unwrap());
    if epochs == 0 || epochs > p.t_max as u32 || state[PKA_OFF_RESERVED] != 0 {
        return Err(PikkuFoldError::EpochMismatch);
    }
    let rings = 1usize << p.v_rings;
    if H::MODE != p.hash_mode || opening.len() != rings || bound > p.max_b_acc() {
        return Err(PikkuFoldError::InvalidParams);
    }
    let mut remaining = (bound as u128).pow(2);
    for x in opening.iter().flatten() {
        remaining = remaining.checked_sub((x.unsigned_abs() as u128).pow(2))
            .ok_or(PikkuFoldError::JlNormExceeded)?;
    }
    let seed = state[PKA_OFF_CRS_SEED..PKA_OFF_LAST_BPS2_BIND].try_into().unwrap();
    for (r, seed) in Radix8AjtaiCrs::row_seeds(seed, p.kappa as usize).into_iter().enumerate() {
        let mut sum = [0; DEG256];
        let row = Radix8AjtaiCrs::sample_row(Radix8Modulus::Q49, rings, seed);
        for (a, w) in row.zip(opening) {
            let product = negacyclic_mul_256_q49(&a, &w.map(fq49_from_i64));
            for (s, v) in sum.iter_mut().zip(product) {
                *s = fq49_add(*s, v);
            }
        }
        let mut stored = [0; DEG256];
        read_ring_u64s_from_state(state, PKA_OFF_CM_ACC + 8 * DEG256 * r, &mut stored);
        if sum != stored {
            return Err(PikkuFoldError::DeciderDigestMismatch);
        }
    }
    let mut point = [K8::ZERO; MAX_V_RINGS];
    for (i, r) in point[..p.v_rings as usize].iter_mut().enumerate() {
        let at = PKA_OFF_R_ACC + i * p.ext_bytes();
        *r = K8::unpack_for_tier(p.tier, &state[at..at + p.ext_bytes()])
            .ok_or(PikkuFoldError::CorruptState)?;
    }
    let mut total = [K8::ZERO; 32];
    for (i, w) in opening.iter().enumerate() {
        let mut eq = K8::ONE;
        for (bit, &r) in point[..p.v_rings as usize].iter().enumerate() {
            let v = if i >> bit & 1 == 0 { K8::ONE.sub(r) } else { r };
            eq = eq.mul_for_tier(v, p.tier);
        }
        let mut coords = [K8::ZERO; 32];
        ring_to_k8_coords(&w.map(fq49_from_i64), &mut coords);
        for (sum, x) in total.iter_mut().zip(coords) {
            // The witness can have odd coordinates even on K4.
            *sum = sum.add(x.mul_k8(eq));
        }
    }
    let mut stored = [0; DEG256];
    let mut expected = [0; DEG256];
    read_ring_u64s_from_state(state, PKA_OFF_U_ACC, &mut stored);
    k8_coords_to_ring(&total, &mut expected);
    if expected != stored {
        return Err(PikkuFoldError::SumcheckBoundaryMismatch);
    }
    let end = PKA_OFF_CM_ACC + p.kappa as usize * DEG256 * 8;
    Ok(H::hash_slices(&[b"dsig/pikkufold-direct-opening/v1", &state[..end]]))
}

/// Record an externally authorized checkpoint and reset the current window.
/// This function checks the expected accumulator, **not** the supplied
/// proof digest. The SBF entrypoint authenticates the authority only.
#[inline(never)]
pub fn apply_periodic_decider<H: Hash32>(
    state: &mut [u8],
    expected_cm_digest: &[u8; 32],
    decider_proof_digest: &[u8; 32],
) -> Result<(), PikkuFoldError> {
    let params = read_pka_params(state)?;
    if params.hash_mode != H::MODE {
        return Err(PikkuFoldError::InvalidParams);
    }
    let epoch_count = u32::from_le_bytes([
        state[PKA_OFF_EPOCH_COUNT],
        state[PKA_OFF_EPOCH_COUNT + 1],
        state[PKA_OFF_EPOCH_COUNT + 2],
        state[PKA_OFF_EPOCH_COUNT + 3],
    ]);
    if epoch_count == 0 {
        return Err(PikkuFoldError::EpochMismatch);
    }
    let cm_dig = pka_cm_acc_digest::<H>(state, params.kappa as usize);
    if &cm_dig != expected_cm_digest {
        return Err(PikkuFoldError::DeciderDigestMismatch);
    }
    let windows = u32::from_le_bytes([
        state[PKA_OFF_DECIDER_WINDOWS],
        state[PKA_OFF_DECIDER_WINDOWS + 1],
        state[PKA_OFF_DECIDER_WINDOWS + 2],
        state[PKA_OFF_DECIDER_WINDOWS + 3],
    ])
    .checked_add(1).ok_or(PikkuFoldError::EpochCapExceeded)?;
    // Commit the state being retired, including the domain, evaluation,
    // norm, last external binding and prior checkpoint. Exclude scratch.
    let new_digest = H::hash_slices(&[
        b"dsig/pikkufold-checkpoint/v2",
        &state[..PKA_OFF_CM_ACC],
        &cm_dig,
        decider_proof_digest,
    ]);
    state[PKA_OFF_DECIDER_DIGEST..PKA_OFF_DECIDER_DIGEST + 32].copy_from_slice(&new_digest);
    state[PKA_OFF_DECIDER_WINDOWS..PKA_OFF_DECIDER_WINDOWS + 4].copy_from_slice(&windows.to_le_bytes());
    state[PKA_OFF_DECIDER_READY] = 1;
    state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4].copy_from_slice(&0u32.to_le_bytes());
    state[PKA_OFF_B_ACC..PKA_OFF_B_ACC + 8].copy_from_slice(&0u64.to_le_bytes());
    let cm_end = PKA_OFF_CM_ACC + (params.kappa as usize) * DEG256 * 8;
    state[PKA_OFF_R_ACC..cm_end].fill(0);
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Deterministic `TTRP` / `LRP` Projection Specification (`Pi_ring ⊗ H_coeff`)

/// Commit a ternary witness to a row sampled with
/// `Radix8AjtaiCrs::sample_ring_rows(Q49, ...)`. Use the sparse ternary
/// kernel in bounded batches instead of expanding the full byte matrix.
#[cfg(feature = "alloc")]
pub fn commit_ternary_row(
    row: &[[u64; DEG256]], witness: &[i8],
) -> Result<[u64; DEG256], PikkuFoldError> {
    if witness.len() != row.len() * DEG256 {
        return Err(PikkuFoldError::InvalidParams);
    }
    let mut result = [0; DEG256];
    let mut indices = [0; CHAL256_WEIGHT];
    let mut signs = [false; CHAL256_WEIGHT];
    for (poly, values) in row.iter().zip(witness.chunks_exact(DEG256)) {
        let mut n = 0;
        for (i, &v) in values.iter().enumerate() {
            if v == 0 { continue; }
            if v != 1 && v != -1 { return Err(PikkuFoldError::InvalidParams); }
            indices[n] = i as u8;
            signs[n] = v > 0;
            n += 1;
            if n == CHAL256_WEIGHT {
                negacyclic_add_sparse_ternary_q49(&mut result, poly, &indices, &signs);
                n = 0;
            }
        }
        if n > 0 {
            negacyclic_add_sparse_ternary_q49(&mut result, poly, &indices[..n], &signs[..n]);
        }
    }
    Ok(result)
}

/// Derive the `32` Rademacher coefficient rows `h_j[0..256]` (`0 => +1`, `1 => -1`, packed as
/// `[u32; 8]` = `256` bits per row, `1,024 B` total) from `tt_seed`.
#[inline(never)]
pub fn derive_h_coeff_bits<H: Hash32>(tt_seed: &[u8; 32], row: usize) -> [u8; 32] {
    H::hash_slices(&[b"dsig/ttrp-h-coeff/v1", tt_seed, &(row as u32).to_le_bytes()])
}

/// Derive the 16-bit TT core sign mask for `(group g, core s)` (`0 => +1`, `1 => -1`).
#[inline(never)]
pub fn derive_tt_core_masks<H: Hash32>(
    tt_seed: &[u8; 32],
    g_groups: usize,
    n_cores: usize,
    out: &mut [[u16; 5]; MAX_G_GROUPS],
) {
    let mut g = 0usize;
    while g < g_groups {
        let h = H::hash_slices(&[b"dsig/ttrp-ring-core/v1", tt_seed, &(g as u32).to_le_bytes()]);
        let mut s = 0usize;
        while s < n_cores {
            out[g][s] = u16::from_le_bytes([h[2 * s], h[2 * s + 1]]);
            s += 1;
        }
        g += 1;
    }
}

/// Build the `<= 16`-entry multilinear equality table `eq(r_slice, a)` in `K` (`1,024 B` stack),
/// where bit `b` of index `a` corresponds to `r_slice[b]` (LSB-first, matching `fold_k_table`).
#[inline(never)]
fn build_small_eq_k(r_slice: &[K8], tier: SecurityTier, out: &mut [K8; 16]) {
    let bits = r_slice.len();
    out[0] = K8::ONE;
    for (b, &rb) in r_slice[..bits].iter().enumerate() {
        let len = 1usize << b;
        // Parent weights sum to 1, so all high children sum to rb.
        let mut last = rb;
        for j in 0..len - 1 {
            let hi = out[j].mul_for_tier(rb, tier);
            last = last.sub(hi);
            out[j] = out[j].sub(hi);
            out[j + len] = hi;
        }
        out[len - 1] = out[len - 1].sub(last);
        out[2*len - 1] = last;
    }
}

/// Evaluate all `g_groups` Kronecker-TT ring projections `Pi_ring[g](r_sc)` in `O(G * v_rings)`!
#[inline(never)]
pub fn eval_ttrp_ring_mle<H: Hash32>(
    tt_seed: &[u8; 32],
    r_sc: &[K8],
    g_groups: usize,
    tier: SecurityTier,
    out: &mut [K8; MAX_G_GROUPS],
) {
    let v_rings = r_sc.len();
    let n_cores = v_rings.div_ceil(4);
    let mut masks = [[0u16; 5]; MAX_G_GROUPS];
    derive_tt_core_masks::<H>(tt_seed, g_groups, n_cores, &mut masks);

    if n_cores == 0 { out[..g_groups].fill(K8::ONE); }
    let mut eq_buf = [K8::ZERO; 16];
    let mut s = 0usize;
    while s < n_cores {
        let start = s * 4;
        let end = (start + 4).min(v_rings);
        let core_len = 1usize << (end - start);
        build_small_eq_k(&r_sc[start..end], tier, &mut eq_buf);
        let mut gg = 0usize;
        while gg < g_groups {
            let mut m = (masks[gg][s] as usize) & ((1 << core_len) - 1);
            // Sum of all weights is one. Sum only the negative terms,
            // then subtract twice that subtotal.
            let mut neg = K8::ZERO;
            while m != 0 {
                neg = neg.add(eq_buf[m.trailing_zeros() as usize]);
                m &= m - 1;
            }
            let sum = K8::ONE.sub(neg.add(neg));
            out[gg] = if s == 0 { sum } else { out[gg].mul_for_tier(sum, tier) };
            gg += 1;
        }
        s += 1;
    }
}

/// Degree-2 univariate sumcheck reduction `p(r)` from `(claim = p(0)+p(1), p(0), p(2))` in `K`.
#[inline(never)]
pub fn reduce_deg2_k(claim: K8, y0: K8, y2: K8, r: K8, tier: SecurityTier) -> K8 {
    let y1 = claim.sub(y0);
    let d1 = y1.sub(y0);
    let d2 = y2.sub(y1).sub(d1);
    let half_d2 = d2.mul_base(INV2_Q49);
    let r_m1 = r.sub(K8::ONE);
    let inner = d1.add(r_m1.mul_for_tier(half_d2, tier));
    y0.add(r.mul_for_tier(inner, tier))
}

/// Multilinear equality `eq(a, b)` over `K`.
#[inline(never)]
pub fn eq_eval_k(a: &[K8], b: &[K8], tier: SecurityTier) -> K8 {
    let mut acc = K8::ONE;
    let mut i = 0usize;
    while i < a.len() {
        let ai = a[i];
        let bi = b[i];
        let prod = ai.mul_for_tier(bi, tier);
        // `ai * bi + (1 - ai)(1 - bi) = 1 - ai - bi + 2 ai bi`
        let term = K8::ONE.sub(ai).sub(bi).add(prod).add(prod);
        acc = acc.mul_for_tier(term, tier);
        i += 1;
    }
    acc
}

// ---------------------------------------------------------------------------------------------
// Zero-Alloc On-Chain SBF Verifier (`verify_fold_step`)

#[inline(never)]
fn read_ring_u64s_from_state(state: &[u8], off: usize, out: &mut [u64; DEG256]) {
    let mut i = 0usize;
    while i < DEG256 {
        let p = off + i * 8;
        out[i] = u64::from_le_bytes([
            state[p], state[p + 1], state[p + 2], state[p + 3],
            state[p + 4], state[p + 5], state[p + 6], state[p + 7],
        ]);
        i += 1;
    }
}

#[inline(never)]
fn write_ring_u64s_to_state(state: &mut [u8], off: usize, ring: &[u64; DEG256]) {
    let mut i = 0usize;
    while i < DEG256 {
        let p = off + i * 8;
        state[p..p + 8].copy_from_slice(&ring[i].to_le_bytes());
        i += 1;
    }
}

/// Accumulate `h_t[c] = sum_{j=0}^{31} mu[j] * h_j[c] (mod q_49)` and compute its trace-dual
/// evaluation against `coords_u_fresh` (`< 1.5 KiB` stack).
#[inline(never)]
fn eval_trace_dual_term<H: Hash32>(
    tt_seed: &[u8; 32],
    mu: &[u64; J_COEFF_ROWS],
    coords_u_fresh: &[K8; 32],
    tier: SecurityTier,
    h_scratch: &mut [u64; DEG256],
    ys_scratch: &mut [K8; 32],
) -> K8 {
    h_scratch.fill(0);
    // Four Rademacher rows share a 16-entry table. The bits of four
    // source words are interleaved sixteen columns at a time. Each
    // table entry is below 5q and eight gathers below 40q < 2^55,
    // so reduction can wait until all 32 rows have contributed.
    for j in (0..J_COEFF_ROWS).step_by(4) {
        let mut tab = [0u64;16];
        let mut masks = [[0; 32];4];
        for i in 0..4 {
            masks[i] = derive_h_coeff_bits::<H>(tt_seed, j+i);
            tab[0] = fq49_add(tab[0], mu[j+i]);
        }
        for i in 0..4 {
            let neg = fq49_neg(fq49_add(mu[j+i], mu[j+i]));
            for k in 0..(1 << i) {
                tab[k + (1 << i)] = tab[k] + neg;
            }
        }
        const MASK: u64 = 0x1111_1111_1111_1111;
        for block in 0..4 {
            let at = |i: usize| u64::from_le_bytes(masks[i].as_chunks::<8>().0[block]);
            let (a,b,c,d) = (at(0),at(1),at(2),at(3));
            for k in 0..4 {
                let mut x = ((a >> k) & MASK) | (((b >> k) & MASK) << 1)
                    | (((c >> k) & MASK) << 2) | (((d >> k) & MASK) << 3);
                for i in 0..16 {
                    h_scratch[64*block + 4*i + k] += tab[(x & 15) as usize];
                    x >>= 4;
                }
            }
        }
    }
    for c in h_scratch.iter_mut() {
        *c = reduce_q49_u64(*c);
    }
    dual_k8_functional(h_scratch, ys_scratch);
    dot_k8_32(coords_u_fresh, ys_scratch, tier)
}

/// Zero-alloc caller-owned scratch workspace for SBF `verify_fold_step_phase1` /
/// `verify_fold_step_phase2` (`17,248 B`, 8-byte aligned POD — placed directly inside a
/// `StageBuffer` account slice so every Solana SBPFv3 stack frame stays `< 1.5 KiB` with `0 B`
/// heap!).
#[repr(C)]
pub struct PikkuFoldScratch {
    pub lam_grp: [[u64; MAX_G_GROUPS]; MAX_N_TRACE],
    pub mu_row: [[u64; J_COEFF_ROWS]; MAX_N_TRACE],
    pub trace_vals: [K8; MAX_N_TRACE],
    pub gamma_tr: [K8; MAX_N_TRACE],
    pub r_acc_prev: [K8; MAX_V_RINGS],
    pub r_sc: [K8; MAX_V_RINGS],
    pub pi_ring: [K8; MAX_G_GROUPS],
    pub ring_a: [u64; DEG256],
    pub ring_b: [u64; DEG256],
    pub h_scratch: [u64; DEG256],
    pub coords_a: [K8; 32],
    pub coords_b: [K8; 32],
    pub gamma_acc: K8,
    pub alpha_acc: K8,
    pub claim: K8,
    pub expected: K8,
    pub b_acc_next: u64,
    pub cur_epoch: u32,
    pub phase_done: u8,
    pub trace_cursor: u8,
    pub rej_nonce: u8,
    pub _pad: u8,
    pub tt_seed: [u8; 32],
    pub chal_seed: [u8; 32],
    pub cm_acc_dig: [u8; 32],
    pub u_acc_dig: [u8; 32],
    pub chal_indices: [u8; CHAL256_WEIGHT],
    pub chal_pos: [u8; CHAL256_WEIGHT],
}

/// Exact byte length of [`PikkuFoldScratch`].
pub const PIKKUFOLD_SCRATCH_BYTES: usize = core::mem::size_of::<PikkuFoldScratch>();

impl PikkuFoldScratch {
    pub const fn zeroed() -> Self {
        Self {
            lam_grp: [[0; MAX_G_GROUPS]; MAX_N_TRACE],
            mu_row: [[0; J_COEFF_ROWS]; MAX_N_TRACE],
            trace_vals: [K8::ZERO; MAX_N_TRACE],
            gamma_tr: [K8::ZERO; MAX_N_TRACE],
            r_acc_prev: [K8::ZERO; MAX_V_RINGS],
            r_sc: [K8::ZERO; MAX_V_RINGS],
            pi_ring: [K8::ZERO; MAX_G_GROUPS],
            ring_a: [0; DEG256],
            ring_b: [0; DEG256],
            h_scratch: [0; DEG256],
            coords_a: [K8::ZERO; 32],
            coords_b: [K8::ZERO; 32],
            gamma_acc: K8::ZERO,
            alpha_acc: K8::ZERO,
            claim: K8::ZERO,
            expected: K8::ZERO,
            b_acc_next: 0,
            cur_epoch: 0,
            phase_done: 0,
            trace_cursor: 0,
            rej_nonce: 0,
            _pad: 0,
            tt_seed: [0; 32],
            chal_seed: [0; 32],
            cm_acc_dig: [0; 32],
            u_acc_dig: [0; 32],
            chal_indices: [0; CHAL256_WEIGHT],
            chal_pos: [0; CHAL256_WEIGHT],
        }
    }

    /// Borrow an 8-byte-aligned byte slice of length `>= PIKKUFOLD_SCRATCH_BYTES` as
    /// `&mut PikkuFoldScratch` (safe POD overlay: all fields are `u64`/`u32`/`u8` arrays).
    pub fn from_bytes_mut(buf: &mut [u8]) -> Option<&mut Self> {
        if buf.len() < PIKKUFOLD_SCRATCH_BYTES
            || (buf.as_mut_ptr() as usize) % core::mem::align_of::<Self>() != 0
        {
            return None;
        }
        // SAFETY: `PikkuFoldScratch` is `#[repr(C)]` containing strictly `u64`/`u32`/`u8` POD
        // fields with no invalid bit patterns; length and alignment are checked above.
        Some(unsafe { &mut *(buf.as_mut_ptr() as *mut Self) })
    }

    #[inline(never)]
    fn load_chal(&self) -> Chal256 {
        let mut pos = [false; CHAL256_WEIGHT];
        let mut i = 0usize;
        while i < CHAL256_WEIGHT {
            pos[i] = self.chal_pos[i] != 0;
            i += 1;
        }
        Chal256 { indices: self.chal_indices, pos }
    }

    #[inline(never)]
    fn store_chal(&mut self, c: &Chal256) {
        self.chal_indices = c.indices;
        let mut i = 0usize;
        while i < CHAL256_WEIGHT {
            self.chal_pos[i] = if c.pos[i] { 1 } else { 0 };
            i += 1;
        }
    }
}

/// Homomorphically fold `cm_acc += c * cm_fresh (mod X^256 + 1, q_49)` for rows `r_lo..r_hi` using
/// caller-owned scratch buffers (`< 256 B` stack regardless of `kappa`).
#[inline(never)]
fn fold_cm_acc_range_scratch(
    state: &mut [u8],
    r_lo: usize,
    r_hi: usize,
    cm_fresh_packed: &[u8],
    chal: &Chal256,
    acc_row: &mut [u64; DEG256],
    fresh_row: &mut [u64; DEG256],
) -> Result<(), PikkuFoldError> {
    let mut r = r_lo;
    while r < r_hi {
        let p_off = r * RING256_Q49_BYTES;
        if !unpack_ring256_q49(&cm_fresh_packed[p_off..p_off + RING256_Q49_BYTES], fresh_row) {
            return Err(PikkuFoldError::NonCanonicalField);
        }
        let s_off = PKA_OFF_CM_ACC + r * DEG256 * 8;
        read_ring_u64s_from_state(state, s_off, acc_row);
        negacyclic_add_sparse_ternary_q49(acc_row, fresh_row, &chal.indices, &chal.pos);
        write_ring_u64s_to_state(state, s_off, acc_row);
        r += 1;
    }
    Ok(())
}

/// Check the header, canonical commitments, norm, trace constants and sumcheck transcript.
#[inline(never)]
fn pkf_crank_phase0<H: Hash32>(
    state: &[u8],
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    proof: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<(), PikkuFoldError> {
    let params = read_pka_params(state)?;
    if params.hash_mode != H::MODE {
        return Err(PikkuFoldError::InvalidParams);
    }
    if proof.len() != params.proof_wire_bytes()
        || cm_fresh_packed.len() != params.cm_packed_bytes()
    {
        return Err(PikkuFoldError::InvalidProof);
    }
    if proof[0..4] != params.hash_mode.proof_magic() {
        return Err(PikkuFoldError::InvalidProof);
    }
    if proof[4] != params.tier as u8
        || proof[5] != params.proj_mode as u8
        || proof[6] != params.v_rings
    {
        return Err(PikkuFoldError::InvalidParams);
    }
    let rej_nonce = proof[7];
    if rej_nonce >= CHAL256_MAX_TRIALS {
        return Err(PikkuFoldError::ChallengeOpNormExceeded);
    }
    let proof_epoch = u32::from_le_bytes([proof[8], proof[9], proof[10], proof[11]]);
    let cur_epoch = u32::from_le_bytes([
        state[PKA_OFF_EPOCH_COUNT],
        state[PKA_OFF_EPOCH_COUNT + 1],
        state[PKA_OFF_EPOCH_COUNT + 2],
        state[PKA_OFF_EPOCH_COUNT + 3],
    ]);
    if proof_epoch != cur_epoch {
        return Err(PikkuFoldError::EpochMismatch);
    }
    if cur_epoch >= params.t_max as u32 {
        return Err(PikkuFoldError::EpochCapExceeded);
    }
    let b_fresh = u64::from_le_bytes([
        proof[12], proof[13], proof[14], proof[15], proof[16], proof[17], proof[18], proof[19],
    ]);
    if b_fresh == 0 || b_fresh > params.b_fresh {
        return Err(PikkuFoldError::JlNormExceeded);
    }
    let cm_fresh_dig = H::hash_slices(&[b"dsig/cm-fresh/v1", cm_fresh_packed]);
    if cm_fresh_dig[..] != proof[20..52] {
        return Err(PikkuFoldError::CmFreshDigestMismatch);
    }
    // Enforce canonical header bytes `52..64 == bps2_bind_digest[..12]` (zero header malleability).
    if proof[52..64] != bps2_bind_digest[..12] {
        return Err(PikkuFoldError::InvalidProof);
    }
    // Canonical-validate ALL `kappa` rows of `cm_fresh_packed` upfront in Phase 0 before any
    // accumulator mutation can occur.
    let mut r_check = 0usize;
    while r_check < params.kappa as usize {
        let p_off = r_check * RING256_Q49_BYTES;
        if !unpack_ring256_q49(
            &cm_fresh_packed[p_off..p_off + RING256_Q49_BYTES],
            &mut scratch.ring_a,
        ) {
            return Err(PikkuFoldError::NonCanonicalField);
        }
        r_check += 1;
    }
    let b_acc_prev = u64::from_le_bytes([
        state[PKA_OFF_B_ACC],
        state[PKA_OFF_B_ACC + 1],
        state[PKA_OFF_B_ACC + 2],
        state[PKA_OFF_B_ACC + 3],
        state[PKA_OFF_B_ACC + 4],
        state[PKA_OFF_B_ACC + 5],
        state[PKA_OFF_B_ACC + 6],
        state[PKA_OFF_B_ACC + 7],
    ]);
    let b_acc_next = b_acc_prev
        .checked_add((params.op_bound as u64).saturating_mul(b_fresh))
        .ok_or(PikkuFoldError::EpochCapExceeded)?;
    if b_acc_next > params.max_b_acc() {
        return Err(PikkuFoldError::EpochCapExceeded);
    }

    let tier = params.tier;
    let ext_b = params.ext_bytes();
    let n_tr = params.n_trace as usize;
    let v_rings = params.v_rings as usize;
    let m_jl = params.m_jl();
    let g_groups = params.g_groups as usize;

    let off_trace = PIKKUFOLD_PROOF_HDR_LEN;
    let off_sc = off_trace + n_tr * ext_b;
    let off_jl = off_sc + v_rings * 2 * ext_b;
    let off_u_acc = off_jl + m_jl * 4;

    let jl_limit_sq = (m_jl as u128) * (b_fresh as u128) * (b_fresh as u128);
    let mut jl_norm_sq = 0u64;
    let mut idx = 0usize;
    while idx < m_jl {
        let p = off_jl + idx * 4;
        let v = i32::from_le_bytes([proof[p], proof[p + 1], proof[p + 2], proof[p + 3]]) as i64;
        let v2 = (v * v) as u64;
        // The accepted norm is at most 544 * (2^14)^2. A saturated
        // total always exceeds the limit even for malformed i32 inputs.
        jl_norm_sq = jl_norm_sq.saturating_add(v2);
        idx += 1;
    }
    if jl_norm_sq as u128 > jl_limit_sq {
        return Err(PikkuFoldError::JlNormExceeded);
    }

    let mut tr = FsTranscript::<H>::new(tier, params.hash_mode.fs_protocol_tag());
    let desc = params.descriptor_bytes();
    tr.absorb_tagged(0x01, &desc);
    tr.absorb_tagged(0x02, &state[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32]);
    tr.absorb_tagged(0x03, &cur_epoch.to_le_bytes());
    let cm_acc_dig = pka_cm_acc_digest::<H>(state, params.kappa as usize);
    let u_acc_dig = pka_u_acc_digest::<H>(state);
    tr.absorb_tagged(0x04, &cm_acc_dig);
    tr.absorb_tagged(0x05, &u_acc_dig);
    tr.absorb_tagged(0x06, &state[PKA_OFF_R_ACC..PKA_OFF_R_ACC + v_rings * ext_b]);
    tr.absorb_tagged(0x07, &b_acc_prev.to_le_bytes());
    tr.absorb_tagged(0x08, &cm_fresh_dig);
    tr.absorb_tagged(0x09, &b_fresh.to_le_bytes());
    tr.absorb_tagged(0x0A, bps2_bind_digest);

    let tt_seed = tr.squeeze_32(b"ttrp-seed");
    tr.absorb_tagged(0x10, &proof[off_jl..off_jl + m_jl * 4]);

    let mut t = 0usize;
    while t < n_tr {
        let mut g = 0usize;
        while g < g_groups {
            scratch.lam_grp[t][g] = tr.challenge_fq49();
            g += 1;
        }
        let mut j = 0usize;
        while j < J_COEFF_ROWS {
            scratch.mu_row[t][j] = tr.challenge_fq49();
            j += 1;
        }
        let tv = K8::unpack_for_tier(tier, &proof[off_trace + t * ext_b..off_trace + (t + 1) * ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        let mut rhs = 0u64;
        let mut gg = 0usize;
        while gg < g_groups {
            let mut row_sum = 0u64;
            let mut jj = 0usize;
            while jj < J_COEFF_ROWS {
                let p = off_jl + (gg * J_COEFF_ROWS + jj) * 4;
                let pv = i32::from_le_bytes([proof[p], proof[p + 1], proof[p + 2], proof[p + 3]]) as i64;
                row_sum = fq49_add(row_sum, fq49_mul(scratch.mu_row[t][jj], fq49_from_i64(pv)));
                jj += 1;
            }
            rhs = fq49_add(rhs, fq49_mul(scratch.lam_grp[t][gg], row_sum));
            gg += 1;
        }
        if tv.const_term() != rhs {
            return Err(PikkuFoldError::TraceConstantMismatch);
        }
        scratch.trace_vals[t] = tv;
        t += 1;
    }
    tr.absorb_tagged(0x11, &proof[off_trace..off_trace + n_tr * ext_b]);

    let mut t2 = 0usize;
    while t2 < n_tr {
        scratch.gamma_tr[t2] = tr.challenge_k();
        t2 += 1;
    }
    let gamma_acc = tr.challenge_k();
    let alpha_acc = tr.challenge_k();

    let mut claim = K8::ZERO;
    let mut t3 = 0usize;
    while t3 < n_tr {
        claim = claim.add(scratch.gamma_tr[t3].mul_for_tier(scratch.trace_vals[t3], tier));
        t3 += 1;
    }
    if cur_epoch > 0 {
        let mut i = 0usize;
        while i < v_rings {
            let o = PKA_OFF_R_ACC + i * ext_b;
            scratch.r_acc_prev[i] = K8::unpack_for_tier(tier, &state[o..o + ext_b])
                .ok_or(PikkuFoldError::CorruptState)?;
            i += 1;
        }
        read_ring_u64s_from_state(state, PKA_OFF_U_ACC, &mut scratch.ring_a);
        ring_to_k8_coords(&scratch.ring_a, &mut scratch.coords_a);
        let acc_val = phi_alpha_ring(&scratch.coords_a, alpha_acc, tier);
        claim = claim.add(gamma_acc.mul_for_tier(acc_val, tier));
    }

    let mut rd = 0usize;
    while rd < v_rings {
        let ro = off_sc + rd * 2 * ext_b;
        let y0 = K8::unpack_for_tier(tier, &proof[ro..ro + ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        let y2 = K8::unpack_for_tier(tier, &proof[ro + ext_b..ro + 2 * ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        tr.absorb_tagged(0x20, &proof[ro..ro + 2 * ext_b]);
        let r = tr.challenge_k();
        claim = reduce_deg2_k(claim, y0, y2, r, tier);
        scratch.r_sc[rd] = r;
        rd += 1;
    }

    tr.absorb_tagged(0x30, &proof[off_u_acc..off_u_acc + 2 * RING256_Q49_BYTES]);
    scratch.chal_seed = tr.squeeze_32(b"pikkufold-chal-c80");
    scratch.tt_seed = tt_seed;
    scratch.gamma_acc = gamma_acc;
    scratch.alpha_acc = alpha_acc;
    scratch.claim = claim;
    scratch.expected = K8::ZERO;
    scratch.b_acc_next = b_acc_next;
    scratch.cur_epoch = cur_epoch;
    scratch.cm_acc_dig = cm_acc_dig;
    scratch.u_acc_dig = u_acc_dig;
    scratch.rej_nonce = rej_nonce;
    scratch.trace_cursor = 0;
    scratch.phase_done = 1;
    Ok(())
}

/// Evaluate the Kronecker projection and unpack the ring evaluations.
#[inline(never)]
fn pkf_crank_phase1_prep<H: Hash32>(
    state: &[u8],
    proof: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<(), PikkuFoldError> {
    let params = read_pka_params(state)?;
    let tier = params.tier;
    let ext_b = params.ext_bytes();
    let n_tr = params.n_trace as usize;
    let v_rings = params.v_rings as usize;
    let m_jl = params.m_jl();
    let g_groups = params.g_groups as usize;
    let off_u_acc = PIKKUFOLD_PROOF_HDR_LEN + n_tr * ext_b + v_rings * 2 * ext_b + m_jl * 4;
    let off_u_fresh = off_u_acc + RING256_Q49_BYTES;

    eval_ttrp_ring_mle::<H>(&scratch.tt_seed, &scratch.r_sc[..v_rings], g_groups, tier, &mut scratch.pi_ring);
    if !unpack_ring256_q49(&proof[off_u_fresh..off_u_fresh + RING256_Q49_BYTES], &mut scratch.ring_a) {
        return Err(PikkuFoldError::NonCanonicalField);
    }
    ring_to_k8_coords(&scratch.ring_a, &mut scratch.coords_a);
    if !unpack_ring256_q49(&proof[off_u_acc..off_u_acc + RING256_Q49_BYTES], &mut scratch.ring_b) {
        return Err(PikkuFoldError::NonCanonicalField);
    }
    scratch.trace_cursor = 0;
    scratch.phase_done = 2;
    Ok(())
}

/// Evaluate a tier-specific trace batch. At the last trace check the
/// accumulator boundary and the terminal claim.
#[inline(never)]
fn pkf_crank_phase1_traces<H: Hash32>(
    state: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<(), PikkuFoldError> {
    let params = read_pka_params(state)?;
    let tier = params.tier;
    let n_tr = params.n_trace as usize;
    let g_groups = params.g_groups as usize;
    let v_rings = params.v_rings as usize;
    let start = scratch.trace_cursor as usize;
    // At up to 12 variables the first Everyday80 trace pair shares
    // the setup crank. Reserve room for the final accumulator check.
    let traces = match (tier, v_rings <= 12 && params.kappa <= 4) {
        (SecurityTier::Everyday80, true) => 2,
        (SecurityTier::Standard128, true) => 5,
        _ => 4,
    };
    let end = (start + traces).min(n_tr);
    let mut t4 = start;
    while t4 < end {
        let mut pi_t = K8::ZERO;
        let mut gg = 0usize;
        while gg < g_groups {
            pi_t = pi_t.add(scratch.pi_ring[gg].mul_base(scratch.lam_grp[t4][gg]));
            gg += 1;
        }
        let dual_val = eval_trace_dual_term::<H>(
            &scratch.tt_seed,
            &scratch.mu_row[t4],
            &scratch.coords_a,
            tier,
            &mut scratch.h_scratch,
            &mut scratch.coords_b,
        );
        let term = scratch.gamma_tr[t4]
            .mul_for_tier(pi_t, tier)
            .mul_for_tier(dual_val, tier);
        scratch.expected = scratch.expected.add(term);
        t4 += 1;
    }
    scratch.trace_cursor = end as u8;
    if end == n_tr {
        if scratch.cur_epoch > 0 {
            let eq_acc = eq_eval_k(&scratch.r_acc_prev[..v_rings], &scratch.r_sc[..v_rings], tier);
            ring_to_k8_coords(&scratch.ring_b, &mut scratch.coords_b);
            let phi_u_acc = phi_alpha_ring(&scratch.coords_b, scratch.alpha_acc, tier);
            let acc_term = scratch
                .gamma_acc
                .mul_for_tier(eq_acc, tier)
                .mul_for_tier(phi_u_acc, tier);
            scratch.expected = scratch.expected.add(acc_term);
        } else {
            let mut z = 0usize;
            while z < DEG256 {
                if scratch.ring_b[z] != 0 {
                    return Err(PikkuFoldError::SumcheckBoundaryMismatch);
                }
                z += 1;
            }
        }
        if scratch.claim != scratch.expected {
            return Err(PikkuFoldError::SumcheckBoundaryMismatch);
        }
        scratch.phase_done = 3;
    }
    Ok(())
}

/// Sample the `C_{80,0}` challenge and check exact `i64` Q16 spectral
/// operator norm `||c||_op <= 18.0`.
#[inline(never)]
fn pkf_crank_phase2_chal<H: Hash32>(scratch: &mut PikkuFoldScratch) -> Result<(), PikkuFoldError> {
    let chal = Chal256::sample::<H>(&scratch.chal_seed, scratch.rej_nonce);
    if !chal.check_op_norm_le_18_q16() {
        return Err(PikkuFoldError::ChallengeOpNormExceeded);
    }
    scratch.store_chal(&chal);
    Ok(())
}

/// Recheck the snapshot and commit the whole fold in a single crank.
#[inline(never)]
fn pkf_crank_phase3_fold<H: Hash32>(
    state: &mut [u8],
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    scratch: &mut PikkuFoldScratch,
) -> Result<Option<Chal256>, PikkuFoldError> {
    let params = read_pka_params(state)?;
    if cm_fresh_packed.len() != params.cm_packed_bytes() {
        return Err(PikkuFoldError::InvalidProof);
    }
    let cur_epoch = u32::from_le_bytes([
        state[PKA_OFF_EPOCH_COUNT],
        state[PKA_OFF_EPOCH_COUNT + 1],
        state[PKA_OFF_EPOCH_COUNT + 2],
        state[PKA_OFF_EPOCH_COUNT + 3],
    ]);
    if cur_epoch != scratch.cur_epoch || cur_epoch >= params.t_max as u32 {
        return Err(PikkuFoldError::EpochMismatch);
    }
    let kappa = params.kappa as usize;
    let chal = scratch.load_chal();
    if pka_cm_acc_digest::<H>(state, kappa) != scratch.cm_acc_dig
        || pka_u_acc_digest::<H>(state) != scratch.u_acc_dig
    {
        return Err(PikkuFoldError::CorruptState);
    }
    negacyclic_add_sparse_ternary_q49(&mut scratch.ring_b, &scratch.ring_a, &chal.indices, &chal.pos);
    write_ring_u64s_to_state(state, PKA_OFF_U_ACC, &scratch.ring_b);
    fold_cm_acc_range_scratch(
        state, 0, kappa, cm_fresh_packed, &chal, &mut scratch.ring_a, &mut scratch.ring_b,
    )?;
    let ext_b = params.ext_bytes();
    for (ri, x) in scratch.r_sc[..params.v_rings as usize].iter().enumerate() {
        let o = PKA_OFF_R_ACC + ri * ext_b;
        x.pack_for_tier(params.tier, &mut state[o..o + ext_b]);
    }
    state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4].copy_from_slice(&(cur_epoch + 1).to_le_bytes());
    state[PKA_OFF_B_ACC..PKA_OFF_B_ACC + 8].copy_from_slice(&scratch.b_acc_next.to_le_bytes());
    state[PKA_OFF_LAST_BPS2_BIND..PKA_OFF_LAST_BPS2_BIND + 32].copy_from_slice(bps2_bind_digest);
    state[PKA_OFF_DECIDER_READY] = 0;
    scratch.phase_done = 5;
    Ok(Some(chal))
}

/// Advance one bounded crank on immutable proof bytes. All intermediate
/// results stay in scratch. Only the final call updates the accumulator.
#[inline(never)]
pub fn verify_fold_step_crank<H: Hash32>(
    state: &mut [u8],
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    proof: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<Option<Chal256>, PikkuFoldError> {
    match scratch.phase_done {
        0 => {
            pkf_crank_phase0::<H>(state, cm_fresh_packed, bps2_bind_digest, proof, scratch)?;
            let small = state[PKA_OFF_V_RINGS] <= 12 && state[PKA_OFF_KAPPA] <= 4;
            let everyday = state[PKA_OFF_TIER] == SecurityTier::Everyday80 as u8;
            if small || everyday {
                pkf_crank_phase1_prep::<H>(state, proof, scratch)?;
            }
            if small && everyday {
                pkf_crank_phase1_traces::<H>(state, scratch)?;
            }
            Ok(None)
        }
        1 => {
            pkf_crank_phase1_prep::<H>(state, proof, scratch)?;
            Ok(None)
        }
        2 => {
            pkf_crank_phase1_traces::<H>(state, scratch)?;
            if scratch.phase_done == 3 && state[PKA_OFF_V_RINGS] <= 12 && state[PKA_OFF_KAPPA] <= 4 {
                pkf_crank_phase2_chal::<H>(scratch)?;
                return pkf_crank_phase3_fold::<H>(state, cm_fresh_packed, bps2_bind_digest, scratch);
            }
            Ok(None)
        }
        3 => {
            pkf_crank_phase2_chal::<H>(scratch)?;
            pkf_crank_phase3_fold::<H>(state, cm_fresh_packed, bps2_bind_digest, scratch)
        }
        5 => Ok(Some(scratch.load_chal())),
        _ => Err(PikkuFoldError::CorruptState),
    }
}

/// Zero-alloc single-shot wrapper over [`verify_fold_step_crank`] using caller-provided `scratch`.
#[inline(never)]
pub fn verify_fold_step_with_scratch<H: Hash32>(
    state: &mut [u8],
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    proof: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<Chal256, PikkuFoldError> {
    scratch.phase_done = 0;
    loop {
        if let Some(chal) = verify_fold_step_crank::<H>(state, cm_fresh_packed, bps2_bind_digest, proof, scratch)? {
            return Ok(chal);
        }
    }
}

/// Verify ONE `TTRP-PikkuFold` epoch fold proof (`PKF1`) against `state` (`PKA1`), checking:
/// 1. Header, tier, `cm_fresh` SHA-256 binding, and `epoch_count < t_max`.
/// 2. Exact integer `||p_JL||_2^2 <= m_JL * b_fresh^2` norm bound and deterministic `LEASH`-safe
///    accumulator norm ceiling `b_acc_next = b_acc + 18 * b_fresh <= max_b_acc`.
/// 3. All `N_tr` (`4` / `6`) trace constant-term identities `const_term(T_t) == <lambda_t, p_JL>`.
/// 4. All `v_rings` degree-2 sumcheck rounds over `K_4` / `K_8` and `O(log N)` Kronecker-TT terminal
///    verification binding `u_fresh_term` and `u_acc_term` in `R_{q_49}`.
/// 5. Exact `i64` Q16 fixed-point spectral-norm verification `||c||_op <= 18.0` for `c in C_{80,0}`
///    (`rej_nonce < 64`).
/// 6. Homomorphic ring folds `cm_acc' = cm_acc + c * cm_fresh` and `u_acc' = u_acc_term + c * u_fresh_term`.
///
/// On Solana SBF (`no_allocator!()`), call [`verify_fold_step_phase1`] /
/// [`verify_fold_step_phase2`] directly with a [`PikkuFoldScratch`] placed inside account memory.
#[cfg(feature = "alloc")]
#[inline(never)]
pub fn verify_fold_step<H: Hash32>(
    state: &mut [u8],
    cm_fresh_packed: &[u8],
    bps2_bind_digest: &[u8; 32],
    proof: &[u8],
) -> Result<Chal256, PikkuFoldError> {
    let mut scratch = alloc::boxed::Box::new(PikkuFoldScratch::zeroed());
    verify_fold_step_with_scratch::<H>(state, cm_fresh_packed, bps2_bind_digest, proof, &mut scratch)
}

// ---------------------------------------------------------------------------------------------
// Host (`alloc`) Streaming `TTRP-PikkuFold` Prover (supports up to `N = 2^28` = 268M weights!)

/// Fold a length-`2m` `K` table by challenge `r in K` (`out[j] = (1 - r) * t[2j] + r * t[2j+1]`).
#[cfg(feature = "alloc")]
fn fold_k_table(tbl: &mut Vec<K8>, r: K8, tier: SecurityTier) {
    debug_assert_eq!(tbl.len() % 2, 0);
    let half = tbl.len() / 2;
    // Output j is behind the next unread pair, so folding requires no
    // allocation and keeps only the input table's capacity.
    for j in 0..half {
        let v0 = tbl[2 * j];
        let v1 = tbl[2 * j + 1];
        tbl[j] = v0.add(v1.sub(v0).mul_for_tier(r, tier));
    }
    tbl.truncate(half);
}

/// Evaluate the `G` Kronecker-TT ring sign tables `Pi_ring[g][i] in {-1, +1}` for `i in 0..2^v_rings`.
#[cfg(feature = "alloc")]
fn eval_tt_group_sign(masks: &[u16; 5], n_cores: usize, i: usize) -> i8 {
    let mut neg = 0u32;
    for s in 0..n_cores {
        let a = (i >> (4 * s)) & 15;
        neg ^= ((masks[s] >> a) & 1) as u32;
    }
    if neg == 0 { 1 } else { -1 }
}

/// Host-side accumulator witness state paired with on-chain `PKA1` state.
#[cfg(feature = "alloc")]
#[derive(Clone)]
pub struct PikkuFoldProverState {
    pub params: PikkuFoldParams,
    /// Accumulated witness `w_acc` (`2^{v_rings}` rings of `256` signed `i64` coeffs — exact in `Z`
    /// since `||w_acc||_inf <= max_b_acc << q_49 / 2`!).
    /// Kept empty (`len == 0`) while `epoch_count == 0` so epoch 0 pays zero `w_acc` RAM.
    /// After periodic proving call [`Self::materialize_opening`] for the full opening.
    pub w_acc: Vec<[i64; DEG256]>,
    periodic_w_acc: Option<Vec<[i64; DEG256]>>,
    pub acc_state: Vec<u8>,
}

#[cfg(feature = "alloc")]
impl PikkuFoldProverState {
    pub fn new(authority: [u8; 32], crs_seed: [u8; 32], params: PikkuFoldParams) -> Self {
        let mut acc_state = vec![0u8; pka_state_bytes(params.kappa as usize)];
        init_pka_state(&mut acc_state, &authority, &crs_seed, params).expect("valid params");
        Self {
            params,
            w_acc: Vec::new(),
            periodic_w_acc: None,
            acc_state,
        }
    }

    /// Expand a retained periodic opening at most once. At v_rings=20 this
    /// requires 2 GiB. Dense continuation performs this expansion automatically.
    pub fn materialize_opening(&mut self) -> &[[i64; DEG256]] {
        if let Some(tile) = self.periodic_w_acc.take() {
            self.w_acc = tile.repeat((1usize << self.params.v_rings) / tile.len());
        }
        &self.w_acc
    }

    fn accumulate(acc: &mut [[i64; DEG256]], fresh: &[i8], chal: &Chal256) {
        debug_assert_eq!(fresh.len(), acc.len() * DEG256);
        // Update integer witness `w_acc[i] += c * w_fresh[i] (mod X^256 + 1)` exactly over `Z`!
        for (acc_r, w_ring) in acc.iter_mut().zip(fresh.chunks_exact(DEG256)) {
            for k in 0..CHAL256_WEIGHT {
                let shift = chal.indices[k] as usize;
                let is_pos = chal.pos[k];
                for c in 0..shift {
                    let v = w_ring[c + DEG256 - shift] as i64;
                    if is_pos { acc_r[c] -= v; } else { acc_r[c] += v; }
                }
                for c in shift..DEG256 {
                    let v = w_ring[c - shift] as i64;
                    if is_pos { acc_r[c] += v; } else { acc_r[c] -= v; }
                }
            }
        }
    }

    /// Generate a valid `PKF1` epoch fold proof for fresh ternary/short witness `w_fresh`
    /// (`len == 2^{v_rings} * 256` `i8` entries, with `||w_fresh||_2 <= b_fresh`) and `cm_fresh_packed`
    /// (`kappa * 1,568 B`), advancing `self.acc_state` and `self.w_acc` identically to on-chain!
    ///
    /// At v_rings=20 the dense fresh tables alone require 512 MiB (Everyday80)
    /// or 768 MiB (Standard128), plus a 2 GiB dense opening after success.
    /// Use [`Self::prove_fold_step_periodic_n28`] for tiled first epochs.
    pub fn prove_fold_step<H: Hash32>(
        &mut self,
        w_fresh_i8: &[i8],
        b_fresh: u64,
        cm_fresh_packed: &[u8],
        bps2_bind_digest: &[u8; 32],
    ) -> Result<(Vec<u8>, Chal256), PikkuFoldError> {
        let params = self.params;
        if params.hash_mode != H::MODE {
            return Err(PikkuFoldError::InvalidParams);
        }
        let tier = params.tier;
        let v_rings = params.v_rings as usize;
        let n_rings = 1usize << v_rings;
        let g_groups = params.g_groups as usize;
        let n_tr = params.n_trace as usize;
        let m_jl = params.m_jl();
        let ext_b = params.ext_bytes();
        let n_cores = v_rings.div_ceil(4);
        if w_fresh_i8.len() != n_rings * DEG256 || cm_fresh_packed.len() != params.cm_packed_bytes() {
            return Err(PikkuFoldError::InvalidParams);
        }

        let cur_epoch = u32::from_le_bytes(
            self.acc_state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4]
                .try_into()
                .unwrap(),
        );
        if cur_epoch != 0 && self.materialize_opening().len() != n_rings {
            return Err(PikkuFoldError::InvalidParams);
        }
        let b_acc_prev = u64::from_le_bytes(
            self.acc_state[PKA_OFF_B_ACC..PKA_OFF_B_ACC + 8]
                .try_into()
                .unwrap(),
        );
        let cm_fresh_dig = H::hash_slices(&[b"dsig/cm-fresh/v1", cm_fresh_packed]);

        // 1. Transcript prefix identical to `verify_fold_step`.
        let mut tr = FsTranscript::<H>::new(tier, params.hash_mode.fs_protocol_tag());
        let desc = params.descriptor_bytes();
        tr.absorb_tagged(0x01, &desc);
        tr.absorb_tagged(0x02, &self.acc_state[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32]);
        tr.absorb_tagged(0x03, &cur_epoch.to_le_bytes());
        let cm_acc_dig = pka_cm_acc_digest::<H>(&self.acc_state, params.kappa as usize);
        let u_acc_dig = pka_u_acc_digest::<H>(&self.acc_state);
        tr.absorb_tagged(0x04, &cm_acc_dig);
        tr.absorb_tagged(0x05, &u_acc_dig);
        tr.absorb_tagged(0x06, &self.acc_state[PKA_OFF_R_ACC..PKA_OFF_R_ACC + v_rings * ext_b]);
        tr.absorb_tagged(0x07, &b_acc_prev.to_le_bytes());
        tr.absorb_tagged(0x08, &cm_fresh_dig);
        tr.absorb_tagged(0x09, &b_fresh.to_le_bytes());
        tr.absorb_tagged(0x0A, bps2_bind_digest);

        let tt_seed = tr.squeeze_32(b"ttrp-seed");
        let mut masks = [[0u16; 5]; MAX_G_GROUPS];
        derive_tt_core_masks::<H>(&tt_seed, g_groups, n_cores, &mut masks);
        let h_bits: [[u8; 32]; J_COEFF_ROWS] =
            core::array::from_fn(|j| derive_h_coeff_bits::<H>(&tt_seed, j));

        // 2. Compute exact `p_JL = (Pi_ring ⊗ H_coeff) * w_fresh` in ONE streaming pass over `w_fresh`!
        let mut p_jl = vec![0i64; m_jl];
        for i in 0..n_rings {
            let w_ring = &w_fresh_i8[i * DEG256..(i + 1) * DEG256];
            let mut h_dots = [0i64; J_COEFF_ROWS];
            for j in 0..J_COEFF_ROWS {
                let bits = &h_bits[j];
                let mut s = 0i64;
                for c in 0..DEG256 {
                    let v = w_ring[c] as i64;
                    if ((bits[c >> 3] >> (c & 7)) & 1) == 0 {
                        s += v;
                    } else {
                        s -= v;
                    }
                }
                h_dots[j] = s;
            }
            for g in 0..g_groups {
                let sgn = eval_tt_group_sign(&masks[g], n_cores, i) as i64;
                let base = g * J_COEFF_ROWS;
                for j in 0..J_COEFF_ROWS {
                    p_jl[base + j] += sgn * h_dots[j];
                }
            }
        }
        let mut p_jl_bytes = Vec::with_capacity(m_jl * 4);
        for &v in &p_jl {
            let vi32 = i32::try_from(v).map_err(|_| PikkuFoldError::JlNormExceeded)?;
            p_jl_bytes.extend_from_slice(&vi32.to_le_bytes());
        }
        tr.absorb_tagged(0x10, &p_jl_bytes);

        // 3. Derive `(lam_grp, mu_row)` and compute exact trace elements `T_0..T_{n_tr-1}` in `K`!
        let mut lam_grp = [[0u64; MAX_G_GROUPS]; MAX_N_TRACE];
        let mut mu_row = [[0u64; J_COEFF_ROWS]; MAX_N_TRACE];
        for t in 0..n_tr {
            for g in 0..g_groups {
                lam_grp[t][g] = tr.challenge_fq49();
            }
            for j in 0..J_COEFF_ROWS {
                mu_row[t][j] = tr.challenge_fq49();
            }
        }

        // Precompute `ys[t]` (`32` `K_8` elements) for each trace linear combination `h_t`!
        let mut ys_tr = [[K8::ZERO; 32]; MAX_N_TRACE];
        let mut h_buf = [0u64; DEG256];
        for t in 0..n_tr {
            h_buf.fill(0);
            for j in 0..J_COEFF_ROWS {
                let muj = mu_row[t][j];
                let neg_muj = fq49_neg(muj);
                let bits = &h_bits[j];
                for c in 0..DEG256 {
                    let add_v = if ((bits[c >> 3] >> (c & 7)) & 1) == 0 {
                        muj
                    } else {
                        neg_muj
                    };
                    h_buf[c] = fq49_add(h_buf[c], add_v);
                }
            }
            dual_k8_functional(&h_buf, &mut ys_tr[t]);
        }

        // Accumulate `w_lin[t] = sum_i pi_t(i) * w_fresh[i] (mod q_49)` (ONE 256-coeff ring per `t`!)
        // so `T_t = dual_eval(ys_tr[t], w_lin[t])` takes ONLY `n_tr` CRT transforms total!
        let mut w_lin = [[0u64; DEG256]; MAX_N_TRACE];
        for i in 0..n_rings {
            let w_ring = &w_fresh_i8[i * DEG256..(i + 1) * DEG256];
            for t in 0..n_tr {
                let mut pi_it = 0u64;
                for g in 0..g_groups {
                    let sgn = eval_tt_group_sign(&masks[g], n_cores, i);
                    pi_it = if sgn > 0 {
                        fq49_add(pi_it, lam_grp[t][g])
                    } else {
                        fq49_sub(pi_it, lam_grp[t][g])
                    };
                }
                if pi_it != 0 {
                    let neg_pi = fq49_neg(pi_it);
                    for c in 0..DEG256 {
                        let wc = w_ring[c];
                        if wc == 1 {
                            w_lin[t][c] = fq49_add(w_lin[t][c], pi_it);
                        } else if wc == -1 {
                            w_lin[t][c] = fq49_add(w_lin[t][c], neg_pi);
                        } else if wc != 0 {
                            w_lin[t][c] = fq49_add(w_lin[t][c], fq49_mul(pi_it, fq49_from_i64(wc as i64)));
                        }
                    }
                }
            }
        }
        let mut trace_vals = [K8::ZERO; MAX_N_TRACE];
        let mut trace_bytes = vec![0u8; n_tr * ext_b];
        let mut coords_tmp = [K8::ZERO; 32];
        for t in 0..n_tr {
            ring_to_k8_coords(&w_lin[t], &mut coords_tmp);
            trace_vals[t] = dot_k8_32(&coords_tmp, &ys_tr[t], tier);
            trace_vals[t].pack_for_tier(tier, &mut trace_bytes[t * ext_b..(t + 1) * ext_b]);
        }
        tr.absorb_tagged(0x11, &trace_bytes);

        // 4. Draw batching challenges and build the streaming sumcheck polynomials!
        let mut gamma_tr = [K8::ZERO; MAX_N_TRACE];
        for t in 0..n_tr {
            gamma_tr[t] = tr.challenge_k();
        }
        let gamma_acc = tr.challenge_k();
        let alpha_acc = tr.challenge_k();

        // Build per-ring sumcheck factors:
        //   sum_i [ sum_{t=0}^{n_tr-1} (gamma_tr[t] * pi_t(i)) * dual_t(w_fresh[i])
        //           + (if cur_epoch > 0: gamma_acc * eq(r_acc_prev, i) * phi_alpha(w_acc[i])) ]
        // Both tables store full extension elements after multiplying by gamma.
        // Their storage is accounted for by dense_fresh_table_bytes().
        let mut a_tables: Vec<Vec<K8>> = Vec::with_capacity(n_tr + 1);
        let mut b_tables: Vec<Vec<K8>> = Vec::with_capacity(n_tr + 1);

        // Precompute `coords_fresh` once per ring `i` to fill all `n_tr` `b_tables[t][i]`!
        let mut b_fresh_tr: Vec<Vec<K8>> = (0..n_tr).map(|_| vec![K8::ZERO; n_rings]).collect();
        let mut a_fresh_tr: Vec<Vec<K8>> = (0..n_tr).map(|_| vec![K8::ZERO; n_rings]).collect();
        let mut ring_u = [0u64; DEG256];
        for i in 0..n_rings {
            let w_ring = &w_fresh_i8[i * DEG256..(i + 1) * DEG256];
            for c in 0..DEG256 {
                ring_u[c] = fq49_from_i64(w_ring[c] as i64);
            }
            ring_to_k8_coords(&ring_u, &mut coords_tmp);
            for t in 0..n_tr {
                let mut pi_it = 0u64;
                for g in 0..g_groups {
                    let sgn = eval_tt_group_sign(&masks[g], n_cores, i);
                    pi_it = if sgn > 0 {
                        fq49_add(pi_it, lam_grp[t][g])
                    } else {
                        fq49_sub(pi_it, lam_grp[t][g])
                    };
                }
                a_fresh_tr[t][i] = gamma_tr[t].mul_base(pi_it);
                b_fresh_tr[t][i] = dot_k8_32(&coords_tmp, &ys_tr[t], tier);
            }
        }
        a_tables.extend(a_fresh_tr);
        b_tables.extend(b_fresh_tr);

        if cur_epoch > 0 {
            let mut r_acc_prev = Vec::with_capacity(v_rings);
            for i in 0..v_rings {
                let o = PKA_OFF_R_ACC + i * ext_b;
                r_acc_prev.push(K8::unpack_for_tier(tier, &self.acc_state[o..o + ext_b]).unwrap());
            }
            let mut eq_acc_tbl = vec![K8::ONE; 1];
            for &rb in &r_acc_prev {
                let om = K8::ONE.sub(rb);
                let old_len = eq_acc_tbl.len();
                let mut next = vec![K8::ZERO; old_len * 2];
                for j in 0..old_len {
                    let v = eq_acc_tbl[j];
                    next[j] = v.mul_for_tier(om, tier);
                    next[j + old_len] = v.mul_for_tier(rb, tier);
                }
                eq_acc_tbl = next;
            }
            for v in &mut eq_acc_tbl {
                *v = v.mul_for_tier(gamma_acc, tier);
            }
            let mut b_acc_tbl = vec![K8::ZERO; n_rings];
            for i in 0..n_rings {
                for c in 0..DEG256 {
                    ring_u[c] = fq49_from_i64(self.w_acc[i][c]);
                }
                ring_to_k8_coords(&ring_u, &mut coords_tmp);
                b_acc_tbl[i] = phi_alpha_ring(&coords_tmp, alpha_acc, tier);
            }
            a_tables.push(eq_acc_tbl);
            b_tables.push(b_acc_tbl);
        }

        // 5. Run `v_rings` degree-2 sumcheck rounds!
        let mut sc_bytes = Vec::with_capacity(v_rings * 2 * ext_b);
        let mut r_sc = Vec::with_capacity(v_rings);
        for _ in 0..v_rings {
            let half = a_tables[0].len() / 2;
            let mut y0 = K8::ZERO;
            let mut y2 = K8::ZERO;
            for term in 0..a_tables.len() {
                let at = &a_tables[term];
                let bt = &b_tables[term];
                for j in 0..half {
                    let a0 = at[2 * j];
                    let a1 = at[2 * j + 1];
                    let b0 = bt[2 * j];
                    let b1 = bt[2 * j + 1];
                    y0 = y0.add(a0.mul_for_tier(b0, tier));
                    let a2 = a1.add(a1.sub(a0));
                    let b2 = b1.add(b1.sub(b0));
                    y2 = y2.add(a2.mul_for_tier(b2, tier));
                }
            }
            let mut rd_buf = [0u8; 2 * K8_PACKED_BYTES];
            y0.pack_for_tier(tier, &mut rd_buf[..ext_b]);
            y2.pack_for_tier(tier, &mut rd_buf[ext_b..2 * ext_b]);
            sc_bytes.extend_from_slice(&rd_buf[..2 * ext_b]);
            tr.absorb_tagged(0x20, &rd_buf[..2 * ext_b]);
            let r = tr.challenge_k();
            r_sc.push(r);
            for term in 0..a_tables.len() {
                fold_k_table(&mut a_tables[term], r, tier);
                fold_k_table(&mut b_tables[term], r, tier);
            }
        }

        // Release the original capacities before allocating the terminal
        // equality table and the first epoch's dense integer opening.
        drop(a_tables);
        drop(b_tables);

        // 6. Compute exact terminal `R_{q_49}` evaluations `u_fresh_term` and `u_acc_term`:
        //    `u = sum_i eq_K(r_sc, i) * w[i]` in `R_{q_49}` via the `K_8^32` subalgebra coordinates!
        let mut eq_sc = vec![K8::ONE; 1];
        for &rb in &r_sc {
            let om = K8::ONE.sub(rb);
            let old_len = eq_sc.len();
            let mut next = vec![K8::ZERO; old_len * 2];
            for j in 0..old_len {
                let v = eq_sc[j];
                next[j] = v.mul_for_tier(om, tier);
                next[j + old_len] = v.mul_for_tier(rb, tier);
            }
            eq_sc = next;
        }
        let mut acc_coords_fresh = [K8::ZERO; 32];
        let mut acc_coords_acc = [K8::ZERO; 32];
        for i in 0..n_rings {
            let eqi = eq_sc[i];
            let w_ring = &w_fresh_i8[i * DEG256..(i + 1) * DEG256];
            for c in 0..DEG256 {
                ring_u[c] = fq49_from_i64(w_ring[c] as i64);
            }
            ring_to_k8_coords(&ring_u, &mut coords_tmp);
            for idx in 0..32 {
                // Note: `eqi` is in `K_4` (even slots) for `Everyday80` or `K_8` for `Standard128`,
                // while `coords_tmp[idx]` is a general `K_8` element -> always use `mul_k8`!
                acc_coords_fresh[idx] = acc_coords_fresh[idx].add(eqi.mul_k8(coords_tmp[idx]));
            }
            if cur_epoch > 0 {
                for c in 0..DEG256 {
                    ring_u[c] = fq49_from_i64(self.w_acc[i][c]);
                }
                ring_to_k8_coords(&ring_u, &mut coords_tmp);
                for idx in 0..32 {
                    acc_coords_acc[idx] = acc_coords_acc[idx].add(eqi.mul_k8(coords_tmp[idx]));
                }
            }
        }
        let mut u_fresh_term = [0u64; DEG256];
        let mut u_acc_term = [0u64; DEG256];
        k8_coords_to_ring(&acc_coords_fresh, &mut u_fresh_term);
        if cur_epoch > 0 {
            k8_coords_to_ring(&acc_coords_acc, &mut u_acc_term);
        }
        let mut u_acc_packed = [0u8; RING256_Q49_BYTES];
        let mut u_fresh_packed = [0u8; RING256_Q49_BYTES];
        pack_ring256_q49(&u_acc_term, &mut u_acc_packed);
        pack_ring256_q49(&u_fresh_term, &mut u_fresh_packed);

        let mut term_both = [0u8; 2 * RING256_Q49_BYTES];
        term_both[..RING256_Q49_BYTES].copy_from_slice(&u_acc_packed);
        term_both[RING256_Q49_BYTES..].copy_from_slice(&u_fresh_packed);
        tr.absorb_tagged(0x30, &term_both);
        let chal_seed = tr.squeeze_32(b"pikkufold-chal-c80");
        let (rej_nonce, chal) = Chal256::sample_rejected_op18::<H>(&chal_seed)
            .ok_or(PikkuFoldError::ChallengeOpNormExceeded)?;

        // Assemble final `PKF1` / `PKFK` wire proof!
        let mut proof = Vec::with_capacity(params.proof_wire_bytes());
        proof.extend_from_slice(&params.hash_mode.proof_magic());
        proof.push(tier as u8);
        proof.push(params.proj_mode as u8);
        proof.push(params.v_rings);
        proof.push(rej_nonce);
        proof.extend_from_slice(&cur_epoch.to_le_bytes());
        proof.extend_from_slice(&b_fresh.to_le_bytes());
        proof.extend_from_slice(&cm_fresh_dig);
        proof.extend_from_slice(&bps2_bind_digest[..12]);
        debug_assert_eq!(proof.len(), PIKKUFOLD_PROOF_HDR_LEN);
        proof.extend_from_slice(&trace_bytes);
        proof.extend_from_slice(&sc_bytes);
        proof.extend_from_slice(&p_jl_bytes);
        proof.extend_from_slice(&term_both);
        debug_assert_eq!(proof.len(), params.proof_wire_bytes());

        // Self-verify and advance on-chain mirror state + integer witness `w_acc`!
        let v_chal = verify_fold_step::<H>(
            &mut self.acc_state,
            cm_fresh_packed,
            bps2_bind_digest,
            &proof,
        )?;
        debug_assert_eq!(v_chal, chal);

        if cur_epoch == 0 {
            self.periodic_w_acc = None;
            self.w_acc.resize(n_rings, [0; DEG256]);
            self.w_acc.fill([0; DEG256]);
        }
        Self::accumulate(&mut self.w_acc, w_fresh_i8, &chal);

        Ok((proof, chal))
    }

    /// First epoch for a power-of-16 tile repeated across all rings. The
    /// caller supplies the commitment to the entire witness. As in dense
    /// proving, the fold verifier alone does not check that opening.
    /// Retain one exact tile for later dense continuation or checkpointing.
    pub fn prove_fold_step_periodic_n28<H: Hash32>(
        &mut self,
        w_tile_i8: &[i8],
        b_fresh: u64,
        cm_fresh_packed: &[u8],
        bps2_bind_digest: &[u8; 32],
    ) -> Result<(Vec<u8>, Chal256), PikkuFoldError> {
        let params = self.params;
        if params.hash_mode != H::MODE {
            return Err(PikkuFoldError::InvalidParams);
        }
        let tier = params.tier;
        let v_rings = params.v_rings as usize;
        let n_rings = 1usize << v_rings;
        let tile_rings = w_tile_i8.len() / DEG256;
        if !tile_rings.is_power_of_two() || tile_rings > n_rings
            || w_tile_i8.len() != tile_rings * DEG256 || cm_fresh_packed.len() != params.cm_packed_bytes()
        {
            return Err(PikkuFoldError::InvalidParams);
        }
        let tile_bits = tile_rings.trailing_zeros() as usize;
        if tile_bits % 4 != 0 {
            return Err(PikkuFoldError::InvalidParams);
        }
        let g_groups = params.g_groups as usize;
        let n_tr = params.n_trace as usize;
        let m_jl = params.m_jl();
        let ext_b = params.ext_bytes();
        let n_cores = v_rings.div_ceil(4);

        let cur_epoch = u32::from_le_bytes(
            self.acc_state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4]
                .try_into()
                .unwrap(),
        );
        if cur_epoch != 0 {
            return Err(PikkuFoldError::InvalidParams);
        }
        let b_acc_prev = 0u64;
        let cm_fresh_dig = H::hash_slices(&[b"dsig/cm-fresh/v1", cm_fresh_packed]);

        let mut tr = FsTranscript::<H>::new(tier, params.hash_mode.fs_protocol_tag());
        let desc = params.descriptor_bytes();
        tr.absorb_tagged(0x01, &desc);
        tr.absorb_tagged(0x02, &self.acc_state[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32]);
        tr.absorb_tagged(0x03, &cur_epoch.to_le_bytes());
        let cm_acc_dig = pka_cm_acc_digest::<H>(&self.acc_state, params.kappa as usize);
        let u_acc_dig = pka_u_acc_digest::<H>(&self.acc_state);
        tr.absorb_tagged(0x04, &cm_acc_dig);
        tr.absorb_tagged(0x05, &u_acc_dig);
        tr.absorb_tagged(0x06, &self.acc_state[PKA_OFF_R_ACC..PKA_OFF_R_ACC + v_rings * ext_b]);
        tr.absorb_tagged(0x07, &b_acc_prev.to_le_bytes());
        tr.absorb_tagged(0x08, &cm_fresh_dig);
        tr.absorb_tagged(0x09, &b_fresh.to_le_bytes());
        tr.absorb_tagged(0x0A, bps2_bind_digest);

        let tt_seed = tr.squeeze_32(b"ttrp-seed");
        let mut masks = [[0u16; 5]; MAX_G_GROUPS];
        derive_tt_core_masks::<H>(&tt_seed, g_groups, n_cores, &mut masks);
        let h_bits: [[u8; 32]; J_COEFF_ROWS] =
            core::array::from_fn(|j| derive_h_coeff_bits::<H>(&tt_seed, j));

        // Each high core acts on disjoint bits. Its sum is its
        // population minus twice the number of negative entries.
        // Reuse suffix products during the high-variable sumcheck.
        let lo_cores = tile_bits / 4;
        let mut suffix = [[1i64; 6]; MAX_G_GROUPS];
        for g in 0..g_groups {
            for s in (lo_cores..n_cores).rev() {
                let len = 1usize << (v_rings - 4 * s).min(4);
                let active = (masks[g][s] as usize) & ((1 << len) - 1);
                let sum = len as i64 - 2 * active.count_ones() as i64;
                suffix[g][s] = sum * suffix[g][s + 1];
            }
        }
        let mut p_jl = vec![0i64; m_jl];
        for lo in 0..tile_rings {
            let w_ring = &w_tile_i8[lo * DEG256..(lo + 1) * DEG256];
            let mut h_dots = [0i64; J_COEFF_ROWS];
            for j in 0..J_COEFF_ROWS {
                let bits = &h_bits[j];
                let mut s = 0i64;
                for c in 0..DEG256 {
                    let v = w_ring[c] as i64;
                    if ((bits[c >> 3] >> (c & 7)) & 1) == 0 { s += v; } else { s -= v; }
                }
                h_dots[j] = s;
            }
            for g in 0..g_groups {
                let lo_sgn = eval_tt_group_sign(&masks[g], lo_cores, lo) as i64;
                let mult = lo_sgn * suffix[g][lo_cores];
                let base = g * J_COEFF_ROWS;
                for j in 0..J_COEFF_ROWS {
                    p_jl[base + j] += mult * h_dots[j];
                }
            }
        }
        let mut p_jl_bytes = Vec::with_capacity(m_jl * 4);
        for &v in &p_jl {
            let vi32 = i32::try_from(v).map_err(|_| PikkuFoldError::JlNormExceeded)?;
            p_jl_bytes.extend_from_slice(&vi32.to_le_bytes());
        }
        tr.absorb_tagged(0x10, &p_jl_bytes);

        let mut lam_grp = [[0u64; MAX_G_GROUPS]; MAX_N_TRACE];
        let mut mu_row = [[0u64; J_COEFF_ROWS]; MAX_N_TRACE];
        for t in 0..n_tr {
            for g in 0..g_groups {
                lam_grp[t][g] = tr.challenge_fq49();
            }
            for j in 0..J_COEFF_ROWS {
                mu_row[t][j] = tr.challenge_fq49();
            }
        }
        let mut ys_tr = [[K8::ZERO; 32]; MAX_N_TRACE];
        let mut h_buf = [0u64; DEG256];
        for t in 0..n_tr {
            h_buf.fill(0);
            for j in 0..J_COEFF_ROWS {
                let muj = mu_row[t][j];
                let neg_muj = fq49_neg(muj);
                let bits = &h_bits[j];
                for c in 0..DEG256 {
                    let add_v = if ((bits[c >> 3] >> (c & 7)) & 1) == 0 { muj } else { neg_muj };
                    h_buf[c] = fq49_add(h_buf[c], add_v);
                }
            }
            dual_k8_functional(&h_buf, &mut ys_tr[t]);
        }

        // Precompute `dual_tile[t][lo]` for `lo in 0..tile_rings`!
        let mut dual_tile = vec![vec![K8::ZERO; tile_rings]; n_tr];
        let mut ring_u = [0u64; DEG256];
        let mut coords_tmp = [K8::ZERO; 32];
        for lo in 0..tile_rings {
            let w_ring = &w_tile_i8[lo * DEG256..(lo + 1) * DEG256];
            for c in 0..DEG256 {
                ring_u[c] = fq49_from_i64(w_ring[c] as i64);
            }
            ring_to_k8_coords(&ring_u, &mut coords_tmp);
            for t in 0..n_tr {
                dual_tile[t][lo] = dot_k8_32(&coords_tmp, &ys_tr[t], tier);
            }
        }

        // Exact trace values `T_t` = `sum_g lam[t][g] * (suffix[g][lo_cores]) * sum_lo lo_sgn(g, lo) * dual_tile[t][lo]`.
        let mut trace_bytes = vec![0u8; n_tr * ext_b];
        for t in 0..n_tr {
            let mut tv = K8::ZERO;
            for g in 0..g_groups {
                let mult = fq49_mul(lam_grp[t][g], fq49_from_i64(suffix[g][lo_cores]));
                let mut inner = K8::ZERO;
                for lo in 0..tile_rings {
                    let lo_sgn = eval_tt_group_sign(&masks[g], lo_cores, lo);
                    inner = if lo_sgn > 0 {
                        inner.add(dual_tile[t][lo])
                    } else {
                        inner.sub(dual_tile[t][lo])
                    };
                }
                tv = tv.add(inner.mul_base(mult));
            }
            tv.pack_for_tier(tier, &mut trace_bytes[t * ext_b..(t + 1) * ext_b]);
        }
        tr.absorb_tagged(0x11, &trace_bytes);

        let mut gamma_tr = [K8::ZERO; MAX_N_TRACE];
        for t in 0..n_tr {
            gamma_tr[t] = tr.challenge_k();
        }
        let _gamma_acc = tr.challenge_k();
        let _alpha_acc = tr.challenge_k();

        // Factored sumcheck over `lo` (`0..tile_bits`) THEN `hi` (`tile_bits..v_rings`)!
        // Because `w` only depends on `lo`, for EVERY group `g` and `t`:
        //   sum_{hi} Pi_hi[g](hi) * sum_{lo} Pi_lo[g](lo) * dual_tile[t][lo]!
        // During rounds `0..tile_bits` (folding `lo`), `hi` is summed into `suffix[g][lo_cores]`,
        // and during rounds `tile_bits..v_rings` (folding `hi`), `w` is CONSTANT `b_after_lo[t]`!
        let mut a_lo_g: Vec<Vec<K8>> = (0..g_groups)
            .map(|g| {
                (0..tile_rings)
                    .map(|lo| {
                        if eval_tt_group_sign(&masks[g], lo_cores, lo) > 0 {
                            K8::ONE
                        } else {
                            K8::from_base(Q49 - 1)
                        }
                    })
                    .collect()
            })
            .collect();
        let mut b_lo_t = dual_tile;
        let mut sc_bytes = Vec::with_capacity(v_rings * 2 * ext_b);
        let mut r_sc = Vec::with_capacity(v_rings);

        // Precompute `hi_mult[g] = sum_{hi} prod_{s >= lo_cores} sign(masks[g][s], hi_s)`!
        let mut hi_mult_fq = [0u64; MAX_G_GROUPS];
        for g in 0..g_groups {
            hi_mult_fq[g] = fq49_from_i64(suffix[g][lo_cores]);
        }

        // First `tile_bits` rounds (variable `lo`):
        for _ in 0..tile_bits {
            let half = a_lo_g[0].len() / 2;
            let mut y0 = K8::ZERO;
            let mut y2 = K8::ZERO;
            for t in 0..n_tr {
                for g in 0..g_groups {
                    let scale = gamma_tr[t].mul_base(fq49_mul(lam_grp[t][g], hi_mult_fq[g]));
                    let ag = &a_lo_g[g];
                    let bt = &b_lo_t[t];
                    let mut s0 = K8::ZERO;
                    let mut s2 = K8::ZERO;
                    for j in 0..half {
                        let a0 = ag[2 * j];
                        let a1 = ag[2 * j + 1];
                        let b0 = bt[2 * j];
                        let b1 = bt[2 * j + 1];
                        s0 = s0.add(a0.mul_for_tier(b0, tier));
                        s2 = s2.add(a1.add(a1.sub(a0)).mul_for_tier(b1.add(b1.sub(b0)), tier));
                    }
                    y0 = y0.add(scale.mul_for_tier(s0, tier));
                    y2 = y2.add(scale.mul_for_tier(s2, tier));
                }
            }
            let mut rd_buf = [0u8; 2 * K8_PACKED_BYTES];
            y0.pack_for_tier(tier, &mut rd_buf[..ext_b]);
            y2.pack_for_tier(tier, &mut rd_buf[ext_b..2 * ext_b]);
            sc_bytes.extend_from_slice(&rd_buf[..2 * ext_b]);
            tr.absorb_tagged(0x20, &rd_buf[..2 * ext_b]);
            let r = tr.challenge_k();
            r_sc.push(r);
            for g in 0..g_groups {
                fold_k_table(&mut a_lo_g[g], r, tier);
            }
            for t in 0..n_tr {
                fold_k_table(&mut b_lo_t[t], r, tier);
            }
        }

        // Now `a_lo_g[g][0]` and `b_lo_t[t][0]` are scalar constants in `K`!
        // Remaining `hi_bits = v_rings - tile_bits` rounds are DEGREE-1 in `hi` (since `w` is periodic)!
        // Combine `w_const_g[g] = sum_t gamma_tr[t] * lam_grp[t][g] * a_lo_g[g][0] * b_lo_t[t][0]`.
        let mut w_const_g = [K8::ZERO; MAX_G_GROUPS];
        for g in 0..g_groups {
            let mut acc = K8::ZERO;
            for t in 0..n_tr {
                acc = acc.add(
                    gamma_tr[t]
                        .mul_base(lam_grp[t][g])
                        .mul_for_tier(a_lo_g[g][0], tier)
                        .mul_for_tier(b_lo_t[t][0], tier),
                );
            }
            w_const_g[g] = acc;
        }
        // Collapse `hi` cores one 4-bit core at a time (each core is ONLY 16 entries -> < 1 ms for N=2^28!!).
        let hi_cores = n_cores - lo_cores;
        for c_idx in 0..hi_cores {
            let s = lo_cores + c_idx;
            let start = s * 4;
            let bits = (start + 4).min(v_rings) - start;
            let len = 1usize << bits;
            // Product of all OTHER remaining hi cores `s' > s`:
            let mut tail_prod = [K8::ONE; MAX_G_GROUPS];
            for g in 0..g_groups {
                tail_prod[g] = w_const_g[g].mul_base(fq49_from_i64(suffix[g][s + 1]));
            }
            // Active core table `cur_g[g][0..len]` of length `<= 16`:
            let mut cur_g: Vec<Vec<K8>> = (0..g_groups)
                .map(|g| {
                    let m = masks[g][s];
                    (0..len)
                        .map(|a| {
                            if ((m >> a) & 1) == 0 { K8::ONE } else { K8::from_base(Q49 - 1) }
                        })
                        .collect()
                })
                .collect();
            for _ in 0..bits {
                let half = cur_g[0].len() / 2;
                let mut y0 = K8::ZERO;
                let mut y2 = K8::ZERO;
                for g in 0..g_groups {
                    let mut s0 = K8::ZERO;
                    let mut s2 = K8::ZERO;
                    for j in 0..half {
                        let a0 = cur_g[g][2 * j];
                        let a1 = cur_g[g][2 * j + 1];
                        s0 = s0.add(a0);
                        s2 = s2.add(a1.add(a1.sub(a0)));
                    }
                    y0 = y0.add(tail_prod[g].mul_for_tier(s0, tier));
                    y2 = y2.add(tail_prod[g].mul_for_tier(s2, tier));
                }
                let mut rd_buf = [0u8; 2 * K8_PACKED_BYTES];
                y0.pack_for_tier(tier, &mut rd_buf[..ext_b]);
                y2.pack_for_tier(tier, &mut rd_buf[ext_b..2 * ext_b]);
                sc_bytes.extend_from_slice(&rd_buf[..2 * ext_b]);
                tr.absorb_tagged(0x20, &rd_buf[..2 * ext_b]);
                let r = tr.challenge_k();
                r_sc.push(r);
                for g in 0..g_groups {
                    fold_k_table(&mut cur_g[g], r, tier);
                }
            }
            for g in 0..g_groups {
                w_const_g[g] = w_const_g[g].mul_for_tier(cur_g[g][0], tier);
            }
        }

        // Terminal `u_fresh_term`: since `w` is periodic in `lo`, `sum_i eq(r_sc, i) * w[i] = sum_lo eq(r_lo, lo) * w_tile[lo]`
        // (because `sum_{hi} eq(r_hi, hi) == 1` identically!!)!
        let mut eq_lo = vec![K8::ONE; 1];
        for &rb in &r_sc[..tile_bits] {
            let om = K8::ONE.sub(rb);
            let old_len = eq_lo.len();
            let mut next = vec![K8::ZERO; old_len * 2];
            for j in 0..old_len {
                let v = eq_lo[j];
                next[j] = v.mul_for_tier(om, tier);
                next[j + old_len] = v.mul_for_tier(rb, tier);
            }
            eq_lo = next;
        }
        let mut acc_coords_fresh = [K8::ZERO; 32];
        for lo in 0..tile_rings {
            let eqi = eq_lo[lo];
            let w_ring = &w_tile_i8[lo * DEG256..(lo + 1) * DEG256];
            for c in 0..DEG256 {
                ring_u[c] = fq49_from_i64(w_ring[c] as i64);
            }
            ring_to_k8_coords(&ring_u, &mut coords_tmp);
            for idx in 0..32 {
                acc_coords_fresh[idx] = acc_coords_fresh[idx].add(eqi.mul_k8(coords_tmp[idx]));
            }
        }
        let mut u_fresh_term = [0u64; DEG256];
        k8_coords_to_ring(&acc_coords_fresh, &mut u_fresh_term);
        let u_acc_packed = [0u8; RING256_Q49_BYTES];
        let mut u_fresh_packed = [0u8; RING256_Q49_BYTES];
        pack_ring256_q49(&u_fresh_term, &mut u_fresh_packed);

        let mut term_both = [0u8; 2 * RING256_Q49_BYTES];
        term_both[..RING256_Q49_BYTES].copy_from_slice(&u_acc_packed);
        term_both[RING256_Q49_BYTES..].copy_from_slice(&u_fresh_packed);
        tr.absorb_tagged(0x30, &term_both);
        let chal_seed = tr.squeeze_32(b"pikkufold-chal-c80");
        let (rej_nonce, chal) = Chal256::sample_rejected_op18::<H>(&chal_seed)
            .ok_or(PikkuFoldError::ChallengeOpNormExceeded)?;

        let mut proof = Vec::with_capacity(params.proof_wire_bytes());
        proof.extend_from_slice(&params.hash_mode.proof_magic());
        proof.push(tier as u8);
        proof.push(params.proj_mode as u8);
        proof.push(params.v_rings);
        proof.push(rej_nonce);
        proof.extend_from_slice(&cur_epoch.to_le_bytes());
        proof.extend_from_slice(&b_fresh.to_le_bytes());
        proof.extend_from_slice(&cm_fresh_dig);
        proof.extend_from_slice(&bps2_bind_digest[..12]);
        proof.extend_from_slice(&trace_bytes);
        proof.extend_from_slice(&sc_bytes);
        proof.extend_from_slice(&p_jl_bytes);
        proof.extend_from_slice(&term_both);
        debug_assert_eq!(proof.len(), params.proof_wire_bytes());

        let v_chal = verify_fold_step::<H>(
            &mut self.acc_state,
            cm_fresh_packed,
            bps2_bind_digest,
            &proof,
        )?;
        debug_assert_eq!(v_chal, chal);
        // Multiplication by the challenge acts independently on each ring.
        let mut tile = vec![[0; DEG256]; tile_rings];
        Self::accumulate(&mut tile, w_tile_i8, &chal);
        self.w_acc = Vec::new();
        self.periodic_w_acc = Some(tile);
        Ok((proof, chal))
    }
}

// ---------------------------------------------------------------------------------------------
// EVM-Native `PikkuFoldKeccak` VK/Merkle Bindings, Zero-Alloc Envelope Verifier & Foundry KATs

/// Domain-separated Keccak-256 verifying-key digest for EVM `PikkuFoldVerifier.bin`:
/// `keccak256("DRGFI/PKFK/VK/v1" || crs_seed || params.descriptor_bytes())`.
#[inline(never)]
pub fn pikkufold_keccak_vk_digest(crs_seed: &[u8; 32], params: &PikkuFoldParams) -> [u8; 32] {
    let desc = params.descriptor_bytes();
    SoftwareKeccak256::hash_slices(&[b"DRGFI/PKFK/VK/v1", crs_seed, &desc])
}

/// Domain-separated Keccak-256 Merkle leaf for `PikkuFoldKeccak` commitments.
#[inline(never)]
pub fn pikkufold_keccak_merkle_leaf(domain: &[u8], data: &[u8]) -> [u8; 32] {
    SoftwareKeccak256::hash_slices(&[b"DRGFI/PKFK/LEAF/v1", domain, data])
}

/// Domain-separated Keccak-256 binary Merkle internal node for `PikkuFoldKeccak` commitments.
#[inline(never)]
pub fn pikkufold_keccak_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    SoftwareKeccak256::hash_slices(&[b"DRGFI/PKFK/NODE/v1", left, right])
}

/// Zero-alloc Keccak-256 Merkle inclusion verifier (`siblings` ordered leaf -> root).
#[inline(never)]
pub fn pikkufold_keccak_verify_merkle(
    leaf: &[u8; 32],
    mut index: u64,
    siblings: &[[u8; 32]],
    expected_root: &[u8; 32],
) -> bool {
    if siblings.len() > 64 || (siblings.len() < 64 && (index >> siblings.len()) != 0) {
        return false;
    }
    let mut cur = *leaf;
    let mut i = 0usize;
    while i < siblings.len() {
        cur = if (index & 1) == 0 {
            pikkufold_keccak_merkle_node(&cur, &siblings[i])
        } else {
            pikkufold_keccak_merkle_node(&siblings[i], &cur)
        };
        index >>= 1;
        i += 1;
    }
    cur == *expected_root
}

/// Deterministic zero-accumulator `cm_acc` Keccak-256 digest at epoch 0 (`kappa * 256 * 8` zero bytes),
/// mirrored as a compile-time constant in `Dreggference.Evm.PikkuFoldVerifier`.
#[inline(never)]
pub fn pikkufold_keccak_zero_cm_acc_digest(kappa: usize) -> [u8; 32] {
    let mut h = dsig_field::keccak::Keccak256::new();
    h.update(b"dsig/pka-cm-acc/v1");
    let zeros = [0u8; 256];
    let total = kappa * DEG256 * 8;
    let mut done = 0usize;
    while done < total {
        h.update(&zeros);
        done += 256;
    }
    h.finalize()
}

/// Deterministic zero-accumulator `u_acc` Keccak-256 digest at epoch 0 (`256 * 8` zero bytes),
/// mirrored as a compile-time constant in `Dreggference.Evm.PikkuFoldVerifier`.
#[inline(never)]
pub fn pikkufold_keccak_zero_u_acc_digest() -> [u8; 32] {
    let mut h = dsig_field::keccak::Keccak256::new();
    h.update(b"dsig/pka-u-acc/v1");
    let zeros = [0u8; 256];
    let mut done = 0usize;
    while done < DEG256 * 8 {
        h.update(&zeros);
        done += 256;
    }
    h.finalize()
}

/// Exact `#![no_std]` zero-alloc verifier for a single-transaction EVM `PikkuFoldKeccak` proof
/// envelope (`crs_seed (32 B) || cm_fresh_packed (kappa * 1568 B) || pkfk_proof`), enforcing:
/// 1. Non-zero `vk_digest` & `statements_root` sentinels;
/// 2. `Standard128` (`>= 128.2b` quantum Core-SVP) `PKFK` epoch-0 validity proof;
/// 3. Exact `vk_digest == pikkufold_keccak_vk_digest(crs_seed, &params)` binding;
/// 4. Complete `TTRP-PikkuFold` Keccak-256 verification (JL norm, `N_tr = 6` trace constants,
///    `v_rings` degree-2 sumcheck rounds over `K_8`, Kronecker-TT `pi_ring`, `6` trace-dual
///    openings, canonical `u_fresh`, and exact Q16 `||c||_op <= 18.0` check).
///
/// Mirrors `Dreggference.Evm.PikkuFoldVerifier.verifyReceipt` bit-for-bit!
#[inline(never)]
pub fn verify_evm_pikkufold_keccak_envelope_with_scratch(
    vk_digest: &[u8; 32],
    statements_root: &[u8; 32],
    envelope: &[u8],
    scratch: &mut PikkuFoldScratch,
) -> Result<Chal256, PikkuFoldError> {
    if vk_digest == &[0u8; 32] || statements_root == &[0u8; 32] {
        return Err(PikkuFoldError::InvalidProof);
    }
    if envelope.len() < 32 + PIKKUFOLD_PROOF_HDR_LEN {
        return Err(PikkuFoldError::InvalidProof);
    }
    let crs_seed: [u8; 32] = envelope[0..32].try_into().unwrap();
    // Peek `(proj_mode, v_rings)` after skipping `crs_seed` + `cm_fresh_packed`:
    // Notice `kappa` is uniquely determined by `(Standard128, proj_mode, v_rings, t_max=64)`.
    // Try `kappa = 4` (LRP) or `kappa = 6` (TTRP) based on the embedded `PKFK` header offset!
    let mut matched_params: Option<PikkuFoldParams> = None;
    for proj in [ProjectionMode::Lrp3Layer, ProjectionMode::Ttrp] {
        // Compute possible `kappa` for this `proj`: for `v_rings in 1..=20` at `Standard128, t_max=64`,
        // check exact proof header offset!
        let mut v_cand = 1u8;
        while v_cand <= MAX_V_RINGS as u8 {
            let p = PikkuFoldParams::build_with_hash(
                SecurityTier::Standard128,
                proj,
                PikkuFoldHashMode::Keccak256,
                v_cand,
                64,
            );
            let hdr_off = 32 + p.cm_packed_bytes();
            if envelope.len() == hdr_off + p.proof_wire_bytes()
                && envelope[hdr_off..hdr_off + 4] == PIKKUFOLD_KECCAK_PROOF_MAGIC
                && envelope[hdr_off + 4] == SecurityTier::Standard128 as u8
                && envelope[hdr_off + 5] == proj as u8
                && envelope[hdr_off + 6] == v_cand
            {
                matched_params = Some(p);
                break;
            }
            v_cand += 1;
        }
        if matched_params.is_some() {
            break;
        }
    }
    let params = matched_params.ok_or(PikkuFoldError::InvalidProof)?;
    if &pikkufold_keccak_vk_digest(&crs_seed, &params) != vk_digest {
        return Err(PikkuFoldError::InvalidParams);
    }
    let cm_bytes = params.cm_packed_bytes();
    let cm_fresh_packed = &envelope[32..32 + cm_bytes];
    let proof = &envelope[32 + cm_bytes..];

    // Check epoch == 0 (single-tx standalone validity envelope).
    let proof_epoch = u32::from_le_bytes([proof[8], proof[9], proof[10], proof[11]]);
    if proof_epoch != 0 {
        return Err(PikkuFoldError::EpochMismatch);
    }
    let rej_nonce = proof[7];
    if rej_nonce >= CHAL256_MAX_TRIALS {
        return Err(PikkuFoldError::ChallengeOpNormExceeded);
    }
    let b_fresh = u64::from_le_bytes([
        proof[12], proof[13], proof[14], proof[15], proof[16], proof[17], proof[18], proof[19],
    ]);
    if b_fresh == 0 || b_fresh > params.b_fresh {
        return Err(PikkuFoldError::JlNormExceeded);
    }
    let cm_fresh_dig = SoftwareKeccak256::hash_slices(&[b"dsig/cm-fresh/v1", cm_fresh_packed]);
    if cm_fresh_dig[..] != proof[20..52] {
        return Err(PikkuFoldError::CmFreshDigestMismatch);
    }
    // Enforce canonical header bytes `52..64 == statements_root[..12]` (`M6`).
    if proof[52..64] != statements_root[..12] {
        return Err(PikkuFoldError::InvalidProof);
    }
    // Canonical-validate ALL `kappa` rows of `cm_fresh_packed` upfront (`M8`).
    let mut r_check = 0usize;
    while r_check < params.kappa as usize {
        let p_off = r_check * RING256_Q49_BYTES;
        if !unpack_ring256_q49(
            &cm_fresh_packed[p_off..p_off + RING256_Q49_BYTES],
            &mut scratch.ring_a,
        ) {
            return Err(PikkuFoldError::NonCanonicalField);
        }
        r_check += 1;
    }

    let tier = params.tier;
    let ext_b = params.ext_bytes();
    let n_tr = params.n_trace as usize;
    let v_rings = params.v_rings as usize;
    let m_jl = params.m_jl();
    let g_groups = params.g_groups as usize;

    let off_trace = PIKKUFOLD_PROOF_HDR_LEN;
    let off_sc = off_trace + n_tr * ext_b;
    let off_jl = off_sc + v_rings * 2 * ext_b;
    let off_u_acc = off_jl + m_jl * 4;
    let off_u_fresh = off_u_acc + RING256_Q49_BYTES;

    let jl_limit_sq = (m_jl as u128) * (b_fresh as u128) * (b_fresh as u128);
    let mut jl_norm_sq = 0u128;
    let mut idx = 0usize;
    while idx < m_jl {
        let p = off_jl + idx * 4;
        let v = i32::from_le_bytes([proof[p], proof[p + 1], proof[p + 2], proof[p + 3]]) as i64;
        jl_norm_sq = jl_norm_sq.saturating_add((v * v) as u128);
        idx += 1;
    }
    if jl_norm_sq > jl_limit_sq {
        return Err(PikkuFoldError::JlNormExceeded);
    }

    let mut tr = FsTranscript::<SoftwareKeccak256>::new(tier, PikkuFoldHashMode::Keccak256.fs_protocol_tag());
    let desc = params.descriptor_bytes();
    let cm_acc_dig = pikkufold_keccak_zero_cm_acc_digest(params.kappa as usize);
    let u_acc_dig = pikkufold_keccak_zero_u_acc_digest();
    let zero_r_acc = [0u8; MAX_V_RINGS * K8_PACKED_BYTES];
    tr.absorb_tagged(0x01, &desc);
    tr.absorb_tagged(0x02, &crs_seed);
    tr.absorb_tagged(0x03, &0u32.to_le_bytes());
    tr.absorb_tagged(0x04, &cm_acc_dig);
    tr.absorb_tagged(0x05, &u_acc_dig);
    tr.absorb_tagged(0x06, &zero_r_acc[..v_rings * ext_b]);
    tr.absorb_tagged(0x07, &0u64.to_le_bytes());
    tr.absorb_tagged(0x08, &cm_fresh_dig);
    tr.absorb_tagged(0x09, &b_fresh.to_le_bytes());
    tr.absorb_tagged(0x0A, statements_root);

    let tt_seed = tr.squeeze_32(b"ttrp-seed");
    tr.absorb_tagged(0x10, &proof[off_jl..off_jl + m_jl * 4]);

    let mut t = 0usize;
    while t < n_tr {
        let mut g = 0usize;
        while g < g_groups {
            scratch.lam_grp[t][g] = tr.challenge_fq49();
            g += 1;
        }
        let mut j = 0usize;
        while j < J_COEFF_ROWS {
            scratch.mu_row[t][j] = tr.challenge_fq49();
            j += 1;
        }
        let tv = K8::unpack_for_tier(tier, &proof[off_trace + t * ext_b..off_trace + (t + 1) * ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        let mut rhs = 0u64;
        let mut gg = 0usize;
        while gg < g_groups {
            let mut row_sum = 0u64;
            let mut jj = 0usize;
            while jj < J_COEFF_ROWS {
                let p = off_jl + (gg * J_COEFF_ROWS + jj) * 4;
                let pv = i32::from_le_bytes([proof[p], proof[p + 1], proof[p + 2], proof[p + 3]]) as i64;
                row_sum = fq49_add(row_sum, fq49_mul(scratch.mu_row[t][jj], fq49_from_i64(pv)));
                jj += 1;
            }
            rhs = fq49_add(rhs, fq49_mul(scratch.lam_grp[t][gg], row_sum));
            gg += 1;
        }
        if tv.const_term() != rhs {
            return Err(PikkuFoldError::TraceConstantMismatch);
        }
        scratch.trace_vals[t] = tv;
        t += 1;
    }
    tr.absorb_tagged(0x11, &proof[off_trace..off_trace + n_tr * ext_b]);

    let mut t2 = 0usize;
    while t2 < n_tr {
        scratch.gamma_tr[t2] = tr.challenge_k();
        t2 += 1;
    }
    let _gamma_acc = tr.challenge_k();
    let _alpha_acc = tr.challenge_k();

    let mut claim = K8::ZERO;
    let mut t3 = 0usize;
    while t3 < n_tr {
        claim = claim.add(scratch.gamma_tr[t3].mul_for_tier(scratch.trace_vals[t3], tier));
        t3 += 1;
    }
    let mut rd = 0usize;
    while rd < v_rings {
        let ro = off_sc + rd * 2 * ext_b;
        let y0 = K8::unpack_for_tier(tier, &proof[ro..ro + ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        let y2 = K8::unpack_for_tier(tier, &proof[ro + ext_b..ro + 2 * ext_b])
            .ok_or(PikkuFoldError::NonCanonicalField)?;
        tr.absorb_tagged(0x20, &proof[ro..ro + 2 * ext_b]);
        let r = tr.challenge_k();
        claim = reduce_deg2_k(claim, y0, y2, r, tier);
        scratch.r_sc[rd] = r;
        rd += 1;
    }
    tr.absorb_tagged(0x30, &proof[off_u_acc..off_u_acc + 2 * RING256_Q49_BYTES]);
    let chal_seed = tr.squeeze_32(b"pikkufold-chal-c80");

    // Epoch 0: `u_acc_term` bytes MUST be identically zero.
    let mut z = 0usize;
    while z < RING256_Q49_BYTES {
        if proof[off_u_acc + z] != 0 {
            return Err(PikkuFoldError::SumcheckBoundaryMismatch);
        }
        z += 1;
    }
    if !unpack_ring256_q49(&proof[off_u_fresh..off_u_fresh + RING256_Q49_BYTES], &mut scratch.ring_a) {
        return Err(PikkuFoldError::NonCanonicalField);
    }
    ring_to_k8_coords(&scratch.ring_a, &mut scratch.coords_a);
    eval_ttrp_ring_mle::<SoftwareKeccak256>(
        &tt_seed,
        &scratch.r_sc[..v_rings],
        g_groups,
        tier,
        &mut scratch.pi_ring,
    );
    let mut expected = K8::ZERO;
    let mut t4 = 0usize;
    while t4 < n_tr {
        let mut pi_t = K8::ZERO;
        let mut gg = 0usize;
        while gg < g_groups {
            pi_t = pi_t.add(scratch.pi_ring[gg].mul_base(scratch.lam_grp[t4][gg]));
            gg += 1;
        }
        let dual_val = eval_trace_dual_term::<SoftwareKeccak256>(
            &tt_seed,
            &scratch.mu_row[t4],
            &scratch.coords_a,
            tier,
            &mut scratch.h_scratch,
            &mut scratch.coords_b,
        );
        expected = expected.add(
            scratch.gamma_tr[t4]
                .mul_for_tier(pi_t, tier)
                .mul_for_tier(dual_val, tier),
        );
        t4 += 1;
    }
    if claim != expected {
        return Err(PikkuFoldError::SumcheckBoundaryMismatch);
    }
    let chal = Chal256::sample::<SoftwareKeccak256>(&chal_seed, rej_nonce);
    if !chal.check_op_norm_le_18_q16() {
        return Err(PikkuFoldError::ChallengeOpNormExceeded);
    }
    Ok(chal)
}

/// Assemble the canonical single-transaction EVM `PikkuFoldVerifier.bin` proof envelope:
/// `crs_seed (32 B) || cm_fresh_packed (kappa * 1568 B) || pkfk_proof`.
#[cfg(feature = "alloc")]
pub fn encode_evm_pikkufold_proof(
    crs_seed: &[u8; 32],
    cm_fresh_packed: &[u8],
    pkfk_proof: &[u8],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(32 + cm_fresh_packed.len() + pkfk_proof.len());
    out.extend_from_slice(crs_seed);
    out.extend_from_slice(cm_fresh_packed);
    out.extend_from_slice(pkfk_proof);
    out
}

/// Lower-case hex encoding helper (zero external dependencies) for Foundry `vm.etch` KAT fixtures.
#[cfg(feature = "alloc")]
pub fn pikkufold_bytes_to_hex(bytes: &[u8]) -> alloc::string::String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = alloc::string::String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Real Rust-generated EVM `PikkuFoldKeccak` KAT fixture (positive + 1-bit tamper cases) for
/// Foundry `vm.etch` verification against Lean-emitted `PikkuFoldVerifier.bin`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct EvmPikkuFoldKat {
    pub params: PikkuFoldParams,
    pub vk_digest: [u8; 32],
    pub statements_root: [u8; 32],
    pub proof_envelope: Vec<u8>,
    pub vk_digest_hex: alloc::string::String,
    pub statements_root_hex: alloc::string::String,
    pub proof_envelope_hex: alloc::string::String,
}

/// Generate and self-verify a real `Standard128` `PikkuFoldKeccak` EVM KAT fixture for a dense
/// witness `w_fresh_i8` and commitment `cm_fresh_packed`, returning both raw bytes and lowercase
/// hex strings ready for Foundry `vm.readFile` / `hex"..."` KAT tests!
#[cfg(feature = "alloc")]
pub fn build_evm_pikkufold_keccak_kat(
    params: PikkuFoldParams,
    crs_seed: [u8; 32],
    statements_root: [u8; 32],
    w_fresh_i8: &[i8],
    cm_fresh_packed: &[u8],
) -> Result<EvmPikkuFoldKat, PikkuFoldError> {
    if params.hash_mode != PikkuFoldHashMode::Keccak256 || params.tier != SecurityTier::Standard128 {
        return Err(PikkuFoldError::InvalidParams);
    }
    let mut prover = PikkuFoldProverState::new([0u8; 32], crs_seed, params);
    let (pkfk_proof, _chal) = prover.prove_fold_step::<SoftwareKeccak256>(
        w_fresh_i8,
        params.b_fresh,
        cm_fresh_packed,
        &statements_root,
    )?;
    let vk_digest = pikkufold_keccak_vk_digest(&crs_seed, &params);
    let proof_envelope = encode_evm_pikkufold_proof(&crs_seed, cm_fresh_packed, &pkfk_proof);
    let mut scratch = alloc::boxed::Box::new(PikkuFoldScratch::zeroed());
    verify_evm_pikkufold_keccak_envelope_with_scratch(
        &vk_digest,
        &statements_root,
        &proof_envelope,
        &mut scratch,
    )?;
    Ok(EvmPikkuFoldKat {
        params,
        vk_digest,
        statements_root,
        vk_digest_hex: pikkufold_bytes_to_hex(&vk_digest),
        statements_root_hex: pikkufold_bytes_to_hex(&statements_root),
        proof_envelope_hex: pikkufold_bytes_to_hex(&proof_envelope),
        proof_envelope,
    })
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::radix8_ajtai::{Radix8AjtaiCrs, Radix8Modulus};
    use crate::ring71::root_hermite_delta0_pow2;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn software_sha256_matches_nist_test_vectors() {
        let h_empty = SoftwareSha256::hash_slices(&[b""]);
        assert_eq!(
            h_empty,
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
                0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
                0x78, 0x52, 0xb8, 0x55
            ]
        );
        let h_abc = SoftwareSha256::hash_slices(&[b"a", b"bc"]);
        assert_eq!(
            h_abc,
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
                0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
                0xf2, 0x00, 0x15, 0xad
            ]
        );
    }

    #[test]
    fn k8_subalgebra_crt_roundtrip_and_trace_dual_exact() {
        let mut rng = SplitMix64::new(49256);
        let u: [u64; DEG256] = core::array::from_fn(|_| rng.next_u64() % Q49);
        let h: [u64; DEG256] = core::array::from_fn(|_| rng.next_u64() % Q49);
        let mut coords = [K8::ZERO; 32];
        ring_to_k8_coords(&u, &mut coords);
        let mut rec = [0u64; DEG256];
        k8_coords_to_ring(&coords, &mut rec);
        assert_eq!(rec, u);

        let mut ys = [K8::ZERO; 32];
        dual_k8_functional(&h, &mut ys);
        let val = dot_k8_32(&coords, &ys, SecurityTier::Standard128);
        let mut dot_direct = 0u64;
        for i in 0..DEG256 {
            dot_direct = fq49_add(dot_direct, fq49_mul(h[i], u[i]));
        }
        assert_eq!(val.const_term(), dot_direct);

        // Verify exact K_8 and K_4 linearity under `embed(lam) * u`!
        let lam8 = K8(core::array::from_fn(|_| rng.next_u64() % Q49));
        let mut scaled_coords = [K8::ZERO; 32];
        for i in 0..32 {
            scaled_coords[i] = lam8.mul_k8(coords[i]);
        }
        let val_scaled = dot_k8_32(&scaled_coords, &ys, SecurityTier::Standard128);
        assert_eq!(val_scaled, lam8.mul_k8(val));

        let lam4 = K8::from_k4(core::array::from_fn(|_| rng.next_u64() % Q49));
        let mut scaled_coords4 = [K8::ZERO; 32];
        for i in 0..32 {
            scaled_coords4[i] = lam4.mul_k8(coords[i]);
        }
        let val4 = dot_k8_32(&coords, &ys, SecurityTier::Everyday80);
        let val4_scaled = dot_k8_32(&scaled_coords4, &ys, SecurityTier::Everyday80);
        assert_eq!(val4_scaled, lam4.mul_k4(val4));
    }

    #[test]
    fn deployed_n28_params_satisfy_core_svp_and_wire_budgets_for_both_tiers() {
        let e80 = PikkuFoldParams::everyday80(20);
        let s128 = PikkuFoldParams::standard128(20);
        let s128_lrp = PikkuFoldParams::standard128_lrp(20);

        let d0_e80 = root_hermite_delta0_pow2(
            e80.extracted_beta_sis() * e80.extracted_beta_sis(),
            e80.kappa as usize,
            DEG256,
            Q49,
        );
        let d0_s128 = root_hermite_delta0_pow2(
            s128.extracted_beta_sis() * s128.extracted_beta_sis(),
            s128.kappa as usize,
            DEG256,
            Q49,
        );
        let d0_lrp = root_hermite_delta0_pow2(
            s128_lrp.extracted_beta_sis() * s128_lrp.extracted_beta_sis(),
            s128_lrp.kappa as usize,
            DEG256,
            Q49,
        );
        assert!(d0_e80 <= 1.0045, "Everyday80 delta0={d0_e80}");
        assert!(d0_s128 <= 1.003409, "Standard128 TTRP delta0={d0_s128}");
        assert!(d0_lrp <= 1.003409, "Standard128 LRP delta0={d0_lrp}");
        assert_eq!(e80.kappa, 4);
        assert_eq!(s128.kappa, 6);
        assert_eq!(s128_lrp.kappa, 6, "Lrp3Layer executing TTRP must size kappa with S_JL = 1024");
        assert_eq!(e80.m_jl(), 320);
        assert_eq!(s128.m_jl(), 544);
        assert!(e80.proof_wire_bytes() <= 6 * 1024, "e80={}", e80.proof_wire_bytes());
        assert!(s128.proof_wire_bytes() <= 8 * 1024, "s128={}", s128.proof_wire_bytes());
        assert!(pka_state_bytes(e80.kappa as usize) <= 18 * 1024);
        assert!(pka_state_bytes(s128.kappa as usize) <= 24 * 1024);
    }

    #[test]
    fn q16_spectral_checker_accepts_op18_and_rejects_op19_deterministically() {
        // Construct an explicit challenge with `||c||_op >= 19.0`:
        // Setting indices `0..80` all `+1` gives `|c(zeta_512)| = |sum_{k=0}^{79} e^{i k pi/256}| ≈ 76.7 >> 19`!
        let all_pos_block = Chal256 {
            indices: core::array::from_fn(|k| k as u8),
            pos: [true; CHAL256_WEIGHT],
        };
        assert!(!all_pos_block.check_op_norm_le_18_q16());

        // Find a natural C_{80,0} sample whose real operator norm is in `[19.0, 20.0)` and verify rejection!
        let mut found_op19 = false;
        for seed_byte in 0u8..=255 {
            let c = Chal256::sample::<SoftwareSha256>(&[seed_byte; 32], 0);
            let op_q16 = (c.max_op_norm_sq_q16() as f64).sqrt() / 65536.0;
            if (19.0..20.0).contains(&op_q16) {
                assert!(!c.check_op_norm_le_18_q16());
                found_op19 = true;
                break;
            }
        }
        assert!(found_op19, "must find a natural ||c||_op in [19, 20) sample");

        // Verify 64-trial rejection finds a valid `||c||_op <= 18.0` challenge and cross-check with exact f64!
        let (nonce, ok_c) = Chal256::sample_rejected_op18::<SoftwareSha256>(&[0xAB; 32]).unwrap();
        assert!(nonce < CHAL256_MAX_TRIALS);
        assert!(ok_c.check_op_norm_le_18_q16());
        let mut max_f64 = 0.0f64;
        for j in 0..128 {
            let theta = (2 * j + 1) as f64 * core::f64::consts::PI / 256.0;
            let (mut re, mut im) = (0.0, 0.0);
            for k in 0..CHAL256_WEIGHT {
                let s = if ok_c.pos[k] { 1.0 } else { -1.0 };
                let a = ok_c.indices[k] as f64 * theta;
                re += s * a.cos();
                im += s * a.sin();
            }
            max_f64 = max_f64.max((re * re + im * im).sqrt());
        }
        assert!(max_f64 <= 18.0, "Q16 checker must certify real ||c||_op <= 18.0 (got {max_f64})");
    }

    fn commit_witness_packed(crs: &Radix8AjtaiCrs, w_i8: &[i8]) -> Vec<u8> {
        let cm_rings = crs.commit_vector_ring_schoolbook(w_i8);
        let mut out = vec![0u8; crs.kappa * RING256_Q49_BYTES];
        for (r, poly) in cm_rings.iter().enumerate() {
            let dst: &mut [u8; RING256_Q49_BYTES] =
                (&mut out[r * RING256_Q49_BYTES..(r + 1) * RING256_Q49_BYTES])
                    .try_into()
                    .unwrap();
            pack_ring256_q49(poly, dst);
        }
        out
    }

    #[test]
    fn multi_epoch_folding_and_negative_rejections_for_both_tiers() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let v_rings = 4u8; // 16 rings = 4,096 weights for rapid multi-epoch dense test
            let params = PikkuFoldParams::build(tier, ProjectionMode::Ttrp, v_rings, 64);
            let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << v_rings, [0x77; 32]);
            let mut prover = PikkuFoldProverState::new([0x11; 32], [0x77; 32], params);

            let mut rng = SplitMix64::new(4444 + tier as u64);
            for ep in 0..3u32 {
                let w: Vec<i8> = (0..(1 << v_rings) * DEG256)
                    .map(|_| ((rng.next_u64() % 3) as i8) - 1)
                    .collect();
                let cm_packed = commit_witness_packed(&crs, &w);
                let bps2_bind = [ep as u8 + 1; 32];
                let before_state = prover.acc_state.clone();
                let (proof, chal) = prover
                    .prove_fold_step::<SoftwareSha256>(&w, params.b_fresh, &cm_packed, &bps2_bind)
                    .expect("honest fold step must verify");
                assert_eq!(proof.len(), params.proof_wire_bytes());
                assert!(chal.check_op_norm_le_18_q16());

                // Negative 1: Corrupt `rej_nonce` to a trial whose challenge has `||c||_op > 18` -> MUST REJECT!
                let mut bad_nonce_proof = proof.clone();
                // Try nonces 0..64 to find a rejected `||c||_op > 18` trial for this exact transcript!
                let mut tested_op_rej = false;
                for bad_n in 0..CHAL256_MAX_TRIALS {
                    if bad_n == proof[7] {
                        continue;
                    }
                    bad_nonce_proof[7] = bad_n;
                    let mut st_try = before_state.clone();
                    if let Err(PikkuFoldError::ChallengeOpNormExceeded) =
                        verify_fold_step::<SoftwareSha256>(&mut st_try, &cm_packed, &bps2_bind, &bad_nonce_proof)
                    {
                        tested_op_rej = true;
                        break;
                    }
                }
                assert!(tested_op_rej, "must reject a trial nonce with ||c||_op > 18");

                // Negative 2: Overflow `p_JL` norm -> MUST REJECT with `JlNormExceeded`!
                let mut bad_jl_proof = proof.clone();
                let off_jl = PIKKUFOLD_PROOF_HDR_LEN
                    + (params.n_trace as usize) * params.ext_bytes()
                    + (params.v_rings as usize) * 2 * params.ext_bytes();
                bad_jl_proof[off_jl..off_jl + 4].copy_from_slice(&i32::MAX.to_le_bytes());
                let mut st_jl = before_state.clone();
                assert_eq!(
                    verify_fold_step::<SoftwareSha256>(&mut st_jl, &cm_packed, &bps2_bind, &bad_jl_proof),
                    Err(PikkuFoldError::JlNormExceeded)
                );

                // Negative 3: Flip sumcheck round byte -> MUST REJECT with `SumcheckBoundaryMismatch`!
                let mut bad_sc_proof = proof.clone();
                let off_sc = PIKKUFOLD_PROOF_HDR_LEN + (params.n_trace as usize) * params.ext_bytes();
                bad_sc_proof[off_sc] ^= 0x01;
                let mut st_sc = before_state.clone();
                assert_eq!(
                    verify_fold_step::<SoftwareSha256>(&mut st_sc, &cm_packed, &bps2_bind, &bad_sc_proof),
                    Err(PikkuFoldError::SumcheckBoundaryMismatch)
                );
            }

            // Verify accumulated integer witness `w_acc` actually opens `cm_acc` in `PKA1`!
            let w_acc_flat_rings = &prover.w_acc;
            let q = Q49;
            for r in 0..params.kappa as usize {
                let mut expected_row = [0u64; DEG256];
                for j in 0..(1 << v_rings) {
                    let w_poly: [u64; DEG256] =
                        core::array::from_fn(|t| fq49_from_i64(w_acc_flat_rings[j][t]));
                    let prod = crate::radix8_ajtai::negacyclic_mul_256_q49(&crs.a_rings[r][j], &w_poly);
                    for c in 0..DEG256 {
                        let s = expected_row[c] + prod[c];
                        expected_row[c] = if s >= q { s - q } else { s };
                    }
                }
                let mut stored_row = [0u64; DEG256];
                read_ring_u64s_from_state(&prover.acc_state, PKA_OFF_CM_ACC + r * DEG256 * 8, &mut stored_row);
                assert_eq!(stored_row, expected_row, "homomorphic cm_acc must equal A * w_acc!");
            }

            let report = verify_checkpoint_opening::<SoftwareSha256>(&prover.acc_state, &prover.w_acc).unwrap();
            let mut wrong = prover.acc_state.clone();
            wrong[PKA_OFF_U_ACC] ^= 1;
            assert_eq!(verify_checkpoint_opening::<SoftwareSha256>(&wrong, &prover.w_acc),
                Err(PikkuFoldError::SumcheckBoundaryMismatch));
            wrong = prover.acc_state.clone();
            wrong[PKA_OFF_CM_ACC] ^= 1;
            assert_eq!(verify_checkpoint_opening::<SoftwareSha256>(&wrong, &prover.w_acc),
                Err(PikkuFoldError::DeciderDigestMismatch));
            let mut bad_opening = prover.w_acc.clone();
            bad_opening[0][0] = i64::MIN;
            assert_eq!(verify_checkpoint_opening::<SoftwareSha256>(&prover.acc_state, &bad_opening),
                Err(PikkuFoldError::JlNormExceeded));
            let cm_dig = pka_cm_acc_digest::<SoftwareSha256>(&prover.acc_state, params.kappa as usize);
            let mut wrong_dig = cm_dig;
            wrong_dig[0] ^= 0xFF;
            assert_eq!(
                apply_periodic_decider::<SoftwareSha256>(&mut prover.acc_state, &wrong_dig, &[0x99; 32]),
                Err(PikkuFoldError::DeciderDigestMismatch)
            );
            apply_periodic_decider::<SoftwareSha256>(&mut prover.acc_state, &cm_dig, &report)
                .expect("periodic decider must finalize and reset accumulator");
            assert_eq!(prover.acc_state[PKA_OFF_DECIDER_READY], 1);
            assert_eq!(
                u32::from_le_bytes(prover.acc_state[PKA_OFF_EPOCH_COUNT..PKA_OFF_EPOCH_COUNT + 4].try_into().unwrap()),
                0
            );
            // The cleared epoch count must also retire the previous integer
            // opening when the host advances into the next window.
            let mut w = vec![0; (1 << v_rings) * DEG256];
            w[19] = 1;
            let cm = commit_witness_packed(&crs, &w);
            for r in 0..params.kappa as usize {
                let expected = commit_ternary_row(&crs.a_rings[r], &w).unwrap();
                let mut ring = [0; DEG256];
                assert!(unpack_ring256_q49(&cm[r * RING256_Q49_BYTES..], &mut ring));
                assert_eq!(ring, expected);
            }
            prover.prove_fold_step::<SoftwareSha256>(&w, params.b_fresh, &cm, &[23;32]).unwrap();
            verify_checkpoint_opening::<SoftwareSha256>(&prover.acc_state, &prover.w_acc).unwrap();
        }
    }

    #[test]
    fn periodic_then_dense_matches_two_dense_epochs() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let params = PikkuFoldParams::build(tier, ProjectionMode::Ttrp, 5, 64);
            let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 32, [7; 32]);
            let mut dense = PikkuFoldProverState::new([1; 32], [7; 32], params);
            let mut tiled = dense.clone();
            let mut tile = vec![0; 16 * DEG256];
            tile[31] = 1;
            tile[DEG256 + 252] = -1;
            let mut w = tile.repeat(2);
            let cm = commit_witness_packed(&crs, &w);
            let b = params.b_fresh;
            let reference = dense.prove_fold_step::<SoftwareSha256>(&w, b, &cm, &[2; 32]).unwrap();
            let first = tiled.prove_fold_step_periodic_n28::<SoftwareSha256>(&tile, b, &cm, &[2; 32]).unwrap();
            assert_eq!(first, reference);
            assert!(tiled.w_acc.is_empty());
            assert_eq!(tiled.clone().materialize_opening(), dense.w_acc);
            assert_eq!(tiled.prove_fold_step_periodic_n28::<SoftwareSha256>(&tile, b, &cm, &[2; 32]),
                Err(PikkuFoldError::InvalidParams));
            w[177] = -1;
            let cm = commit_witness_packed(&crs, &w);
            let reference = dense.prove_fold_step::<SoftwareSha256>(&w, b, &cm, &[3; 32]).unwrap();
            assert_eq!(tiled.prove_fold_step::<SoftwareSha256>(&w, b, &cm, &[3; 32]).unwrap(), reference);
            assert_eq!(tiled.acc_state, dense.acc_state);
            assert_eq!(tiled.w_acc, dense.w_acc);
            verify_checkpoint_opening::<SoftwareSha256>(&tiled.acc_state, &tiled.w_acc).unwrap();
        }
    }

    #[test]
    fn table_folding_preserves_allocation_and_matches_interpolation() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let mut table: Vec<_> = (0..64).map(|i| K8::ONE.mul_base(i * i + 11)).collect();
            let initial = table.as_ptr();
            let r = K8::ONE.mul_base(7);
            while table.len() > 1 {
                let expected: Vec<_> = table.chunks_exact(2).map(|p| {
                    p[0].mul_for_tier(K8::ONE.sub(r), tier).add(p[1].mul_for_tier(r, tier))
                }).collect();
                fold_k_table(&mut table, r, tier);
                assert_eq!(table.as_ptr(), initial);
                assert_eq!(table, expected);
            }
        }
    }

    #[test]
    fn n28_storage_and_kat_profile() {
        let everyday = PikkuFoldParams::build(SecurityTier::Everyday80, ProjectionMode::Ttrp, 20, 64);
        assert_eq!(everyday.dense_fresh_table_bytes(), 512 << 20);
        let standard = PikkuFoldParams::standard128_lrp_keccak(20);
        assert_eq!(standard.dense_fresh_table_bytes(), 768 << 20);
        assert_eq!(standard.kappa, 6);
    }

    #[test]
    fn full_n28_268m_weights_proof_verifies_for_both_everyday80_and_standard128() {
        let mut rng = SplitMix64::new(28_2026);
        let tile: Vec<i8> = (0..16 * DEG256)
            .map(|_| ((rng.next_u64() % 3) as i8) - 1)
            .collect();
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let params = PikkuFoldParams::build(tier, ProjectionMode::Ttrp, 20, 64);
            let cm_fresh = vec![0u8; params.cm_packed_bytes()];
            let mut prover = PikkuFoldProverState::new([0x22; 32], [0x33; 32], params);
            let (proof, chal) = prover
                .prove_fold_step_periodic_n28::<SoftwareSha256>(&tile, params.b_fresh, &cm_fresh, &[0x44; 32])
                .expect("full N=2^28 proof must verify");
            assert!(chal.check_op_norm_le_18_q16());
            assert_eq!(proof.len(), params.proof_wire_bytes());
        }
    }

    #[test]
    fn software_keccak256_matches_ethereum_vectors() {
        let h_empty = SoftwareKeccak256::hash_slices(&[b""]);
        assert_eq!(
            pikkufold_bytes_to_hex(&h_empty),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        let h_abc = SoftwareKeccak256::hash_slices(&[b"a", b"bc"]);
        assert_eq!(
            pikkufold_bytes_to_hex(&h_abc),
            "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
        );
    }

    #[test]
    fn pikkufold_keccak_standard128_multi_epoch_merkle_and_evm_kat_verification() {
        for proj in [ProjectionMode::Lrp3Layer, ProjectionMode::Ttrp] {
            let v_rings = 4u8;
            let params = PikkuFoldParams::build_with_hash(
                SecurityTier::Standard128,
                proj,
                PikkuFoldHashMode::Keccak256,
                v_rings,
                64,
            );
            // Enforce >= 128.2b quantum Core-SVP (`delta_0 <= 1.003409`)!
            let d0 = root_hermite_delta0_pow2(
                params.extracted_beta_sis() * params.extracted_beta_sis(),
                params.kappa as usize,
                DEG256,
                Q49,
            );
            assert!(d0 <= 1.003409, "PikkuFoldKeccak Standard128 delta0={d0}");

            let crs_seed = [0x6B; 32];
            let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << v_rings, crs_seed);
            let mut rng = SplitMix64::new(0x504B_464B + proj as u64);
            let w0: Vec<i8> = (0..(1 << v_rings) * DEG256)
                .map(|_| ((rng.next_u64() % 3) as i8) - 1)
                .collect();
            let cm0 = commit_witness_packed(&crs, &w0);
            let stmt0 = SoftwareKeccak256::hash_slices(&[b"DRGFI/TEST/STMT/v1", &[proj as u8]]);

            // 1. Real Rust -> EVM hex KAT fixture + standalone zero-alloc envelope verifier!
            let kat = build_evm_pikkufold_keccak_kat(params, crs_seed, stmt0, &w0, &cm0)
                .expect("EVM PikkuFoldKeccak KAT must self-verify");
            assert_eq!(kat.vk_digest_hex.len(), 64);
            assert_eq!(kat.statements_root_hex.len(), 64);
            assert_eq!(kat.proof_envelope_hex.len(), kat.proof_envelope.len() * 2);

            // 1-bit tamper rejections on EVM envelope:
            let mut scratch = alloc::boxed::Box::new(PikkuFoldScratch::zeroed());
            // (a) Non-zero sentinel rejection (Nomad defense)
            assert_eq!(
                verify_evm_pikkufold_keccak_envelope_with_scratch(&[0u8; 32], &stmt0, &kat.proof_envelope, &mut scratch),
                Err(PikkuFoldError::InvalidProof)
            );
            assert_eq!(
                verify_evm_pikkufold_keccak_envelope_with_scratch(&kat.vk_digest, &[0u8; 32], &kat.proof_envelope, &mut scratch),
                Err(PikkuFoldError::InvalidProof)
            );
            // (b) 1-bit flip in `statements_root`
            let mut bad_stmt = stmt0;
            bad_stmt[0] ^= 1;
            assert!(verify_evm_pikkufold_keccak_envelope_with_scratch(&kat.vk_digest, &bad_stmt, &kat.proof_envelope, &mut scratch).is_err());
            // (c) 1-bit flip in `cm_fresh_packed`
            let mut bad_cm = kat.proof_envelope.clone();
            bad_cm[32] ^= 1;
            assert_eq!(
                verify_evm_pikkufold_keccak_envelope_with_scratch(&kat.vk_digest, &stmt0, &bad_cm, &mut scratch),
                Err(PikkuFoldError::CmFreshDigestMismatch)
            );
            // (d) 1-bit flip in sumcheck round
            let mut bad_sc = kat.proof_envelope.clone();
            let off_sc = 32 + params.cm_packed_bytes() + PIKKUFOLD_PROOF_HDR_LEN + (params.n_trace as usize) * params.ext_bytes();
            bad_sc[off_sc] ^= 1;
            assert_eq!(
                verify_evm_pikkufold_keccak_envelope_with_scratch(&kat.vk_digest, &stmt0, &bad_sc, &mut scratch),
                Err(PikkuFoldError::SumcheckBoundaryMismatch)
            );

            // 2. Multi-epoch Keccak folding + cross-mode Sha256 rejection!
            let mut prover = PikkuFoldProverState::new([0x11; 32], crs_seed, params);
            let before0 = prover.acc_state.clone();
            let (proof0, _) = prover
                .prove_fold_step::<SoftwareKeccak256>(&w0, params.b_fresh, &cm0, &stmt0)
                .expect("epoch 0 Keccak fold must pass");
            assert_eq!(&proof0[0..4], &PIKKUFOLD_KECCAK_PROOF_MAGIC);
            let mut st_wrong_oracle = before0;
            assert_eq!(
                verify_fold_step::<SoftwareSha256>(&mut st_wrong_oracle, &cm0, &stmt0, &proof0),
                Err(PikkuFoldError::InvalidParams)
            );

            // Epoch 1 chained Keccak fold
            let w1: Vec<i8> = (0..(1 << v_rings) * DEG256)
                .map(|_| ((rng.next_u64() % 3) as i8) - 1)
                .collect();
            let cm1 = commit_witness_packed(&crs, &w1);
            let (proof1, _) = prover
                .prove_fold_step::<SoftwareKeccak256>(&w1, params.b_fresh, &cm1, &[0x22; 32])
                .expect("epoch 1 Keccak fold must pass");
            assert_eq!(&proof1[0..4], &PIKKUFOLD_KECCAK_PROOF_MAGIC);

            // 3. Keccak-256 Merkle commitment inclusion + tamper rejection
            let l0 = pikkufold_keccak_merkle_leaf(b"CM", &cm0);
            let l1 = pikkufold_keccak_merkle_leaf(b"CM", &cm1);
            let root = pikkufold_keccak_merkle_node(&l0, &l1);
            assert!(pikkufold_keccak_verify_merkle(&l0, 0, &[l1], &root));
            assert!(pikkufold_keccak_verify_merkle(&l1, 1, &[l0], &root));
            assert!(!pikkufold_keccak_verify_merkle(&l0, 1, &[l1], &root));
            assert!(!pikkufold_keccak_verify_merkle(&l0, 2, &[l1], &root));
        }
    }

    #[test]
    fn pikkufold_keccak_n28_standard128_lrp_verifies() {
        let mut rng = SplitMix64::new(0x28_4B4B);
        // Periodic 1/8-sparse ternary tile (`||w||_2 = sqrt(N/8) < b_fresh` so repeated-tile
        // Kronecker-TT projection stays well inside the strict JL norm ceiling).
        let tile: Vec<i8> = (0..16 * DEG256)
            .map(|_| match rng.next_u64() & 15 {
                0 => -1,
                1 => 1,
                _ => 0,
            })
            .collect();
        let params = PikkuFoldParams::standard128_lrp_keccak(20);
        assert_eq!(params.kappa, 6);
        assert_eq!(params.hash_mode, PikkuFoldHashMode::Keccak256);
        let cm_fresh = vec![0u8; params.cm_packed_bytes()];
        let mut prover = PikkuFoldProverState::new([0x22; 32], [0x33; 32], params);
        let (proof, chal) = prover
            .prove_fold_step_periodic_n28::<SoftwareKeccak256>(&tile, params.b_fresh, &cm_fresh, &[0x55; 32])
            .expect("full N=2^28 Standard128 LRP Keccak proof must verify");
        assert!(chal.check_op_norm_le_18_q16());
        assert_eq!(&proof[0..4], &PIKKUFOLD_KECCAK_PROOF_MAGIC);
        assert_eq!(proof.len(), params.proof_wire_bytes());

        let vk_dig = pikkufold_keccak_vk_digest(&[0x33; 32], &params);
        let env = encode_evm_pikkufold_proof(&[0x33; 32], &cm_fresh, &proof);
        let mut scratch = alloc::boxed::Box::new(PikkuFoldScratch::zeroed());
        verify_evm_pikkufold_keccak_envelope_with_scratch(&vk_dig, &[0x55; 32], &env, &mut scratch)
            .expect("N=2^28 EVM Keccak envelope must verify");

        // M6: flipping ANY byte in header `52..64` (`bps2_bind_digest[..12]`) MUST be rejected!
        for hdr_byte in 52..64 {
            let mut bad_env = env.clone();
            bad_env[32 + cm_fresh.len() + hdr_byte] ^= 1;
            assert_eq!(
                verify_evm_pikkufold_keccak_envelope_with_scratch(&vk_dig, &[0x55; 32], &bad_env, &mut scratch),
                Err(PikkuFoldError::InvalidProof),
                "header byte {hdr_byte} must not be malleable"
            );
        }
    }

    #[test]
    fn late_non_canonical_cm_fresh_rejected_in_phase0_without_mutating_pka_or_evm() {
        let params = PikkuFoldParams::standard128(4);
        assert_eq!(params.kappa, 4);
        let mut state = vec![0u8; pka_state_bytes(params.kappa as usize)];
        init_pka_state(&mut state, &[0x11; 32], &[0x22; 32], params).unwrap();
        let state_before = state.clone();

        // Craft `cm_fresh_packed` whose rows 0..2 are canonical (`0`) but late row 3 has a
        // non-canonical 49-bit limb (`all 1s = 2^49 - 1 >= Q49`)!
        let mut bad_cm = vec![0u8; params.cm_packed_bytes()];
        let late_row_off = (params.kappa as usize - 1) * RING256_Q49_BYTES;
        for b in &mut bad_cm[late_row_off..late_row_off + 7] {
            *b = 0xFF;
        }

        // Build a matching proof header whose `cm_fresh_dig` & `bps2_bind_digest[..12]` match `bad_cm`!
        let bps2_bind = [0x77u8; 32];
        let mut proof = vec![0u8; params.proof_wire_bytes()];
        proof[0..4].copy_from_slice(&PIKKUFOLD_PROOF_MAGIC);
        proof[4] = params.tier as u8;
        proof[5] = params.proj_mode as u8;
        proof[6] = params.v_rings;
        proof[7] = 0; // rej_nonce
        proof[8..12].copy_from_slice(&0u32.to_le_bytes());
        proof[12..20].copy_from_slice(&params.b_fresh.to_le_bytes());
        let dig = SoftwareSha256::hash_slices(&[b"dsig/cm-fresh/v1", &bad_cm]);
        proof[20..52].copy_from_slice(&dig);
        proof[52..64].copy_from_slice(&bps2_bind[..12]);

        // Phase 0 MUST reject immediately before any fold phase or PKA state mutation!
        let mut scratch = alloc::boxed::Box::new(PikkuFoldScratch::zeroed());
        assert_eq!(
            verify_fold_step_crank::<SoftwareSha256>(&mut state, &bad_cm, &bps2_bind, &proof, &mut scratch),
            Err(PikkuFoldError::NonCanonicalField)
        );
        assert_eq!(scratch.phase_done, 0, "stage must remain at phase 0 so it can be cleanly closed");
        assert_eq!(state, state_before, "PKA state and lock byte must remain completely untouched");

        // M6 on stateful verifier: flipping header byte 52 MUST fail immediately in Phase 0!
        let good_cm = vec![0u8; params.cm_packed_bytes()];
        let good_dig = SoftwareSha256::hash_slices(&[b"dsig/cm-fresh/v1", &good_cm]);
        proof[20..52].copy_from_slice(&good_dig);
        proof[52] ^= 1;
        assert_eq!(
            verify_fold_step_crank::<SoftwareSha256>(&mut state, &good_cm, &bps2_bind, &proof, &mut scratch),
            Err(PikkuFoldError::InvalidProof)
        );

        // M8 on EVM Keccak envelope verifier: non-canonical late `cm_fresh` row MUST be rejected!
        let k_params = PikkuFoldParams::standard128_keccak(4);
        let mut k_proof = vec![0u8; k_params.proof_wire_bytes()];
        k_proof[0..4].copy_from_slice(&PIKKUFOLD_KECCAK_PROOF_MAGIC);
        k_proof[4] = k_params.tier as u8;
        k_proof[5] = k_params.proj_mode as u8;
        k_proof[6] = k_params.v_rings;
        k_proof[12..20].copy_from_slice(&k_params.b_fresh.to_le_bytes());
        let k_dig = SoftwareKeccak256::hash_slices(&[b"dsig/cm-fresh/v1", &bad_cm]);
        k_proof[20..52].copy_from_slice(&k_dig);
        k_proof[52..64].copy_from_slice(&bps2_bind[..12]);
        let k_vk = pikkufold_keccak_vk_digest(&[0x22; 32], &k_params);
        let k_env = encode_evm_pikkufold_proof(&[0x22; 32], &bad_cm, &k_proof);
        assert_eq!(
            verify_evm_pikkufold_keccak_envelope_with_scratch(&k_vk, &bps2_bind, &k_env, &mut scratch),
            Err(PikkuFoldError::NonCanonicalField)
        );
    }
}
