//! Short challenge set `C` over `R_{p61}`, monomial exact-2-denominator inverses, subring
//! unconditional invertibility, and deterministic Fiat–Shamir sampling.

use dsig_field::transcript::Transcript;

use crate::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt, centered_fp, fp_from_signed};

/// Subring `Z[X^16]/(X^64 + 1)` coefficient bound `B_SUB4 = 16384` (`2 * B_SUB4 = 32768 < 34471`,
/// where `34471` is the exact minimum `l_inf` of all nonzero root-kernel vectors mod `p61`!).
pub const SUBRING4_MAX_ABS: i64 = 16_384;

/// A signed monomial `sign * X^exp` (`sign in {-1, +1}`, `exp in 0..64`) in `R_{p61}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedMonomial {
    pub sign: i8,
    pub exp: usize,
}

impl SignedMonomial {
    pub fn to_coeff(self) -> Ring64Coeff {
        assert!(self.sign == 1 || self.sign == -1);
        assert!(self.exp < RING_DIM);
        let mut c = [0i64; RING_DIM];
        c[self.exp] = self.sign as i64;
        Ring64Coeff::from_signed(c)
    }

    /// Exact small-denominator inverse over `Z[X]/(X^64 + 1)` (`Beullens–Seiler` Lemma 2.4):
    /// for ANY two distinct signed monomials `c1 != c2`, returns `g` with `||g||_inf = 1`,
    /// `||g||_1 <= 64`, such that `(c1 - c2) * g == 2` over `Z[X]/(X^64 + 1)` (independent of `p61`!).
    pub fn diff_cofactor_for_two(self, other: Self) -> Option<Ring64Coeff> {
        if self == other {
            return None;
        }
        let mut g = [0i64; RING_DIM];
        let mul_x_pow = |out: &mut [i64; RING_DIM], coeff: i64, power: isize| {
            let rem = power.rem_euclid(128) as usize;
            if rem < 64 {
                out[rem] += coeff;
            } else {
                out[rem - 64] -= coeff;
            }
        };
        if self.exp == other.exp {
            // self.sign = -other.sign => self - other = 2 * self.sign * X^exp.
            mul_x_pow(&mut g, self.sign as i64, -(self.exp as isize));
            return Some(Ring64Coeff::from_signed(g));
        }
        let (hi, lo, swap_sign) = if self.exp > other.exp {
            (self, other, 1i64)
        } else {
            (other, self, -1i64)
        };
        let delta = hi.exp - lo.exp; // 1..=63
        let v = delta.trailing_zeros() as usize;
        let m = RING_DIM >> v; // even power of two in {2, 4, 8, 16, 32, 64}
        let s_prod = (hi.sign as i64) * (lo.sign as i64);
        // hi - lo = -lo.sign * X^(lo.exp) * (1 - s_prod * X^delta), and (s_prod * X^delta)^m = -1!
        let outer_sign = swap_sign * (-(lo.sign as i64));
        let mut y_sgn = 1i64;
        for k in 0..m {
            let total_exp = (k * delta) as isize - (lo.exp as isize);
            mul_x_pow(&mut g, outer_sign * y_sgn, total_exp);
            y_sgn *= s_prod;
        }
        Some(Ring64Coeff::from_signed(g))
    }
}

/// Sample a short challenge `c in R_{p61}` with exactly `32` coefficients `+-1` and `12` coefficients
/// `+-2` (`||c||_1 = CHALLENGE_TAU = 56`), filtered to `c.to_ntt().is_unit()`.
/// `|C| = C(64, 32) * C(32, 12) * 2^44 ~ 2^132.4`.
pub fn sample_short_challenge(tr: &mut Transcript, label: &[u8]) -> (Ring64Coeff, Ring64Ntt) {
    sample_sparse_challenge(tr, b"akita/short_chal", label, SHORT_ONES, SHORT_TWOS)
}

/// `LaBRADOR` folding challenge: exactly `FOLD_CHALLENGE_L1 = 16` coefficients `+-1`, unit filtered.
/// `|C| = C(64, 16) * 2^16 ~ 2^64.8 > p61`, so the per-NTT-slot distribution (at most `p61` values) is
/// what limits a single Laurent identity check, not the size of `C`.
pub fn sample_fold_challenge(tr: &mut Transcript, label: &[u8]) -> (Ring64Coeff, Ring64Ntt) {
    sample_sparse_challenge(tr, b"akita/fold_chal", label, FOLD_CHALLENGE_L1 as usize, 0)
}

/// A uniform element of `R_{p61}` (`64` independent uniform NTT slots), for batching linear
/// constraints whose coefficients are public (the challenge never multiplies a witness).
pub fn sample_uniform_ring(tr: &mut Transcript, label: &[u8]) -> Ring64Ntt {
    tr.absorb(b"akita/uniform_ring", label);
    Ring64Ntt(core::array::from_fn(|_| tr.challenge_fp()))
}

pub const SHORT_ONES: usize = 32;
pub const SHORT_TWOS: usize = 12;
/// `||c||_1` of every [`sample_short_challenge`] output.
pub const CHALLENGE_TAU: u128 = (SHORT_ONES + 2 * SHORT_TWOS) as u128;
/// `||x||_1` of every [`sample_fold_challenge`] output.
pub const FOLD_CHALLENGE_L1: u128 = 16;

/// Places `ones` coefficients `+-1` then `twos` coefficients `+-2` at distinct positions. Each
/// placement consumes `7` uniform bits (`6` position, `1` sign) taken from `challenge_index(56)`, so
/// positions and signs are unbiased; collisions are rejected and redrawn.
fn sample_sparse_challenge(
    tr: &mut Transcript,
    domain: &[u8],
    label: &[u8],
    ones: usize,
    twos: usize,
) -> (Ring64Coeff, Ring64Ntt) {
    tr.absorb(domain, label);
    let total = ones + twos;
    assert!(total <= RING_DIM);
    for attempt in 0u64.. {
        tr.absorb(b"attempt", &attempt.to_le_bytes());
        let mut c = [0i64; RING_DIM];
        let mut placed = 0usize;
        let mut bit_pool = 0u64;
        let mut bits_left = 0usize;
        while placed < total {
            if bits_left < 7 {
                bit_pool = tr.challenge_index(56) as u64;
                bits_left = 56;
            }
            let idx = (bit_pool & 63) as usize;
            let sgn_bit = (bit_pool >> 6) & 1;
            bit_pool >>= 7;
            bits_left -= 7;
            if c[idx] == 0 {
                let sign = if sgn_bit == 0 { 1i64 } else { -1i64 };
                let mag = if placed < ones { 1i64 } else { 2i64 };
                c[idx] = sign * mag;
                placed += 1;
            }
        }
        let coeff = Ring64Coeff::from_signed(c);
        let ntt = coeff.to_ntt();
        if ntt.is_unit() {
            return (coeff, ntt);
        }
    }
    unreachable!()
}

/// Sample a degree-4 cyclotomic subring challenge `c(X) = c0 + c1 X^16 + c2 X^32 + c3 X^48`
/// with `c_j in [-SUBRING4_MAX_ABS, SUBRING4_MAX_ABS]`: `|C_sub4| = 32769^4 > 2^60`, and ANY
/// nonzero difference `c - c' != 0` has `||c - c'||_inf <= 32768 < 34471`, guaranteeing 100%
/// unconditional invertibility across all 64 NTT slots of `R_{p61}`!
pub fn sample_subring4_challenge(tr: &mut Transcript, label: &[u8]) -> [i64; 4] {
    tr.absorb(b"akita/subring4", label);
    let span = (2 * SUBRING4_MAX_ABS + 1) as u64; // 32769
    [0, 1, 2, 3].map(|_| {
        loop {
            let raw = tr.challenge_index(16) as u64; // [0, 65536)
            if raw < span {
                return (raw as i64) - SUBRING4_MAX_ABS;
            }
        }
    })
}

pub fn subring4_to_ring(c4: [i64; 4]) -> Ring64Coeff {
    let mut cf = [0i64; RING_DIM];
    cf[0] = c4[0];
    cf[16] = c4[1];
    cf[32] = c4[2];
    cf[48] = c4[3];
    Ring64Coeff::from_signed(cf)
}

/// Check whether `a - b` is invertible in `R_{p61}` and `||a - b||_1 <= 2 * CHALLENGE_TAU`.
pub fn verify_short_difference_unit(a: &Ring64Coeff, b: &Ring64Coeff) -> bool {
    let mut diff = [fp_from_signed(0); RING_DIM];
    for i in 0..RING_DIM {
        diff[i] = a.0[i] - b.0[i];
    }
    let dc = Ring64Coeff(diff);
    let non_zero = dc.0.iter().any(|&x| centered_fp(x) != 0);
    non_zero && dc.norm_l1() <= 2 * CHALLENGE_TAU && dc.to_ntt().is_unit()
}
