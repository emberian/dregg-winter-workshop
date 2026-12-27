// SPDX-License-Identifier: AGPL-3.0-or-later
//! Discrete Gaussian sampling over `Z`, streaming SHAKE256 PRNG (`dsig_field::keccak::Shake256`),
//! and `no_std`-clean `f64` math helpers.
//!
//! Ported self-contained from `pqtr-c1/src/gauss.rs` (`no_std`/`alloc`-only, `#![forbid(unsafe_code)]`).
//! - [`NarrowCdt`]: 192-bit fixed-point CDF inversion for `sigma <= 40` (constant-time full scan).
//! - [`GaussianSampler::Wide`]: radix-2 convolution `sum_j 2^j x_j` with `sigma_base in [5, 11.2)`.

use super::alloc::vec::Vec;

use dsig_field::keccak::Shake256;
use zeroize::Zeroize;

use super::field::ModCtx;
use super::ring::Poly;

/// Constant-time byte slice equality (zero external `subtle` dependency required in `prover-wasm`).
#[inline]
pub(crate) fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    core::hint::black_box(diff) == 0
}

/// Pure-`core` `f64` ceiling for non-negative finite values `< 2^52`.
#[inline]
pub fn ceil_nonneg_usize(x: f64) -> usize {
    debug_assert!(x.is_finite() && x >= 0.0);
    let i = x as usize;
    if (i as f64) < x { i + 1 } else { i }
}

/// Pure-`core` IEEE-754 square root (Newton-Raphson seeded by bit-halving the exponent, accurate to < 1 ULP).
#[inline]
pub fn sqrt_f64(x: f64) -> f64 {
    if x <= 0.0 || !x.is_finite() {
        return if x == 0.0 { 0.0 } else { f64::NAN };
    }
    // Seed with exact half-exponent approximation.
    let bits = x.to_bits();
    let exp = ((bits >> 52) as i64) - 1023;
    let half_exp = (exp >> 1) + 1023;
    let mut g = f64::from_bits(((half_exp as u64) << 52) | (bits & 0x000f_ffff_ffff_ffff));
    for _ in 0..8 {
        g = 0.5 * (g + x / g);
    }
    g
}

/// Pure-`core` integer power `base^exp`.
#[inline]
pub(crate) fn powi_f64(mut base: f64, exp: i32) -> f64 {
    if exp == 0 {
        return 1.0;
    }
    let neg = exp < 0;
    let mut e = exp.unsigned_abs();
    let mut acc = 1.0;
    while e > 0 {
        if e & 1 == 1 {
            acc *= base;
        }
        base *= base;
        e >>= 1;
    }
    if neg { 1.0 / acc } else { acc }
}

/// Pure-`core` natural logarithm for positive finite `x` (range-reduced atanh series, accurate to ~1e-15).
pub fn ln_f64(x: f64) -> f64 {
    debug_assert!(x > 0.0 && x.is_finite());
    let bits = x.to_bits();
    let mut exp = (((bits >> 52) & 0x7ff) as i32) - 1023;
    let mut m = f64::from_bits((1023u64 << 52) | (bits & 0x000f_ffff_ffff_ffff));
    if m > 1.414_213_562_373_095_1 {
        m *= 0.5;
        exp += 1;
    }
    // ln(m) = 2 * (y + y^3/3 + y^5/5 + ...) with y = (m - 1) / (m + 1), |y| <= 0.1716.
    let y = (m - 1.0) / (m + 1.0);
    let y2 = y * y;
    let mut term = y;
    let mut sum = y;
    let mut k = 3.0;
    for _ in 0..16 {
        term *= y2;
        sum += term / k;
        k += 2.0;
    }
    2.0 * sum + (exp as f64) * core::f64::consts::LN_2
}

/// Streaming SHAKE256 PRNG backed by `dsig_field::keccak::Shake256`.
pub struct ShakeRng {
    sponge: Shake256,
    buf: [u8; 1088],
    pos: usize,
}

impl Drop for ShakeRng {
    fn drop(&mut self) {
        self.buf.zeroize();
    }
}

impl ShakeRng {
    /// Each part is length-prefixed (`u64::to_le_bytes`), matching `pqtr-c1::gauss::ShakeRng::from_parts` bit-for-bit.
    pub fn from_parts(parts: &[&[u8]]) -> Self {
        let mut sponge = Shake256::new();
        for p in parts {
            sponge.update(&(p.len() as u64).to_le_bytes());
            sponge.update(p);
        }
        let mut buf = [0u8; 1088];
        sponge.squeeze(&mut buf);
        Self {
            sponge,
            buf,
            pos: 0,
        }
    }

    #[inline]
    pub fn fill_bytes(&mut self, out: &mut [u8]) {
        let mut written = 0;
        while written < out.len() {
            if self.pos == self.buf.len() {
                self.sponge.squeeze(&mut self.buf);
                self.pos = 0;
            }
            let take = (self.buf.len() - self.pos).min(out.len() - written);
            out[written..written + take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            written += take;
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }

    pub fn next_bytes32(&mut self) -> [u8; 32] {
        let mut b = [0u8; 32];
        self.fill_bytes(&mut b);
        b
    }

    /// Uniform element of `[0, q)` by rejection.
    #[inline]
    pub fn next_mod_q(&mut self, q: u64, q_bits: u32) -> u64 {
        let mask = (1u64 << q_bits) - 1;
        loop {
            let cand = self.next_u64() & mask;
            if cand < q {
                return cand;
            }
        }
    }
}

/// Unsigned fixed point with 192 fractional bits in four little-endian limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fx([u64; 4]);

impl Fx {
    const ZERO: Self = Self([0; 4]);
    const ONE: Self = Self([0, 0, 0, 1]);

    fn add(self, o: Self) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let s = self.0[i] as u128 + o.0[i] as u128 + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        Self(out)
    }

    fn sub(self, o: Self) -> Self {
        let mut out = [0u64; 4];
        let mut borrow = 0i128;
        for i in 0..4 {
            let s = self.0[i] as i128 - o.0[i] as i128 - borrow;
            if s < 0 {
                out[i] = (s + (1i128 << 64)) as u64;
                borrow = 1;
            } else {
                out[i] = s as u64;
                borrow = 0;
            }
        }
        Self(out)
    }

    fn mul(self, o: Self) -> Self {
        let mut wide = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                let cur = wide[i + j] as u128 + (self.0[i] as u128) * (o.0[j] as u128) + carry;
                wide[i + j] = cur as u64;
                carry = cur >> 64;
            }
            wide[i + 4] = carry as u64;
        }
        Self([wide[3], wide[4], wide[5], wide[6]])
    }

    fn div_small(self, n: u64) -> Self {
        let mut out = [0u64; 4];
        let mut rem = 0u128;
        for i in (0..4).rev() {
            let cur = (rem << 64) | self.0[i] as u128;
            out[i] = (cur / n as u128) as u64;
            rem = cur % n as u128;
        }
        Self(out)
    }

    fn pow2_over(exp2: i32, den: u128) -> Self {
        assert!(den > 0 && den < (1u128 << 107));
        let top = 192 + exp2;
        assert!((0..=255 + 107).contains(&top));
        let mut out = [0u64; 4];
        let mut rem: u128 = 1;
        if rem >= den {
            if top < 256 {
                out[(top / 64) as usize] |= 1u64 << (top % 64);
            }
            rem -= den;
        }
        let mut pos = top;
        while pos > 0 {
            pos -= 1;
            rem <<= 1;
            if rem >= den {
                rem -= den;
                if pos < 256 {
                    out[(pos / 64) as usize] |= 1u64 << (pos % 64);
                }
            }
        }
        Self(out)
    }

    fn exp_neg(x: Self) -> Self {
        let mut pos = Self::ONE;
        let mut neg = Self::ZERO;
        let mut term = Self::ONE;
        for n in 1u64..=60 {
            term = term.mul(x).div_small(n);
            if n % 2 == 1 {
                neg = neg.add(term);
            } else {
                pos = pos.add(term);
            }
        }
        pos.sub(neg)
    }

    fn to_f64(self) -> f64 {
        let mut v = 0.0f64;
        for i in (0..4).rev() {
            v = v * 18_446_744_073_709_551_616.0 + self.0[i] as f64;
        }
        // 2^192 = (2^64)^3
        v / (18_446_744_073_709_551_616.0
            * 18_446_744_073_709_551_616.0
            * 18_446_744_073_709_551_616.0)
    }
}

fn inv_two_sigma_sq(sigma: f64) -> Fx {
    assert!(sigma.is_finite() && sigma >= 0.75);
    let bits = sigma.to_bits();
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1075;
    let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
    let tz = mant.trailing_zeros();
    let mant = (mant >> tz) as u128;
    let exp = exp + tz as i32;
    Fx::pow2_over(-2 * exp - 1, mant * mant)
}

fn fx_reciprocal(a: Fx) -> Fx {
    let af = a.to_f64();
    assert!((1.0..256.0).contains(&af));
    let seed = 1.0 / af;
    let scaled = seed * 18_446_744_073_709_551_616.0;
    let mut x = Fx([0, 0, scaled as u64, 0]);
    let two = Fx([0, 0, 0, 2]);
    for _ in 0..4 {
        let ax = a.mul(x);
        x = x.mul(two.sub(ax));
    }
    x
}

type Thresh = (u128, u64);

#[derive(Clone, Debug)]
pub struct NarrowCdt {
    pub sigma: f64,
    cdf: Vec<Thresh>,
}

impl NarrowCdt {
    pub fn new(sigma: f64) -> Self {
        assert!((0.75..=40.0).contains(&sigma));
        let tail = ceil_nonneg_usize(14.2 * sigma);
        let x = inv_two_sigma_sq(sigma);
        let g = Fx::exp_neg(x);
        let g2 = g.mul(g);
        let mut rho = Vec::with_capacity(tail + 1);
        let mut cur = Fx::ONE;
        let mut step = g;
        rho.push(cur);
        for _ in 0..tail {
            cur = cur.mul(step);
            step = step.mul(g2);
            rho.push(cur);
        }
        let mut total = rho[0];
        for r in &rho[1..] {
            total = total.add(*r).add(*r);
        }
        let inv_total = fx_reciprocal(total);
        let mut cdf = Vec::with_capacity(tail);
        let mut cum = Fx::ZERO;
        for (k, r) in rho.iter().enumerate() {
            let w = if k == 0 { *r } else { r.add(*r) };
            cum = cum.add(w);
            if k < tail {
                let p = cum.mul(inv_total);
                let hi = ((p.0[2] as u128) << 64) | p.0[1] as u128;
                cdf.push((hi, p.0[0]));
            }
        }
        Self { sigma, cdf }
    }

    #[inline]
    pub fn sample(&self, rng: &mut ShakeRng) -> i64 {
        let mut raw = [0u8; 25];
        rng.fill_bytes(&mut raw);
        let hi = u128::from_le_bytes(raw[..16].try_into().unwrap());
        let lo = u64::from_le_bytes(raw[16..24].try_into().unwrap());
        let sign_bit = (raw[24] & 1) as i64;
        let mut mag = 0i64;
        for &(t_hi, t_lo) in &self.cdf {
            let ge = (hi > t_hi) | ((hi == t_hi) & (lo >= t_lo));
            mag += ge as i64;
        }
        let neg_mask = -sign_bit;
        (mag ^ neg_mask) - neg_mask
    }
}

#[derive(Clone, Debug)]
pub enum GaussianSampler {
    Narrow(NarrowCdt),
    Wide { base: NarrowCdt, digits: u32 },
}

impl GaussianSampler {
    pub fn new(sigma: f64) -> Self {
        assert!(sigma >= 0.75 && sigma < powi_f64(2.0, 56));
        if sigma < 11.2 {
            return Self::Narrow(NarrowCdt::new(sigma));
        }
        let mut digits = 1u32;
        loop {
            let next = digits + 1;
            let norm = sqrt_f64((powi_f64(4.0, next as i32) - 1.0) / 3.0);
            if sigma / norm < 5.0 {
                break;
            }
            digits = next;
        }
        let norm = sqrt_f64((powi_f64(4.0, digits as i32) - 1.0) / 3.0);
        let base_sigma = sigma / norm;
        debug_assert!((5.0..11.2).contains(&base_sigma));
        Self::Wide {
            base: NarrowCdt::new(base_sigma),
            digits,
        }
    }

    #[inline]
    pub fn sample_i64(&self, rng: &mut ShakeRng) -> i64 {
        match self {
            Self::Narrow(cdt) => cdt.sample(rng),
            Self::Wide { base, digits } => {
                let mut acc = 0i128;
                for j in 0..*digits {
                    acc += (base.sample(rng) as i128) << j;
                }
                acc as i64
            }
        }
    }

    pub fn sample_poly(&self, m: ModCtx, d: usize, rng: &mut ShakeRng) -> Poly {
        Poly(
            (0..d)
                .map(|_| m.from_centered(self.sample_i64(rng)))
                .collect(),
        )
    }
}
