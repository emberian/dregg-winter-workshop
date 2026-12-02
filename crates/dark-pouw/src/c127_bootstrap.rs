// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Leveled RNS-CKKS / fixed-point `ModDown` rescaling for the Gaussian-period ring
//! `R = Z[X, W] / (X^n + 1, O_W)` (`O_W = C_127^(7)`, `deg_W = 18`) over 30-bit hardware-native primes
//! (`p_j < 2^30`, `p_j = 1 mod 127 * 2n`), with client-owned circuit noise budgets, exact multi-limb
//! integer Garner CRT over `Z`, and exact integer Karney discrete-Gaussian `IND-CPA^D` smudging.
//!
//! Replaces the infeasible degree-`2,064,385` exact-integer Hermite digit-retain bootstrap: after each
//! quantized `int8` GEMM or Hadamard product at fixed-point scale `Delta ~ q_top`, dividing out the top
//! RNS prime `q_top` via a single `ModDown` (`c' = (c - [c]_{q_top}) / q_top`) keeps activation magnitude
//! invariant across layers with **zero** client round-trips, **zero** key switches, and **zero**
//! high-degree digit-extraction polynomials.

use crate::c127_ctct_lora::{
    is_prime_u64, zeroize_slice, C127Ring, Chain, SecretKey, DEG_W,
};
use crate::compact_mlwe::SampleCapExceeded;
use crate::par::par_map;
use crate::xof::{ds, FieldStream, SeedSource, Ts};

/// Maximum bit width of hardware-native 30-bit RNS primes (`p_j < 2^30`, so `p_j + p_j < 2^31` fits `i32`).
pub const RNS30_BITS: u32 = 30;
/// Upper bound `2^30` on every prime in a 30-bit rescaling chain.
pub const RNS30_LIMIT: u64 = 1u64 << RNS30_BITS;

/// Client output protection policy against Li-Micciancio `IND-CPA^D` passive key-recovery attacks
/// (`ePrint 2020/1533`).
///
/// **Critical trust boundary**: Every `IND-CPA^D` decryption routine takes a **client-computed** circuit
/// budget (`ClientRescaleBudget` / `ClientChannelBudget`) derived strictly from the client's own parameters
/// and the public circuit specification — **never** from fields on an untrusted server-returned ciphertext!
#[derive(Clone, Copy, Debug)]
pub enum IndCpaDBoundary {
    /// Ephemeral single-session decryption: ONLY accepted by
    /// [`crate::single_server_fhe::EphemeralSessionClient::decrypt_once_indcpad`], which consumes the
    /// session client by value and volatile-zeroizes `sk` on return so no second decryption query or
    /// auxiliary ciphertext under `sk` can ever exist. Statically rejected on borrowed `&SecretKey`.
    OneShotEphemeral,
    /// Rounds each decoded coordinate onto the public grid `k * step` (`step > 0`), after verifying
    /// against the **client-computed** worst-case evaluation noise bound that noise stays strictly below
    /// `0.25 * step * expected_scale`.
    QuantizedGrid { step: f64 },
    /// Li-Micciancio statistical noise flooding over exact integers `Z`: samples exact integer discrete
    /// Gaussian noise `D_{Z, s}` (`s = 2^ceil(log2(2^stat_sec_bits * sqrt(total_exposed_coeffs) * client_err_bound))`) via
    /// Karney's floating-point-free dyadic algorithm and adds it directly to the exact multi-limb integer
    /// Garner CRT reconstruction **before** any `f64` conversion (preventing `>53`-bit IEEE-754 mantissa
    /// low-bit truncation leaks!).
    NoiseFlooding { stat_sec_bits: u32 },
}

/// Client-computed expected output state and worst-case coefficient noise budget for [`RnsRescaler`].
/// Computed purely on the client from `(ring, initial_level, initial_scale, input_msg_bound, steps)` —
/// completely independent of any metadata carried by a server-returned [`RescaleCt`].
#[derive(Clone, Copy, Debug)]
pub struct ClientRescaleBudget {
    pub expected_level: usize,
    pub expected_scale: f64,
    pub msg_bound: f64,
    pub coeff_err_bound: f64,
}

impl ClientRescaleBudget {
    /// Client-side budget for a fresh ciphertext encrypted at `(lvl, scale)` with `|m|_inf <= input_msg_bound`.
    pub fn fresh(ring: &C127Ring, lvl: usize, scale: f64, input_msg_bound: f64) -> Result<Self, String> {
        if lvl == 0 || lvl > ring.l {
            return Err(format!("invalid initial level {lvl} for ring with l = {}", ring.l));
        }
        if !scale.is_finite() || scale <= 0.0 || !input_msg_bound.is_finite() || input_msg_bound < 0.0 {
            return Err("non-finite or negative initial scale / input_msg_bound".into());
        }
        let b = Self {
            expected_level: lvl,
            expected_scale: scale,
            msg_bound: input_msg_bound,
            coeff_err_bound: 1.5,
        };
        b.check_fits(ring)?;
        Ok(b)
    }

    /// Deterministically advances the client's budget across a sequence of public scalar steps
    /// `(w, w_scale, rescale_after)` without touching any server ciphertext.
    pub fn advance_scalar_chain(
        mut self,
        ring: &C127Ring,
        steps: &[(i64, f64, bool)],
    ) -> Result<Self, String> {
        let round_err = 0.5 * (1.0 + ring.mul_factor());
        for &(w, w_scale, rescale_after) in steps {
            if !w_scale.is_finite() || w_scale <= 0.0 {
                return Err("non-finite or non-positive w_scale in client circuit spec".into());
            }
            let w_abs = w.unsigned_abs() as f64;
            self.expected_scale *= w_scale;
            self.msg_bound *= w_abs / w_scale;
            self.coeff_err_bound *= w_abs.max(1.0);
            self.check_fits(ring)?;
            if rescale_after {
                if self.expected_level < 2 {
                    return Err("client circuit spec rescales below level 1".into());
                }
                let q_top = ring.pr[self.expected_level - 1].p as f64;
                self.expected_level -= 1;
                self.expected_scale /= q_top;
                self.coeff_err_bound = self.coeff_err_bound / q_top + round_err;
                self.check_fits(ring)?;
            }
        }
        Ok(self)
    }

    pub fn total_coeff_bound(&self) -> f64 {
        self.expected_scale * self.msg_bound + self.coeff_err_bound
    }

    pub fn check_fits(&self, ring: &C127Ring) -> Result<f64, String> {
        let lq_half = ring.log2_q(self.expected_level) - 1.0;
        let tot = self.total_coeff_bound();
        let ltot = if tot <= 0.0 { f64::NEG_INFINITY } else { tot.log2() };
        if !tot.is_finite() || ltot >= lq_half {
            return Err(format!(
                "client circuit budget 2^{ltot:.2} exceeds Q_{} / 2 = 2^{lq_half:.2}",
                self.expected_level
            ));
        }
        Ok(lq_half - ltot.max(0.0))
    }
}

// ============================================================================
// Exact 512-Bit Signed Integer CRT & Floating-Point-Free Karney Discrete Gaussian
// ============================================================================

/// Exact signed 512-bit integer `(neg, limbs)` (`limbs` little-endian `u64` words; zero always has `neg = false`),
/// reconstructing up to `16` x 30-bit RNS limbs (`480` bits) and adding exact integer discrete-Gaussian
/// smudging noise over `Z` **before** converting to `f64`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BigSigned8 {
    pub neg: bool,
    pub limbs: [u64; 8],
}

impl BigSigned8 {
    pub const ZERO: Self = Self { neg: false, limbs: [0u64; 8] };

    pub fn is_zero(&self) -> bool {
        self.limbs.iter().all(|&w| w == 0)
    }

    /// Exact unsigned reconstruction `sum_{k=0}^{lvl-1} v[k] * prod_{i<k} q[i]` from Garner mixed-radix digits.
    pub fn from_garner_unsigned(v: &[u64], q: &[u64]) -> [u64; 8] {
        assert!(v.len() == q.len() && v.len() <= 16, "BigSigned8 supports up to 16 RNS limbs (480 bits)");
        let mut acc = [0u64; 8];
        for k in (0..v.len()).rev() {
            let mul = q[k] as u128;
            let mut carry = v[k] as u128;
            for w in &mut acc {
                let cur = (*w as u128) * mul + carry;
                *w = cur as u64;
                carry = cur >> 64;
            }
            assert_eq!(carry, 0, "Garner reconstruction overflowed 512 bits");
        }
        acc
    }

    pub fn from_sign_mag(neg: bool, limbs: [u64; 8]) -> Self {
        if limbs.iter().all(|&w| w == 0) {
            Self::ZERO
        } else {
            Self { neg, limbs }
        }
    }

    fn cmp_mag(a: &[u64; 8], b: &[u64; 8]) -> std::cmp::Ordering {
        for k in (0..8).rev() {
            if a[k] != b[k] {
                return a[k].cmp(&b[k]);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn add_mag(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        let mut carry = 0u128;
        for k in 0..8 {
            let s = (a[k] as u128) + (b[k] as u128) + carry;
            out[k] = s as u64;
            carry = s >> 64;
        }
        assert_eq!(carry, 0, "BigSigned8::add_mag overflowed 512 bits");
        out
    }

    /// Assumes `a >= b`.
    fn sub_mag(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        let mut borrow = 0i128;
        for k in 0..8 {
            let d = (a[k] as i128) - (b[k] as i128) - borrow;
            if d < 0 {
                out[k] = (d + (1i128 << 64)) as u64;
                borrow = 1;
            } else {
                out[k] = d as u64;
                borrow = 0;
            }
        }
        debug_assert_eq!(borrow, 0);
        out
    }

    /// Exact signed integer addition over `Z`.
    pub fn add(self, other: Self) -> Self {
        if self.is_zero() {
            return other;
        }
        if other.is_zero() {
            return self;
        }
        if self.neg == other.neg {
            Self::from_sign_mag(self.neg, Self::add_mag(&self.limbs, &other.limbs))
        } else {
            match Self::cmp_mag(&self.limbs, &other.limbs) {
                std::cmp::Ordering::Equal => Self::ZERO,
                std::cmp::Ordering::Greater => Self::from_sign_mag(self.neg, Self::sub_mag(&self.limbs, &other.limbs)),
                std::cmp::Ordering::Less => Self::from_sign_mag(other.neg, Self::sub_mag(&other.limbs, &self.limbs)),
            }
        }
    }

    /// Converts the exact integer (already smudged over `Z`) to its nearest `f64`.
    pub fn to_f64(self) -> f64 {
        let Some(top) = (0..8).rev().find(|&k| self.limbs[k] != 0) else {
            return 0.0;
        };
        let mag = if top == 0 {
            self.limbs[0] as f64
        } else if top == 1 {
            let v = ((self.limbs[1] as u128) << 64) | (self.limbs[0] as u128);
            v as f64
        } else {
            // Combine top 128..192 bits for full 53-bit IEEE-754 mantissa fidelity, then scale by `2^(64 * (top - 1))`.
            let hi128 = ((self.limbs[top] as u128) << 64) | (self.limbs[top - 1] as u128);
            let base = (hi128 as f64) + (self.limbs[top - 2] as f64) / ((1u128 << 64) as f64);
            base * 2f64.powi(64 * (top as i32 - 1))
        };
        if self.neg { -mag } else { mag }
    }
}

/// Exact Bernoulli(`exp(-1/2)`) trial via Von Neumann / Karney decreasing uniform stream comparison
/// (`0` floating-point arithmetic, `0` discretization bias!).
fn bernoulli_exp_neg_half(st: &mut FieldStream) -> bool {
    let first = st.next_u64();
    if (first >> 63) != 0 {
        // `U_1 >= 1/2`: run length `t = 1` (odd) -> accept!
        return true;
    }
    let mut prev = first;
    let mut t = 1u64;
    loop {
        let cur = st.next_u64();
        let less = if cur != prev {
            cur < prev
        } else {
            // Tie-break at `2^-64` probability on fresh 64-bit limbs.
            loop {
                let (ce, pe) = (st.next_u64(), st.next_u64());
                if ce != pe {
                    break ce < pe;
                }
            }
        };
        if less {
            prev = cur;
            t += 1;
        } else {
            return (t & 1) == 0;
        }
    }
}

/// Draws `bits` (`0..=256`) uniform random bits into little-endian `[u64; 4]`.
fn draw_uniform_u256_bits(st: &mut FieldStream, bits: u32) -> [u64; 4] {
    assert!(bits <= 256);
    if bits == 0 {
        return [0u64; 4];
    }
    let mut out = [0u64; 4];
    let full = (bits / 64) as usize;
    let rem = bits % 64;
    for w in out.iter_mut().take(full) {
        *w = st.next_u64();
    }
    if rem > 0 {
        out[full] = st.next_u64() & ((1u64 << rem) - 1);
    }
    out
}

fn cmp_u256(a: &[u64; 4], b: &[u64; 4]) -> std::cmp::Ordering {
    for k in (0..4).rev() {
        if a[k] != b[k] {
            return a[k].cmp(&b[k]);
        }
    }
    std::cmp::Ordering::Equal
}

/// Exact Bernoulli(`exp(-rem / 2^den_shift)`) for `0 < rem < 2^den_shift` (`den_shift <= 255`),
/// using Forsythe's decreasing uniform comparison on exact dyadic rationals (`0` floating-point ops!).
fn bernoulli_exp_neg_dyadic(st: &mut FieldStream, rem: &[u64; 4], den_shift: u32) -> bool {
    let u1_top = draw_uniform_u256_bits(st, den_shift);
    if cmp_u256(&u1_top, rem) != std::cmp::Ordering::Less {
        // `U_1 >= rem / 2^den_shift`: `t = 1` (odd) -> accept!
        return true;
    }
    // Conditioned on `floor(2^den_shift * U_1) == u1_top < rem`, `U_1` has top `den_shift` bits `u1_top`
    // and i.i.d. uniform trailing bits. Pack the top 256 bits of `U_1` into `prev`:
    let mut prev = [0u64; 4];
    let rem_bits = 256 - den_shift;
    let tail = draw_uniform_u256_bits(st, rem_bits);
    // `prev = (u1_top << rem_bits) | tail`
    let word_shift = (rem_bits / 64) as usize;
    let bit_shift = rem_bits % 64;
    for k in 0..4 {
        if k >= word_shift {
            let src = k - word_shift;
            let mut v = u1_top[src] << bit_shift;
            if bit_shift > 0 && src > 0 {
                v |= u1_top[src - 1] >> (64 - bit_shift);
            }
            prev[k] = v;
        }
        prev[k] |= tail[k];
    }
    let mut t = 1u64;
    loop {
        let cur = [st.next_u64(), st.next_u64(), st.next_u64(), st.next_u64()];
        let less = match cmp_u256(&cur, &prev) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Greater => false,
            std::cmp::Ordering::Equal => loop {
                let (ce, pe) = (st.next_u64(), st.next_u64());
                if ce != pe {
                    break ce < pe;
                }
            },
        };
        if less {
            prev = cur;
            t += 1;
        } else {
            return (t & 1) == 0;
        }
    }
}

/// Multiplies two 128-bit unsigned integers `a * b` into exact `[u64; 4]` (256-bit).
fn mul_u128_to_u256(a: u128, b: u128) -> [u64; 4] {
    let (a0, a1) = (a as u64 as u128, (a >> 64) as u128);
    let (b0, b1) = (b as u64 as u128, (b >> 64) as u128);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let w0 = p00 as u64;
    let c1 = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let w1 = c1 as u64;
    let c2 = (c1 >> 64) + (p01 >> 64) + (p10 >> 64) + (p11 as u64 as u128);
    let w2 = c2 as u64;
    let w3 = ((c2 >> 64) + (p11 >> 64)) as u64;
    [w0, w1, w2, w3]
}

/// Exact Karney (2016) discrete-Gaussian sampler over `Z` with dyadic parameter `s = 2^log2_s`
/// (`log2_s in 0..=118`, `Pr[Z = z] proportional to exp(-z^2 / (2 * 2^(2 * log2_s)))` on all `z in Z`):
/// - **Zero floating-point operations** inside the sampler.
/// - **Full-entropy low bits** (`j in 0..2^log2_s` drawn directly from CSPRNG bits), so even when
///   `s > 2^53` (e.g. `s = 2^70`), low integer bits of `c_int + z` are completely smudged!
pub(crate) fn sample_discrete_gaussian_dyadic(st: &mut FieldStream, log2_s: u32) -> BigSigned8 {
    assert!(log2_s <= 118, "log2_s = {log2_s} exceeds 118-bit dyadic sampler cap");
    let s: u128 = 1u128 << log2_s;
    let den_shift = 2 * log2_s + 1;
    loop {
        // Step 1: Sample integer shell `k >= 0` with `Pr[k] proportional to exp(-k^2 / 2)`.
        let k: u128 = loop {
            let mut cand = 0u128;
            while bernoulli_exp_neg_half(st) {
                cand += 1;
            }
            let extra = cand * cand.saturating_sub(1);
            if (0..extra).all(|_| bernoulli_exp_neg_half(st)) {
                break cand;
            }
        };
        // Step 2: Uniform sub-shell offset `j in 0..2^log2_s` and sign bit.
        let j_words = draw_uniform_u256_bits(st, log2_s);
        let j: u128 = (j_words[0] as u128) | ((j_words[1] as u128) << 64);
        let neg = (st.next_byte() & 1) != 0;
        if k == 0 && j == 0 && neg {
            continue;
        }
        // Step 3: Exact acceptance `exp(-j * (2 * k * s + j) / 2^(2 * log2_s + 1))`.
        let two_k_s_plus_j = (2 * k) * s + j;
        let num = mul_u128_to_u256(j, two_k_s_plus_j);
        // Extract integer quotient `q_full = num >> den_shift` and remainder `rem = num & ((1 << den_shift) - 1)`.
        let q_word = (den_shift / 64) as usize;
        let q_bit = den_shift % 64;
        let q_full: u64 = if q_word >= 4 {
            0
        } else {
            let mut qv = num[q_word] >> q_bit;
            if q_bit > 0 && q_word + 1 < 4 {
                qv |= num[q_word + 1] << (64 - q_bit);
            }
            qv
        };
        if !(0..2 * q_full).all(|_| bernoulli_exp_neg_half(st)) {
            continue;
        }
        let mut rem = [0u64; 4];
        for idx in 0..q_word.min(4) {
            rem[idx] = num[idx];
        }
        if q_word < 4 && q_bit > 0 {
            rem[q_word] = num[q_word] & ((1u64 << q_bit) - 1);
        }
        if rem != [0u64; 4] && !bernoulli_exp_neg_dyadic(st, &rem, den_shift) {
            continue;
        }
        let mag: u128 = k * s + j;
        let mut limbs = [0u64; 8];
        limbs[0] = mag as u64;
        limbs[1] = (mag >> 64) as u64;
        return BigSigned8::from_sign_mag(neg, limbs);
    }
}

/// Computes `log2_s = ceil(log2(2^stat_sec_bits * sqrt(total_exposed_coeffs) * client_err_bound))` so `2^log2_s >= sigma_flood`.
pub(crate) fn dyadic_flood_log2_s(stat_sec_bits: u32, total_exposed_coeffs: usize, client_coeff_err_bound: f64) -> Result<(u32, f64), String> {
    if stat_sec_bits == 0 || stat_sec_bits > 128 {
        return Err(format!("stat_sec_bits {stat_sec_bits} must be in 1..=128"));
    }
    if !client_coeff_err_bound.is_finite() || client_coeff_err_bound < 0.0 {
        return Err("invalid client_coeff_err_bound".into());
    }
    if total_exposed_coeffs == 0 {
        return Err("empty flooding vector".into());
    }
    let log2_target = stat_sec_bits as f64 + 0.5 * (total_exposed_coeffs as f64).log2() + client_coeff_err_bound.log2();
    let mut log2_s = log2_target.ceil().max(0.0) as u32;
    // Near an integer, log2 can round down to that integer. Equality with a
    // power of two is exact only for a dyadic power times a power-of-four count.
    let bound_bits = client_coeff_err_bound.to_bits();
    let exact_power = if client_coeff_err_bound.is_normal() {
        bound_bits & ((1u64 << 52) - 1) == 0
    } else {
        bound_bits.is_power_of_two()
    };
    if log2_target >= 0.0 && log2_target == log2_target.floor()
        && !(exact_power && total_exposed_coeffs.is_power_of_two() && total_exposed_coeffs.trailing_zeros() % 2 == 0)
    { log2_s += 1; }
    if log2_s > 118 {
        return Err(format!("required flooding log2_s = {log2_s} exceeds 118-bit sampler limit"));
    }
    Ok((log2_s, 2f64.powi(log2_s as i32)))
}

#[cfg(test)]
#[test]
fn flooding_covers_the_joint_coefficient_vector() {
    assert_eq!(dyadic_flood_log2_s(32, 1, 8.0).unwrap().0, 35);
    assert_eq!(dyadic_flood_log2_s(32, 64 * 18432, 8.0).unwrap().0, 46);
    assert_eq!(dyadic_flood_log2_s(64, 1, 1.0f64.next_up()).unwrap().0, 65);
    assert!(dyadic_flood_log2_s(118, 4, 1.0).is_err());
    assert!(dyadic_flood_log2_s(32, 0, 1.0).is_err());
}

/// Generates `count` distinct primes `p < 2^30` with `p = 1 mod 127 * 2n`, largest first, excluding `exclude`.
pub fn primes_30bit(n: usize, count: usize, exclude: &[u64]) -> Vec<u64> {
    assert!(n.is_power_of_two() && n >= 4);
    let step = 127u64 * 2 * n as u64;
    let mut v = ((RNS30_LIMIT - 1) / step) * step + 1;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        assert!(v > step, "exhausted 30-bit primes = 1 mod {step} (found {})", out.len());
        if is_prime_u64(v) && !exclude.contains(&v) {
            out.push(v);
        }
        v -= step;
    }
    out
}

/// Builds a 30-bit hardware-native [`Chain`] with `l_data` data primes and `l_special` special primes,
/// every prime strictly below `2^30` and congruent to `1 mod 127 * 2n`.
pub fn chain_30bit(n: usize, l_data: usize, l_special: usize) -> Chain {
    assert!(l_data >= 2 && l_special >= 1);
    let all = primes_30bit(n, l_data + l_special, &[]);
    Chain {
        data: all[..l_data].to_vec(),
        special: all[l_data..].to_vec(),
        out: None,
    }
}

/// A leveled RNS-CKKS / fixed-point ciphertext `(b, a)` in the evaluation domain of [`C127Ring`],
/// encoding scaled values `round(scale * m) + e` modulo `Q_lvl = prod_{j < lvl} q_j` with `0` client
/// round-trips across rescaling steps.
#[derive(Clone)]
pub struct RescaleCt {
    pub b: Vec<Vec<u64>>,
    pub a: Vec<Vec<u64>>,
    /// Server-side tracked fixed-point scale (untrusted at `IND-CPA^D` client boundary; see [`ClientRescaleBudget`]).
    pub scale: f64,
    /// Server-side tracked message bound.
    pub msg_bound: f64,
    /// Server-side tracked error bound (NEVER trusted by `decrypt_coeffs_indcpad`; client uses `ClientRescaleBudget`!).
    pub err_bound: f64,
}

impl RescaleCt {
    pub fn level(&self) -> usize {
        self.b.len()
    }

    pub fn total_coeff_bound(&self) -> f64 {
        self.scale.abs() * self.msg_bound + self.err_bound
    }
}

#[inline]
fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

#[inline]
fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1 % m;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            acc = mulmod(acc, b, m);
        }
        b = mulmod(b, b, m);
        e >>= 1;
    }
    acc
}

#[inline]
fn invmod(a: u64, m: u64) -> u64 {
    powmod(a, m - 2, m)
}

/// Exact single-prime CKKS `ModDown` rescaling of one evaluation-domain RNS polynomial `c`:
/// drops the top prime `q_top = ring.pr[lvl - 1].p`, returning
/// `c'_j = (c_j - [c_{top}]_{q_top}) * q_top^{-1} mod q_j` for `j in 0..lvl - 1`.
pub fn rescale_poly_mod_down(ring: &C127Ring, mut c: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    let lvl = c.len();
    assert!(lvl >= 2 && lvl <= ring.pr.len(), "rescale_poly_mod_down requires 2..=ring.pr.len() active limbs");
    let top = lvl - 1;
    let ptop = &ring.pr[top];
    let q_top = ptop.p;
    let mut r_top = c.pop().unwrap();
    ring.inv_r(top, &mut r_top);
    let centered_top: Vec<i64> = r_top.iter().map(|&v| ptop.centered(v)).collect();
    par_map(top, |j| {
        let pr = &ring.pr[j];
        let qinv = pr.ctx().to_mont(invmod(q_top % pr.p, pr.p));
        let mut delta: Vec<u64> = centered_top.iter().map(|&v| pr.from_i64(v)).collect();
        ring.fwd_r(j, &mut delta);
        c[j].iter()
            .zip(&delta)
            .map(|(&xv, &d)| {
                let diff = if xv >= d { xv - d } else { xv + pr.p - d };
                pr.ctx().mul(diff, qinv)
            })
            .collect()
    })
}

/// Validates structural well-formedness and canonical RNS residues (`< p_j`) of `(b, a)` **before**
/// touching any secret key material.
pub(crate) fn validate_rns_ciphertext_well_formed(
    ring: &C127Ring,
    b: &[Vec<u64>],
    a: &[Vec<u64>],
    expected_level: usize,
    expected_len: usize,
) -> Result<(), String> {
    if b.len() != expected_level || a.len() != expected_level || expected_level == 0 || expected_level > ring.l {
        return Err(format!(
            "ciphertext level ({}, {}) does not match client-expected level {expected_level}",
            b.len(),
            a.len()
        ));
    }
    for j in 0..expected_level {
        let pj = ring.pr[j].p;
        if b[j].len() != expected_len || a[j].len() != expected_len {
            return Err(format!("limb {j} length mismatch (expected {expected_len})"));
        }
        if b[j].iter().any(|&v| v >= pj) || a[j].iter().any(|&v| v >= pj) {
            return Err(format!("non-canonical RNS residue >= p_{j} ({pj}) rejected before decryption"));
        }
    }
    Ok(())
}

/// Exact centered multi-limb integer reconstruction `round_center(res) in (-Q_lvl / 2, Q_lvl / 2]` over `Z`
/// (`BigSigned8`, up to `16` x 30-bit limbs = `480` bits with `0` truncation!).
pub(crate) fn garner_centered_exact(res_per_limb: &[Vec<u64>], q: &[u64], count: usize) -> Vec<BigSigned8> {
    let lvl = q.len();
    assert!(lvl >= 1 && lvl <= 16);
    if lvl == 1 {
        let p0 = q[0];
        return (0..count)
            .map(|i| {
                let v = res_per_limb[0][i];
                if v > p0 / 2 {
                    BigSigned8::from_sign_mag(true, [p0 - v, 0, 0, 0, 0, 0, 0, 0])
                } else {
                    BigSigned8::from_sign_mag(false, [v, 0, 0, 0, 0, 0, 0, 0])
                }
            })
            .collect();
    }
    let mut pre = [[1u64; 16]; 16];
    for j in 0..lvl {
        for i in 1..lvl {
            pre[j][i] = mulmod(pre[j][i - 1], q[i - 1] % q[j], q[j]);
        }
    }
    let mut inv_pre = [0u64; 16];
    for j in 0..lvl {
        inv_pre[j] = invmod(pre[j][j], q[j]);
    }
    let garner_stack = |r: &dyn Fn(usize) -> u64| -> [u64; 16] {
        let mut v = [0u64; 16];
        for j in 0..lvl {
            let mut acc = 0u64;
            for i in 0..j {
                acc = (acc + mulmod(v[i] % q[j], pre[j][i], q[j])) % q[j];
            }
            v[j] = mulmod((r(j) + q[j] - acc) % q[j], inv_pre[j], q[j]);
        }
        v
    };
    let half = garner_stack(&|j| q[j] - invmod(2, q[j]));
    (0..count)
        .map(|i| {
            let v = garner_stack(&|j| res_per_limb[j][i]);
            let above = (0..lvl).rev().find(|&k| v[k] != half[k]).is_some_and(|k| v[k] > half[k]);
            if above {
                let neg = garner_stack(&|j| (q[j] - res_per_limb[j][i]) % q[j]);
                BigSigned8::from_sign_mag(true, BigSigned8::from_garner_unsigned(&neg[..lvl], q))
            } else {
                BigSigned8::from_sign_mag(false, BigSigned8::from_garner_unsigned(&v[..lvl], q))
            }
        })
        .collect()
}

/// Leveled RNS-CKKS fixed-point rescaler over a 30-bit [`C127Ring`].
pub struct RnsRescaler<'r> {
    pub ring: &'r C127Ring,
}

impl<'r> RnsRescaler<'r> {
    pub fn new(ring: &'r C127Ring) -> Self {
        for j in 0..ring.l {
            assert!(ring.pr[j].p < RNS30_LIMIT, "prime {} exceeds 30-bit hardware limit", ring.pr[j].p);
        }
        Self { ring }
    }

    pub fn check_budget(&self, ct: &RescaleCt) -> Result<f64, String> {
        let lvl = ct.level();
        if lvl == 0 || lvl > self.ring.l || ct.a.len() != lvl {
            return Err(format!("invalid ciphertext level {lvl} for ring with l = {}", self.ring.l));
        }
        if !ct.scale.is_finite()
            || ct.scale <= 0.0
            || !ct.msg_bound.is_finite()
            || ct.msg_bound < 0.0
            || !ct.err_bound.is_finite()
            || ct.err_bound < 0.0
        {
            return Err("non-finite or negative scale / error bound".into());
        }
        let lq_half = self.ring.log2_q(lvl) - 1.0;
        let tot = ct.total_coeff_bound();
        let ltot = if tot <= 0.0 { f64::NEG_INFINITY } else { tot.log2() };
        if !(ltot < lq_half) {
            return Err(format!("ciphertext bound 2^{ltot:.2} exceeds Q_{lvl} / 2 = 2^{lq_half:.2}"));
        }
        Ok(lq_half - ltot.max(0.0))
    }

    pub fn try_encrypt_coeffs(
        &self,
        sk: &SecretKey,
        m: &[f64],
        scale: f64,
        lvl: usize,
        seeds: &SeedSource,
    ) -> Result<RescaleCt, SampleCapExceeded> {
        let rl = self.ring.rlen();
        assert!(m.len() == rl && lvl >= 1 && lvl <= self.ring.l);
        assert!(scale.is_finite() && scale > 0.0 && m.iter().all(|v| v.is_finite()));
        let msg_bound = m.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        let lq_half = self.ring.log2_q(lvl) - 1.0;
        let tot = scale * msg_bound + 1.5;
        assert!(tot <= 0.0 || tot.log2() < lq_half, "encrypt_coeffs input 2^{:.2} exceeds Q_{lvl}/2 = 2^{lq_half:.2}", tot.log2());

        sk.charge_samples(rl as u64)?;
        let batch = sk.next_batch();
        let raw_a = seeds.draw(b"c127ckks/seed_a");
        let mut raw_e = seeds.draw(b"c127ckks/seed_e");
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127ckks/batch_a").absorb_u64(lvl as u64).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127ckks/batch_e").absorb_u64(lvl as u64).absorb_u64(batch).absorb(&seed_a);
        zeroize_slice(&mut raw_e, 0u8);
        let mut ste = he.reader();
        let mut m_int = Vec::with_capacity(rl);
        for ch in m.chunks(4) {
            let byte = ste.next_byte();
            for (k, &mv) in ch.iter().enumerate() {
                let e = ((byte >> (2 * k)) & 1) as i128 - ((byte >> (2 * k + 1)) & 1) as i128;
                let qv = (mv * scale).round() as i128 + e;
                m_int.push(qv);
            }
        }
        let a = crate::c127_ctct_lora::RVecCt::expand_a_level(self.ring, &seed_a, 1, lvl);
        let b = par_map(lvl, |j| {
            let pr = &self.ring.pr[j];
            let mut c: Vec<u64> = m_int.iter().map(|&v| pr.from_i128(v)).collect();
            self.ring.fwd_r(j, &mut c);
            let out: Vec<u64> = c
                .iter()
                .zip(&a[j])
                .zip(&sk.s_eval[j])
                .map(|((&cv, &av), &sv)| {
                    let prod = pr.ctx().mul(av, sv);
                    if cv >= prod { cv - prod } else { cv + pr.p - prod }
                })
                .collect();
            zeroize_slice(&mut c, 0u64);
            out
        });
        zeroize_slice(&mut m_int, 0i128);
        let ct = RescaleCt { b, a, scale, msg_bound, err_bound: 1.5 };
        self.check_budget(&ct).expect("checked above");
        Ok(ct)
    }

    pub fn encrypt_coeffs(&self, sk: &SecretKey, m: &[f64], scale: f64, lvl: usize, seeds: &SeedSource) -> RescaleCt {
        self.try_encrypt_coeffs(sk, m, scale, lvl, seeds).expect("C127 SecretKey sample cap exceeded")
    }

    pub fn try_mul_scalar_i64(&self, ct: &RescaleCt, w: i64, w_scale: f64) -> Result<RescaleCt, String> {
        self.check_budget(ct)?;
        if !w_scale.is_finite() || w_scale <= 0.0 {
            return Err("w_scale must be finite and positive".into());
        }
        let lvl = ct.level();
        let w_abs = w.unsigned_abs() as f64;
        let out_scale = ct.scale * w_scale;
        let out_msg = ct.msg_bound * (w_abs / w_scale);
        let out_err = ct.err_bound * (w_abs.max(1.0));
        let probe = RescaleCt {
            b: ct.b.clone(),
            a: ct.a.clone(),
            scale: out_scale,
            msg_bound: out_msg,
            err_bound: out_err,
        };
        self.check_budget(&probe)?;
        let pairs: Vec<(Vec<u64>, Vec<u64>)> = par_map(lvl, |j| {
            let pr = &self.ring.pr[j];
            let wm = pr.from_i64(w);
            (
                ct.b[j].iter().map(|&v| pr.ctx().mul(v, wm)).collect(),
                ct.a[j].iter().map(|&v| pr.ctx().mul(v, wm)).collect(),
            )
        });
        let (b, a): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        Ok(RescaleCt { b, a, scale: out_scale, msg_bound: out_msg, err_bound: out_err })
    }

    pub fn mul_scalar_i64(&self, ct: &RescaleCt, w: i64, w_scale: f64) -> RescaleCt {
        self.try_mul_scalar_i64(ct, w, w_scale).expect("mul_scalar_i64 overflowed Q_lvl / 2")
    }

    pub fn rescale_mod_down(&self, ct: RescaleCt) -> RescaleCt {
        self.check_budget(&ct).expect("rescale_mod_down input already overflowed Q_lvl / 2");
        let lvl = ct.level();
        assert!(lvl >= 2, "cannot rescale below level 1");
        let q_top = self.ring.pr[lvl - 1].p as f64;
        let b = rescale_poly_mod_down(self.ring, ct.b);
        let a = rescale_poly_mod_down(self.ring, ct.a);
        let round_err = 0.5 * (1.0 + self.ring.mul_factor());
        let out = RescaleCt {
            b,
            a,
            scale: ct.scale / q_top,
            msg_bound: ct.msg_bound,
            err_bound: ct.err_bound / q_top + round_err,
        };
        self.check_budget(&out).expect("rescale_mod_down output overflowed Q_{lvl-1} / 2");
        out
    }

    /// Reconstructs exact centered integers `round_center(b + a s)` over `Z` (`BigSigned8`, `0` truncation)
    /// at the client-expected level `expected_level`, validating canonical residues `< p_j` **before**
    /// touching `sk`.
    fn decrypt_exact_integers_checked(
        &self,
        sk: &SecretKey,
        b: &[Vec<u64>],
        a: &[Vec<u64>],
        expected_level: usize,
    ) -> Result<Vec<BigSigned8>, String> {
        let rl = self.ring.rlen();
        validate_rns_ciphertext_well_formed(self.ring, b, a, expected_level, rl)?;
        if expected_level > 16 {
            return Err(format!("exact integer Garner supports up to 16 active limbs, got {expected_level}"));
        }
        let res: Vec<Vec<u64>> = par_map(expected_level, |j| {
            let pr = &self.ring.pr[j];
            let mut m: Vec<u64> = (0..rl)
                .map(|i| {
                    let prod = pr.ctx().mul(a[j][i], sk.s_eval[j][i]);
                    let s = b[j][i] + prod;
                    if s >= pr.p { s - pr.p } else { s }
                })
                .collect();
            self.ring.inv_r(j, &mut m);
            m.iter().map(|&v| pr.ctx().from_mont(v)).collect()
        });
        let q: Vec<u64> = self.ring.pr[..expected_level].iter().map(|p| p.p).collect();
        Ok(garner_centered_exact(&res, &q, rl))
    }

    /// Local-owner diagnostic decryption (`round_center(b + a s) / ct.scale`).
    ///
    /// **Security warning (`IND-CPA^D`)**: Never expose unrounded/unflooded output to external parties or use
    /// `ct.err_bound` as a security gate — call [`Self::decrypt_coeffs_indcpad`] with a client-owned
    /// [`ClientRescaleBudget`].
    pub fn try_decrypt_coeffs(&self, sk: &SecretKey, ct: &RescaleCt) -> Result<Vec<f64>, String> {
        self.check_budget(ct)?;
        let ints = self.decrypt_exact_integers_checked(sk, &ct.b, &ct.a, ct.level())?;
        Ok(ints.into_iter().map(|z| z.to_f64() / ct.scale).collect())
    }

    pub fn decrypt_coeffs(&self, sk: &SecretKey, ct: &RescaleCt) -> Vec<f64> {
        self.try_decrypt_coeffs(sk, ct).expect("decrypt_coeffs failed budget check")
    }

    /// `IND-CPA^D`-safe decryption (`ePrint 2020/1533`):
    /// 1. Validates `(ct.b, ct.a)` canonicality and `ct.level() == client_budget.expected_level` **before**
    ///    touching `sk`, **completely ignoring** unauthenticated `ct.err_bound`, `ct.msg_bound`, and `ct.scale`!
    /// 2. Reconstructs exact multi-limb integers `c_int in Z` (`BigSigned8`, up to 480 bits, zero 53-bit `f64` truncation).
    /// 3. Applies either certified `QuantizedGrid` rounding or exact integer Karney discrete-Gaussian
    ///    `D_{Z, 2^m}` smudging `c_int + z_flood` **over `Z` before converting to `f64`**.
    pub fn decrypt_coeffs_indcpad(
        &self,
        sk: &SecretKey,
        ct: &RescaleCt,
        client_budget: &ClientRescaleBudget,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        client_budget.check_fits(self.ring)?;
        match boundary {
            IndCpaDBoundary::OneShotEphemeral => Err(
                "OneShotEphemeral requires consuming EphemeralSessionClient::decrypt_once_indcpad by value (rejected on borrowed &SecretKey)".into(),
            ),
            IndCpaDBoundary::QuantizedGrid { step } => {
                if !step.is_finite() || step <= 0.0 {
                    return Err("QuantizedGrid step must be finite and positive".into());
                }
                let grid_int = step * client_budget.expected_scale;
                if !(client_budget.coeff_err_bound < 0.25 * grid_int) {
                    return Err(format!(
                        "QuantizedGrid insufficient client-certified headroom: err_bound {:.2} >= 0.25 * step * scale ({:.2})",
                        client_budget.coeff_err_bound,
                        0.25 * grid_int
                    ));
                }
                let ints = self.decrypt_exact_integers_checked(sk, &ct.b, &ct.a, client_budget.expected_level)?;
                Ok(ints
                    .into_iter()
                    .map(|z| {
                        let q = ((z.to_f64() / client_budget.expected_scale) / step).round() * step;
                        if q == 0.0 { 0.0 } else { q }
                    })
                    .collect())
            }
            IndCpaDBoundary::NoiseFlooding { stat_sec_bits } => {
                let (log2_s, s_f64) = dyadic_flood_log2_s(stat_sec_bits, self.ring.rlen(), client_budget.coeff_err_bound)?;
                let lq_half = self.ring.log2_q(client_budget.expected_level) - 1.0;
                let flooded_bound = client_budget.total_coeff_bound() + 8.0 * s_f64;
                if !flooded_bound.is_finite() || flooded_bound.log2() >= lq_half {
                    return Err(format!(
                        "NoiseFlooding bound 2^{:.2} (s = 2^{log2_s}) exceeds Q_{}/2 = 2^{lq_half:.2}",
                        flooded_bound.log2(),
                        client_budget.expected_level
                    ));
                }
                let ints = self.decrypt_exact_integers_checked(sk, &ct.b, &ct.a, client_budget.expected_level)?;
                let batch = sk.next_batch();
                let mut raw_seed = seeds.draw(b"c127ckks/indcpad_flood");
                let mut h = Ts::new(ds::NOISE);
                h.absorb(&raw_seed)
                    .absorb(b"c127ckks/flood_karney_z")
                    .absorb_u64(stat_sec_bits as u64)
                    .absorb_u64(log2_s as u64)
                    .absorb_u64(client_budget.expected_level as u64)
                    .absorb_u64(batch);
                zeroize_slice(&mut raw_seed, 0u8);
                let mut st = h.reader();
                Ok(ints
                    .into_iter()
                    .map(|c_int| {
                        let z_flood = sample_discrete_gaussian_dyadic(&mut st, log2_s);
                        c_int.add(z_flood).to_f64() / client_budget.expected_scale
                    })
                    .collect())
            }
        }
    }
}

/// Number of `W`-slots per polynomial (`DEG_W = 18`).
pub const RESCALE_W_SLOTS: usize = DEG_W;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primes_30bit_fit_signed_i32_sum_and_split_ring() {
        for n in [16usize, 512, 1024] {
            let ps = primes_30bit(n, 8, &[]);
            assert_eq!(ps.len(), 8);
            for (i, &p) in ps.iter().enumerate() {
                assert!(p < RNS30_LIMIT, "prime {p} >= 2^30");
                assert!(p + p < (1u64 << 31), "2p overflows signed i32");
                assert_eq!((p - 1) % (127 * 2 * n as u64), 0);
                assert!(is_prime_u64(p));
                assert!(!ps[..i].contains(&p));
            }
        }
    }

    #[test]
    fn rescale_mod_down_keeps_activation_magnitude_invariant_across_layers() {
        let n = 16;
        let chain = chain_30bit(n, 6, 2);
        let ring = C127Ring::with_chain(n, &chain);
        let rescaler = RnsRescaler::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"c127-rescale-30bit-test");
        let sk = SecretKey::keygen_with_tag(&ring, 30, &seeds);
        let rl = ring.rlen();

        let scale0 = ring.pr[ring.l - 1].p as f64;
        let x: Vec<f64> = (0..rl).map(|i| ((i as f64 * 0.137).sin()) * 0.85).collect();
        let mut ct = rescaler.encrypt_coeffs(&sk, &x, scale0, ring.l, &seeds);
        let mut ref_x = x.clone();

        for layer in 0..5 {
            let q_top = ring.pr[ct.level() - 1].p as f64;
            let gain = if layer % 2 == 0 { 0.75 } else { -0.625 };
            let w_int = (gain * q_top).round() as i64;
            ct = rescaler.mul_scalar_i64(&ct, w_int, q_top);
            ct = rescaler.rescale_mod_down(ct);
            for v in &mut ref_x {
                *v *= gain;
            }
            assert!((ct.scale / scale0 - 1.0).abs() < 1e-3, "layer {layer}: scale drifted to {}", ct.scale);
            let dec = rescaler.decrypt_coeffs(&sk, &ct);
            let max_err = dec.iter().zip(&ref_x).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
            assert!(max_err < 1e-4, "layer {layer}: max_err = {max_err}");
        }
        assert_eq!(ct.level(), 1);
    }

    #[test]
    fn rescale_mod_down_exact_against_u128_crt_reference() {
        let n = 8;
        let chain = chain_30bit(n, 3, 1);
        let ring = C127Ring::with_chain(n, &chain);
        let rl = ring.rlen();
        let (q0, q1, q2) = (ring.pr[0].p, ring.pr[1].p, ring.pr[2].p);
        let ints: Vec<i128> = (0..rl)
            .map(|i| {
                let sgn = if i % 2 == 0 { 1i128 } else { -1 };
                sgn * ((i as i128 + 1) * 123_456_789_012_345i128)
            })
            .collect();
        let c: Vec<Vec<u64>> = (0..3)
            .map(|j| {
                let pr = &ring.pr[j];
                let mut v: Vec<u64> = ints.iter().map(|&z| pr.from_i128(z)).collect();
                ring.fwd_r(j, &mut v);
                v
            })
            .collect();
        let rescaled = rescale_poly_mod_down(&ring, c);
        assert_eq!(rescaled.len(), 2);
        let mut r0 = rescaled[0].clone();
        let mut r1 = rescaled[1].clone();
        ring.inv_r(0, &mut r0);
        ring.inv_r(1, &mut r1);
        let q01 = q0 as i128 * q1 as i128;
        let q0inv = invmod(q0 % q1, q1) as i128;
        for i in 0..rl {
            let a0 = ring.pr[0].ctx().from_mont(r0[i]) as i128;
            let a1 = ring.pr[1].ctx().from_mont(r1[i]) as i128;
            let h = ((a1 - a0 % q1 as i128).rem_euclid(q1 as i128) * q0inv) % q1 as i128;
            let mut got = a0 + q0 as i128 * h;
            if got > q01 / 2 {
                got -= q01;
            }
            let z = ints[i];
            let rem = z.rem_euclid(q2 as i128);
            let cen = if rem > (q2 / 2) as i128 { rem - q2 as i128 } else { rem };
            let want = (z - cen) / q2 as i128;
            assert_eq!(got, want, "coeff {i}");
        }
    }

    #[test]
    fn karney_exact_discrete_gaussian_masks_low_bits_above_2_pow_53() {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"karney-dyadic-70bit-test");
        let mut st = h.reader();
        // At `log2_s = 70` (`s = 2^70 >> 2^53`), floating-point `f64` Gaussian multiplication `z * 2^70`
        // zeroes out the bottom 17 integer bits (`limbs[0] & 0x1FFFF == 0`), leaking `e_eval mod 2^17`!
        // Karney's exact integer sampler MUST populate all 70 low bits uniformly.
        let mut low17_nonzero = 0usize;
        let mut sum_norm = 0.0f64;
        let mut sum_sq_norm = 0.0f64;
        let samples = 2_000usize;
        let s_f64 = 2f64.powi(70);
        for _ in 0..samples {
            let z = sample_discrete_gaussian_dyadic(&mut st, 70);
            if (z.limbs[0] & 0x1_FFFF) != 0 {
                low17_nonzero += 1;
            }
            let r = z.to_f64() / s_f64;
            sum_norm += r;
            sum_sq_norm += r * r;
        }
        assert!(
            low17_nonzero > samples - 5,
            "expected ~100% non-zero low-17 bits at sigma=2^70, got {low17_nonzero}/{samples}"
        );
        let mean = sum_norm / (samples as f64);
        let var = sum_sq_norm / (samples as f64) - mean * mean;
        assert!(mean.abs() < 0.1 && (var - 1.0).abs() < 0.15, "mean={mean:.3}, var={var:.3}");
    }

    #[test]
    fn unrounded_decrypt_coeffs_leaks_full_secret_key_in_one_query_while_client_budget_indcpad_blocks_it_and_ignores_tampered_ct_bounds() {
        let n = 16;
        let chain = chain_30bit(n, 4, 1);
        let ring = C127Ring::with_chain(n, &chain);
        let rescaler = RnsRescaler::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"c127-indcpad-key-recovery-falsifier");
        let sk = SecretKey::keygen_with_tag(&ring, 777, &seeds);
        let rl = ring.rlen();

        let scale = (ring.pr[1].p as f64) * (ring.pr[2].p as f64) * 0.25;
        let m: Vec<f64> = (0..rl).map(|i| (((i as i64 * 13) % 65) - 32) as f64 / 64.0).collect();
        let ct = rescaler.encrypt_coeffs(&sk, &m, scale, 3, &seeds);
        let client_budget = ClientRescaleBudget::fresh(&ring, 3, scale, 0.5).unwrap();

        let recover_sk_from_dec = |dec: &[f64]| -> Vec<i8> {
            let pr0 = &ring.pr[0];
            let mut c_eval: Vec<u64> = dec
                .iter()
                .map(|&dv| pr0.from_i128((dv * scale).round() as i128))
                .collect();
            ring.fwd_r(0, &mut c_eval);
            let mut s_eval_guess: Vec<u64> = (0..rl)
                .map(|i| {
                    let av = pr0.ctx().from_mont(ct.a[0][i]);
                    if av == 0 {
                        return 0;
                    }
                    let diff = if c_eval[i] >= ct.b[0][i] {
                        c_eval[i] - ct.b[0][i]
                    } else {
                        c_eval[i] + pr0.p - ct.b[0][i]
                    };
                    pr0.ctx().mul(diff, pr0.ctx().to_mont(invmod(av, pr0.p)))
                })
                .collect();
            ring.inv_r(0, &mut s_eval_guess);
            s_eval_guess
                .into_iter()
                .map(|v| pr0.centered(v).clamp(-128, 127) as i8)
                .collect()
        };

        // 1. Raw unrounded decryption recovers 100% of `sk.s` (`288/288` coefficients) in ONE query!
        let ct30 = rescaler.encrypt_coeffs(&sk, &m, ring.pr[0].p as f64 * 0.25, 2, &seeds);
        let raw_dec30 = rescaler.decrypt_coeffs(&sk, &ct30);
        let pr0 = &ring.pr[0];
        let mut c30_eval: Vec<u64> = raw_dec30
            .iter()
            .map(|&dv| pr0.from_i128((dv * ct30.scale).round() as i128))
            .collect();
        ring.fwd_r(0, &mut c30_eval);
        let mut s_rec_eval: Vec<u64> = (0..rl)
            .map(|i| {
                let av = pr0.ctx().from_mont(ct30.a[0][i]);
                let diff = if c30_eval[i] >= ct30.b[0][i] {
                    c30_eval[i] - ct30.b[0][i]
                } else {
                    c30_eval[i] + pr0.p - ct30.b[0][i]
                };
                pr0.ctx().mul(diff, pr0.ctx().to_mont(invmod(av, pr0.p)))
            })
            .collect();
        ring.inv_r(0, &mut s_rec_eval);
        let leaked_s: Vec<i8> = s_rec_eval.into_iter().map(|v| pr0.centered(v) as i8).collect();
        assert_eq!(leaked_s, sk.s, "1-query unrounded CKKS decryption must demonstrate full sk recovery");

        // 2. Safe path A: QuantizedGrid (`step = 1/64`) using `client_budget` recovers exact `m` & blocks leak!
        let safe_grid = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &client_budget, IndCpaDBoundary::QuantizedGrid { step: 1.0 / 64.0 }, &seeds)
            .expect("grid headroom holds");
        assert_eq!(safe_grid, m);
        assert!(recover_sk_from_dec(&safe_grid).iter().zip(&sk.s).filter(|(a, b)| a == b).count() < rl / 2);

        // 3. Safe path B: Exact integer Karney `NoiseFlooding { stat_sec_bits: 40 }` blocks leak!
        //    With joint-vector TVD flooding (`s = 2^ceil(log2(2^40 * sqrt(288) * 1.5)) = 2^45`),
        //    at 58-bit `scale = p_1 * p_2 * 0.25` each smudged coefficient has `sigma = 2^45 / scale ~ 1.22e-4`
        //    (`max_err` over 288 draws sits tightly inside `(0.5 * sigma, 8.0 * sigma)`), while encrypting at
        //    `lvl = 4` with 88-bit `scale_lvl4 = p_1 * p_2 * p_3 * 0.25` keeps `max_err < 1e-6` (`sigma ~ 1.14e-13`).
        let (log2_s, s_f64) = dyadic_flood_log2_s(40, rl, client_budget.coeff_err_bound).unwrap();
        assert_eq!(log2_s, 45);
        let sigma_msg = s_f64 / scale;
        let safe_flood1 = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &client_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds)
            .expect("40-bit statistical flooding fits Q_3 / 2");
        let safe_flood2 = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &client_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds)
            .expect("second flooded decrypt advances BatchCounter");
        assert_ne!(safe_flood1, safe_flood2);
        let max_flood_err = safe_flood1.iter().zip(&m).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(
            max_flood_err > 0.5 * sigma_msg && max_flood_err < 8.0 * sigma_msg,
            "58-bit scale flooded max_err = {max_flood_err} outside (0.5, 8.0) * sigma ({sigma_msg})"
        );
        assert!(recover_sk_from_dec(&safe_flood1).iter().zip(&sk.s).filter(|(a, b)| a == b).count() < rl / 2);

        let scale_lvl4 = scale * (ring.pr[3].p as f64);
        let ct_lvl4 = rescaler.encrypt_coeffs(&sk, &m, scale_lvl4, 4, &seeds);
        let budget_lvl4 = ClientRescaleBudget::fresh(&ring, 4, scale_lvl4, 0.5).unwrap();
        let safe_flood_lvl4 = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct_lvl4, &budget_lvl4, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds)
            .expect("40-bit statistical flooding at 88-bit scale fits Q_4 / 2");
        let max_flood_err_lvl4 = safe_flood_lvl4.iter().zip(&m).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(max_flood_err_lvl4 < 1e-6, "88-bit flooded max_err = {max_flood_err_lvl4}");

        // 4. P1-5 Negative Falsifier: A malicious server evaluates a noisy rescaling step (raising true noise
        //    to `~ 2^12`) and then LIES by overwriting `ct_mal.err_bound = 0.0` (attempting to trick
        //    `QuantizedGrid` into accepting a fine grid `step = 1e-9` and trick `NoiseFlooding` into using
        //    `sigma_flood = 2^20 * 1` instead of `2^20 * B_circuit`!).
        let q_top = ring.pr[2].p as f64;
        let w_int = (0.5 * q_top).round() as i64;
        let mut ct_mal = rescaler.rescale_mod_down(rescaler.mul_scalar_i64(&ct, w_int, q_top));
        ct_mal.err_bound = 0.0; // Malicious server lies about error bound!
        ct_mal.msg_bound = 0.0;
        let eval_budget = client_budget
            .advance_scalar_chain(&ring, &[(w_int, q_top, true)])
            .expect("client computes true post-rescale budget");
        assert!(eval_budget.coeff_err_bound > 1_000.0);
        // Client MUST reject `step = 1e-16` despite `ct_mal.err_bound == 0.0`!
        assert!(rescaler
            .decrypt_coeffs_indcpad(&sk, &ct_mal, &eval_budget, IndCpaDBoundary::QuantizedGrid { step: 1e-16 }, &seeds)
            .is_err());
        // Client MUST reject wrong level (`ct` is level 3, `eval_budget` expects level 2) and non-canonical residues!
        assert!(rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &eval_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 20 }, &seeds)
            .is_err());
        let mut ct_noncanon = ct_mal.clone();
        ct_noncanon.b[0][0] = ring.pr[0].p; // Non-canonical residue == p_0!
        assert!(rescaler
            .decrypt_coeffs_indcpad(&sk, &ct_noncanon, &eval_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 20 }, &seeds)
            .is_err());
    }
}
