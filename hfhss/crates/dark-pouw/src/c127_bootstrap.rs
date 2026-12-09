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
use crate::c127_coeff_gemm::{switch_slot_error, CkksChannelCt, CtMeta};
use crate::c127_ctct_lora::KsKey;
use crate::compact_mlwe::SampleCapExceeded;
use crate::partial_uplift::{
    cts_w_diag_scale, gaussian_period_values, CoeffToSlotWPlan, PartialUpliftServer, WrapStripSpec, GAP_FULL_DENOM,
};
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
// Exact 512-Bit Signed Integer CRT, Constant-Time B-Spline Flooding & (Test-Only) Karney Reference Sampler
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
    #[cfg(test)]
    pub const ZERO: Self = Self { neg: false, limbs: [0u64; 8] };

    #[cfg(test)]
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

    #[cfg(test)]
    pub fn from_sign_mag(neg: bool, limbs: [u64; 8]) -> Self {
        if limbs.iter().all(|&w| w == 0) {
            Self::ZERO
        } else {
            Self { neg, limbs }
        }
    }

    #[cfg(test)]
    fn cmp_mag(a: &[u64; 8], b: &[u64; 8]) -> std::cmp::Ordering {
        for k in (0..8).rev() {
            if a[k] != b[k] {
                return a[k].cmp(&b[k]);
            }
        }
        std::cmp::Ordering::Equal
    }

    #[cfg(test)]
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

    #[cfg(test)]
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

    #[cfg(test)]
    /// Exact signed integer addition over `Z` (variable time; test reference for [`Self::add_i128_ct`]).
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

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
fn cmp_u256(a: &[u64; 4], b: &[u64; 4]) -> std::cmp::Ordering {
    for k in (0..4).rev() {
        if a[k] != b[k] {
            return a[k].cmp(&b[k]);
        }
    }
    std::cmp::Ordering::Equal
}

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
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

/// Certified shift constant of the order-4 integer B-spline `B_W` (law of `U_1 + U_2 + U_3 + U_4 - 2 (W - 1)`,
/// `U_i` uniform on `{0, ..., W - 1}`): `W^2 * H^2(B_W, B_W + 1) <= 0.4` for every `W >= 16`, where
/// `H^2(P, Q) = 1/2 sum_x (sqrt P(x) - sqrt Q(x))^2`. Exact enumeration gives `0.3928` at `W = 16`, decreasing
/// monotonically to the continuous Fisher limit `I / 8 = 0.3895` (checked by
/// `tests::bspline4_hellinger_shift_constant_is_certified_by_exact_enumeration`).
pub(crate) const BSPLINE4_HELLINGER_C: f64 = 0.4;
/// Smallest flooding width `log2 W` covered by [`BSPLINE4_HELLINGER_C`].
pub(crate) const BSPLINE4_MIN_LOG2_W: u32 = 4;
/// Largest width the `i128` sampler supports (`|z| <= 2 (W - 1) < 2^122`).
pub(crate) const BSPLINE4_MAX_LOG2_W: u32 = 120;

/// Width of the constant-time flooding noise for one decryption that exposes `total_exposed_coeffs` integer
/// coefficients, each carrying an evaluation error of absolute value at most `client_coeff_err_bound`.
///
/// For an integer shift `e` (`|e| <= e_max = floor(client_coeff_err_bound) + 1`, covering the half-unit
/// rounding between the real and the simulated integer), Cauchy-Schwarz over the `|e|` unit steps gives
/// `H^2(B_W, B_W + e) <= e^2 H^2(B_W, B_W + 1) <= e^2 C / W^2`. Hellinger affinity multiplies across the `N`
/// independent coordinates, so `1 - BC <= N e_max^2 C / W^2`, and the statistical distance between the flooded
/// output and its simulation is at most `sqrt(2 N C) e_max / W`. The width is the smallest power of two with
/// `W >= 2^stat_sec_bits * e_max * sqrt(2 C N)`: the same `sqrt(N)` joint-vector calibration as a Gaussian.
/// Returns `(log2 W, max |z|)`; `max |z| = 2 (W - 1)` is a hard bound, so the modulus check needs no tail factor.
pub(crate) fn ct_flood_log2_w(stat_sec_bits: u32, total_exposed_coeffs: usize, client_coeff_err_bound: f64) -> Result<(u32, f64), String> {
    if stat_sec_bits == 0 || stat_sec_bits > 100 {
        return Err(format!("stat_sec_bits {stat_sec_bits} must be in 1..=100"));
    }
    if !client_coeff_err_bound.is_finite() || client_coeff_err_bound < 0.0 {
        return Err("invalid client_coeff_err_bound".into());
    }
    if total_exposed_coeffs == 0 {
        return Err("empty flooding vector".into());
    }
    let e_max = client_coeff_err_bound.floor() + 1.0;
    let log2_target = stat_sec_bits as f64
        + e_max.log2()
        + 0.5 * (2.0 * BSPLINE4_HELLINGER_C * total_exposed_coeffs as f64).log2();
    // `floor + 1` is strictly above the target whatever the rounding of `log2`.
    let log2_w = (log2_target.floor().max(0.0) as u32 + 1).max(BSPLINE4_MIN_LOG2_W);
    if log2_w > BSPLINE4_MAX_LOG2_W {
        return Err(format!("required flooding width 2^{log2_w} exceeds the 2^{BSPLINE4_MAX_LOG2_W} sampler limit"));
    }
    Ok((log2_w, 2.0 * 2f64.powi(log2_w as i32)))
}

/// Constant-time order-4 B-spline flooding sample `U_1 + U_2 + U_3 + U_4 - 2 (W - 1)` with `W = 2^log2_w`.
/// Always reads exactly `8` words from `st`, and has no branch or memory access depending on them.
pub(crate) fn sample_bspline4_ct(st: &mut FieldStream, log2_w: u32) -> i128 {
    assert!((BSPLINE4_MIN_LOG2_W..=BSPLINE4_MAX_LOG2_W).contains(&log2_w), "log2_w = {log2_w} out of range");
    let mask: u128 = (1u128 << log2_w) - 1;
    let mut sum: u128 = 0;
    for _ in 0..4 {
        let u = ((st.next_u64() as u128) | ((st.next_u64() as u128) << 64)) & mask;
        sum += u;
    }
    sum as i128 - 2 * mask as i128
}

/// `(mask & a) | (!mask & b)` on every word.
#[inline(always)]
fn ct_select8(mask: u64, a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
    std::array::from_fn(|k| (mask & a[k]) | (!mask & b[k]))
}

/// Two's-complement negation of `x` when `mask` is all ones, identity when it is zero.
#[inline(always)]
fn ct_cond_neg8(mask: u64, x: &[u64; 8]) -> [u64; 8] {
    let mut out = [0u64; 8];
    let mut carry = (mask & 1) as u128;
    for k in 0..8 {
        let s = ((x[k] ^ mask) as u128) + carry;
        out[k] = s as u64;
        carry = s >> 64;
    }
    out
}

impl BigSigned8 {
    /// `self + z` over `Z` without a branch on either operand: both go to 512-bit two's complement, one carry
    /// chain adds them, and the sign and magnitude come back through a masked negation. Requires
    /// `|self| < 2^480` (Garner output) and `|z| < 2^127`.
    pub fn add_i128_ct(self, z: i128) -> Self {
        let m_self = 0u64.wrapping_sub(self.neg as u64);
        let t = ct_cond_neg8(m_self, &self.limbs);
        let zl = z as u128;
        let zext = 0u64.wrapping_sub((zl >> 127) as u64);
        let zw = [zl as u64, (zl >> 64) as u64, zext, zext, zext, zext, zext, zext];
        let mut sum = [0u64; 8];
        let mut carry = 0u128;
        for k in 0..8 {
            let s = (t[k] as u128) + (zw[k] as u128) + carry;
            sum[k] = s as u64;
            carry = s >> 64;
        }
        let neg_bit = sum[7] >> 63;
        let limbs = ct_cond_neg8(0u64.wrapping_sub(neg_bit), &sum);
        let nonzero = limbs.iter().fold(0u64, |a, &w| a | w);
        let nonzero_bit = (nonzero | nonzero.wrapping_neg()) >> 63;
        Self { neg: (neg_bit & nonzero_bit) == 1, limbs }
    }
}

#[cfg(test)]
#[test]
fn flooding_covers_the_joint_coefficient_vector() {
    assert_eq!(dyadic_flood_log2_s(32, 1, 8.0).unwrap().0, 35);
    assert_eq!(dyadic_flood_log2_s(32, 64 * 18432, 8.0).unwrap().0, 46);
    assert_eq!(dyadic_flood_log2_s(64, 1, 1.0f64.next_up()).unwrap().0, 65);
    assert!(dyadic_flood_log2_s(118, 4, 1.0).is_err());
    assert!(dyadic_flood_log2_s(32, 0, 1.0).is_err());
    // Constant-time B-spline width: `2^40 * 2 * sqrt(0.8 * 288) = 2^44.93 -> W = 2^45` (the Gaussian width of the
    // historical leak test), and the `sqrt(N)` scaling over a `64 x 18,432`-coefficient joint vector.
    assert_eq!(ct_flood_log2_w(40, 288, 1.5).unwrap().0, 45);
    assert_eq!(ct_flood_log2_w(32, 1, 8.0).unwrap().0, 36);
    assert_eq!(ct_flood_log2_w(32, 64 * 18432, 8.0).unwrap().0, 46);
    assert_eq!(ct_flood_log2_w(1, 1, 0.0).unwrap().0, BSPLINE4_MIN_LOG2_W);
    assert!(ct_flood_log2_w(100, 1 << 40, 1e6).is_err());
    assert!(ct_flood_log2_w(32, 0, 1.0).is_err());
    assert!(ct_flood_log2_w(0, 4, 1.0).is_err());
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

/// `x - p` if `x >= p`, else `x`, for `x < 2p` and `p < 2^63`, by mask (no branch on `x`).
#[inline(always)]
fn ct_reduce_once(x: u64, p: u64) -> u64 {
    let t = x.wrapping_sub(p);
    t.wrapping_add(p & 0u64.wrapping_sub(t >> 63))
}

/// A public multiplier `w < p` with its Shoup quotient `floor(w 2^64 / p)`: `x w mod p` for any `x < 2^64` is one
/// high and two low 64-bit products plus one masked subtraction (no division, no data-dependent branch).
#[derive(Clone, Copy, Debug, Default)]
struct ShoupMul {
    w: u64,
    w_shoup: u64,
}

impl ShoupMul {
    fn new(w: u64, p: u64) -> Self {
        assert!(w < p && p < 1 << 62, "Shoup multiplier needs w < p < 2^62");
        Self { w, w_shoup: (((w as u128) << 64) / p as u128) as u64 }
    }

    /// `x w mod p` in `[0, p)`: `x w - floor(x w' / 2^64) p` lies in `[0, 2p)`.
    #[inline(always)]
    fn mul(self, x: u64, p: u64) -> u64 {
        let q = ((x as u128 * self.w_shoup as u128) >> 64) as u64;
        ct_reduce_once(x.wrapping_mul(self.w).wrapping_sub(q.wrapping_mul(p)), p)
    }
}

/// Exact centered multi-limb integer reconstruction `round_center(res) in (-Q_lvl / 2, Q_lvl / 2]` over `Z`
/// (`BigSigned8`, up to `16` x 30-bit limbs = `480` bits with `0` truncation!).
///
/// Every operation on residue data is division-free and branch-free: the mixed-radix (Garner) digits use
/// Shoup multiplication by the public constants `prod_{m<i} q_m mod q_j` and their inverses, sums are
/// reduced by mask, both sign candidates are reconstructed, and the sign is chosen by mask. Divisions and
/// modular inverses touch only the public moduli, once per call.
pub(crate) fn garner_centered_exact(res_per_limb: &[Vec<u64>], q: &[u64], count: usize) -> Vec<BigSigned8> {
    let lvl = q.len();
    assert!(lvl >= 1 && lvl <= 16);
    assert!(q.iter().all(|&p| p > 2 && p < 1 << 62), "Garner moduli must lie in (2, 2^62)");
    if lvl == 1 {
        let p0 = q[0];
        return (0..count)
            .map(|i| {
                let v = res_per_limb[0][i];
                let gt = 0u64.wrapping_sub(((p0 / 2) < v) as u64);
                let mag = (v & !gt) | (p0.wrapping_sub(v) & gt);
                BigSigned8 { neg: gt & 1 == 1, limbs: [mag, 0, 0, 0, 0, 0, 0, 0] }
            })
            .collect();
    }
    let mut pre = [[1u64; 16]; 16];
    for j in 0..lvl {
        for i in 1..lvl {
            pre[j][i] = mulmod(pre[j][i - 1], q[i - 1] % q[j], q[j]);
        }
    }
    let mut pre_sh = [[ShoupMul::default(); 16]; 16];
    let mut inv_sh = [ShoupMul::default(); 16];
    for j in 0..lvl {
        for i in 0..j {
            pre_sh[j][i] = ShoupMul::new(pre[j][i], q[j]);
        }
        inv_sh[j] = ShoupMul::new(invmod(pre[j][j], q[j]), q[j]);
    }
    // Digit `j`: `v_j = (r_j - sum_{i<j} v_i prod_{m<i} q_m) (prod_{m<j} q_m)^{-1} mod q_j`. Inputs need only be
    // `< 2^63`; Shoup reduces any `x < 2^64`, so the canonical-residue and negated inputs share one path.
    let garner_stack = |r: &dyn Fn(usize) -> u64| -> [u64; 16] {
        let mut v = [0u64; 16];
        for j in 0..lvl {
            let qj = q[j];
            let mut acc = 0u64;
            for i in 0..j {
                acc = ct_reduce_once(acc + pre_sh[j][i].mul(v[i], qj), qj);
            }
            v[j] = inv_sh[j].mul(r(j) + qj - acc, qj);
        }
        v
    };
    let half = garner_stack(&|j| q[j] - invmod(2, q[j]));
    // Both reconstructions are always computed and the sign is chosen by mask: the comparison against
    // `Q / 2` scans every mixed-radix digit, so no branch or early exit depends on the (secret) value.
    // `q_j - r` is `q_j` for `r = 0`, which the Shoup step reduces to `0` like any other multiple of `q_j`.
    (0..count)
        .map(|i| {
            let v = garner_stack(&|j| res_per_limb[j][i]);
            let neg = garner_stack(&|j| q[j] - res_per_limb[j][i]);
            let (mut gt, mut lt) = (0u64, 0u64);
            for k in (0..lvl).rev() {
                let undecided = !(gt | lt);
                let k_gt = 0u64.wrapping_sub((half[k] < v[k]) as u64);
                let k_lt = 0u64.wrapping_sub((v[k] < half[k]) as u64);
                gt |= undecided & k_gt;
                lt |= undecided & k_lt;
            }
            let pos_mag = BigSigned8::from_garner_unsigned(&v[..lvl], q);
            let neg_mag = BigSigned8::from_garner_unsigned(&neg[..lvl], q);
            let limbs = ct_select8(gt, &neg_mag, &pos_mag);
            let nonzero = limbs.iter().fold(0u64, |a, &w| a | w);
            let nonzero_bit = (nonzero | nonzero.wrapping_neg()) >> 63;
            BigSigned8 { neg: (gt & 1 & nonzero_bit) == 1, limbs }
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
                let (log2_w, z_max) = ct_flood_log2_w(stat_sec_bits, self.ring.rlen(), client_budget.coeff_err_bound)?;
                let lq_half = self.ring.log2_q(client_budget.expected_level) - 1.0;
                let flooded_bound = client_budget.total_coeff_bound() + z_max;
                if !flooded_bound.is_finite() || flooded_bound.log2() >= lq_half {
                    return Err(format!(
                        "NoiseFlooding bound 2^{:.2} (W = 2^{log2_w}) exceeds Q_{}/2 = 2^{lq_half:.2}",
                        flooded_bound.log2(),
                        client_budget.expected_level
                    ));
                }
                let ints = self.decrypt_exact_integers_checked(sk, &ct.b, &ct.a, client_budget.expected_level)?;
                let batch = sk.next_batch();
                let mut raw_seed = seeds.draw(b"c127ckks/indcpad_flood");
                let mut h = Ts::new(ds::NOISE);
                h.absorb(&raw_seed)
                    .absorb(b"c127ckks/flood_bspline4_ct")
                    .absorb_u64(stat_sec_bits as u64)
                    .absorb_u64(log2_w as u64)
                    .absorb_u64(client_budget.expected_level as u64)
                    .absorb_u64(batch);
                zeroize_slice(&mut raw_seed, 0u8);
                let mut st = h.reader();
                Ok(ints
                    .into_iter()
                    .map(|c_int| {
                        let z_flood = sample_bspline4_ct(&mut st, log2_w);
                        c_int.add_i128_ct(z_flood).to_f64() / client_budget.expected_scale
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

    /// Exact enumeration of the order-4 integer B-spline for `W = 16 .. 512`: `W^2 H^2(B_W, B_W + 1)` must stay
    /// below the certified constant and decrease with `W` (refutes `BSPLINE4_HELLINGER_C`).
    #[test]
    fn bspline4_hellinger_shift_constant_is_certified_by_exact_enumeration() {
        let mut prev = f64::INFINITY;
        for log2_w in BSPLINE4_MIN_LOG2_W..=9 {
            let w = 1usize << log2_w;
            let mut p: Vec<u128> = vec![1; w];
            for _ in 0..3 {
                let mut q = vec![0u128; p.len() + w - 1];
                for (i, &pi) in p.iter().enumerate() {
                    for qv in &mut q[i..i + w] {
                        *qv += pi;
                    }
                }
                p = q;
            }
            let total = (w as f64).powi(4);
            assert_eq!(p.iter().sum::<u128>() as f64, total);
            let mut sq = vec![0.0f64];
            sq.extend(p.iter().map(|&c| (c as f64 / total).sqrt()));
            sq.push(0.0);
            let h2: f64 = 0.5 * sq.windows(2).map(|d| (d[1] - d[0]).powi(2)).sum::<f64>();
            let c = h2 * (w * w) as f64;
            assert!(c <= BSPLINE4_HELLINGER_C, "W = {w}: W^2 H^2 = {c}");
            assert!(c < prev, "W = {w}: W^2 H^2 = {c} did not decrease");
            prev = c;
        }
    }

    /// The constant-time sampler stays inside `[-2 (W - 1), 2 (W - 1)]`, is centred, has variance `4 (W^2 - 1) / 12`,
    /// fills every low bit at `W = 2^70`, and always consumes exactly 8 words.
    #[test]
    fn bspline4_ct_sampler_range_moments_low_bits_and_fixed_draw_count() {
        let stream = || {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"bspline4-ct-sampler-test");
            h.reader()
        };
        let (mut st, mut twin) = (stream(), stream());
        let log2_w = 70u32;
        let w = 2f64.powi(log2_w as i32);
        let bound = 2 * ((1i128 << log2_w) - 1);
        let (samples, mut low17_nonzero, mut sum, mut sum_sq) = (4_000usize, 0usize, 0.0f64, 0.0f64);
        for _ in 0..samples {
            let z = sample_bspline4_ct(&mut st, log2_w);
            for _ in 0..8 {
                twin.next_u64();
            }
            assert!(z.abs() <= bound);
            if z & 0x1_FFFF != 0 {
                low17_nonzero += 1;
            }
            let r = z as f64 / w;
            sum += r;
            sum_sq += r * r;
        }
        assert_eq!(st.next_u64(), twin.next_u64(), "sampler must read exactly 8 words per draw");
        assert!(low17_nonzero > samples - 5);
        let mean = sum / samples as f64;
        let var = sum_sq / samples as f64 - mean * mean;
        assert!(mean.abs() < 0.05, "mean {mean}");
        assert!((var - 1.0 / 3.0).abs() < 0.03, "variance {var} vs 1/3");
    }

    /// `add_i128_ct` agrees with the exact reference addition on signs, zero, carries across words and
    /// cancellation to zero.
    #[test]
    fn add_i128_ct_matches_reference_signed_addition() {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(b"add-i128-ct-test");
        let mut st = h.reader();
        let mut cases: Vec<(BigSigned8, i128)> = vec![
            (BigSigned8::ZERO, 0),
            (BigSigned8::ZERO, -5),
            (BigSigned8::from_sign_mag(false, [5, 0, 0, 0, 0, 0, 0, 0]), -5),
            (BigSigned8::from_sign_mag(true, [u64::MAX, u64::MAX, 0, 0, 0, 0, 0, 0]), i128::MAX),
            (BigSigned8::from_sign_mag(false, [0, 0, 1, 0, 0, 0, 0, 0]), -1),
            (BigSigned8::from_sign_mag(true, [0, 0, 0, 0, 0, 0, 0, 1 << 30]), 1i128 << 121),
        ];
        for _ in 0..2_000 {
            let mut limbs = [0u64; 8];
            let top = (st.next_u64() % 8) as usize;
            for l in limbs.iter_mut().take(top + 1) {
                *l = st.next_u64();
            }
            limbs[7] &= (1u64 << 32) - 1;
            let neg = st.next_u64() & 1 == 1;
            let z = ((st.next_u64() as u128 | ((st.next_u64() as u128) << 64)) >> (st.next_u64() % 64 + 6)) as i128;
            let z = if st.next_u64() & 1 == 1 { -z } else { z };
            cases.push((BigSigned8::from_sign_mag(neg, limbs), z));
        }
        for (a, z) in cases {
            let zb = BigSigned8::from_sign_mag(z < 0, [z.unsigned_abs() as u64, (z.unsigned_abs() >> 64) as u64, 0, 0, 0, 0, 0, 0]);
            assert_eq!(a.add_i128_ct(z), a.add(zb), "a = {a:?}, z = {z}");
        }
    }

    /// Branch-free centred Garner agrees with direct centred lifting of small signed integers, including `0`,
    /// `+-1` and the `Q / 2` boundary.
    #[test]
    fn garner_centered_exact_is_branch_free_and_matches_signed_lift() {
        let q: Vec<u64> = primes_30bit(16, 3, &[]);
        let qq: u128 = q.iter().map(|&p| p as u128).product();
        let half = (qq - 1) / 2;
        let vals: Vec<i128> = vec![0, 1, -1, 12_345, -987_654_321, half as i128, -(half as i128), 1 << 80, -(1 << 85)];
        let res: Vec<Vec<u64>> = q
            .iter()
            .map(|&p| vals.iter().map(|&v| v.rem_euclid(p as i128) as u64).collect())
            .collect();
        let got = garner_centered_exact(&res, &q, vals.len());
        for (g, &v) in got.iter().zip(&vals) {
            let m = v.unsigned_abs();
            let want = BigSigned8::from_sign_mag(v < 0, [m as u64, (m >> 64) as u64, 0, 0, 0, 0, 0, 0]);
            assert_eq!(*g, want, "value {v}");
        }
    }

    /// Shoup multiplication by a public constant and the masked reduction agree with `%` on every input
    /// width the Garner path feeds them, and the division-free Garner matches the signed lift at `1` and `16`
    /// limbs (the extremes of its range), including the single-limb `p_0 / 2` boundary.
    #[test]
    fn shoup_garner_is_division_free_and_matches_the_division_reference() {
        let mut st = 0x5400_9a12_u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        for &p in &primes_30bit(16, 6, &[]) {
            for x in [0, 1, p - 1, p, 2 * p - 1] {
                assert_eq!(ct_reduce_once(x, p), x % p);
            }
            for _ in 0..2_000 {
                let w = next() % p;
                let x = next() >> (next() % 40);
                assert_eq!(ShoupMul::new(w, p).mul(x, p) as u128, (x as u128 * w as u128) % p as u128, "x={x} w={w} p={p}");
            }
            assert_eq!(ShoupMul::new(p - 1, p).mul(u64::MAX, p) as u128, (u64::MAX as u128 * (p - 1) as u128) % p as u128);
        }
        let q1 = primes_30bit(16, 1, &[]);
        let p0 = q1[0];
        let res1 = vec![vec![0, 1, p0 / 2, p0 / 2 + 1, p0 - 1]];
        let got1 = garner_centered_exact(&res1, &q1, 5);
        let want1 = [0i128, 1, (p0 / 2) as i128, -((p0 - p0 / 2 - 1) as i128), -1];
        for (g, &v) in got1.iter().zip(&want1) {
            let m = v.unsigned_abs();
            assert_eq!(*g, BigSigned8::from_sign_mag(v < 0, [m as u64, 0, 0, 0, 0, 0, 0, 0]), "1-limb value {v}");
        }
        let q16 = primes_30bit(16, 16, &[]);
        let vals: Vec<i128> = (0..64).map(|t| ((next() as i128) << 60 | next() as i128) >> (t % 64) ^ -(t & 1)).collect();
        let res16: Vec<Vec<u64>> = q16
            .iter()
            .map(|&p| vals.iter().map(|&v| v.rem_euclid(p as i128) as u64).collect())
            .collect();
        for (g, &v) in garner_centered_exact(&res16, &q16, vals.len()).iter().zip(&vals) {
            let m = v.unsigned_abs();
            assert_eq!(*g, BigSigned8::from_sign_mag(v < 0, [m as u64, (m >> 64) as u64, 0, 0, 0, 0, 0, 0]), "16-limb value {v}");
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

        // 3. Safe path B: constant-time B-spline `NoiseFlooding { stat_sec_bits: 40 }` blocks the leak.
        //    Joint-vector width `W = 2^45` over the 288 exposed coefficients; at 58-bit `scale = p_1 * p_2 * 0.25`
        //    the smudge has `sigma = W / (sqrt(3) scale)` and a hard maximum `2 W / scale`, while encrypting at
        //    `lvl = 4` with 88-bit `scale_lvl4 = p_1 * p_2 * p_3 * 0.25` keeps `max_err < 1e-6`.
        let (log2_w, _) = ct_flood_log2_w(40, rl, client_budget.coeff_err_bound).unwrap();
        assert_eq!(log2_w, 45);
        // Order-4 B-spline of width `W`: standard deviation `W / sqrt(3)`, hard maximum `2 W`.
        let sigma_msg = 2f64.powi(log2_w as i32) / 3f64.sqrt() / scale;
        let safe_flood1 = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &client_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds)
            .expect("40-bit statistical flooding fits Q_3 / 2");
        let safe_flood2 = rescaler
            .decrypt_coeffs_indcpad(&sk, &ct, &client_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds)
            .expect("second flooded decrypt advances BatchCounter");
        assert_ne!(safe_flood1, safe_flood2);
        let max_flood_err = safe_flood1.iter().zip(&m).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(
            max_flood_err > 0.5 * sigma_msg && max_flood_err <= 2.0 * 3f64.sqrt() * sigma_msg,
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

        // 4. A malicious server evaluates a noisy rescaling step (raising true noise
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

// ============================================================================
// Server-Side `EvalMod` Level Refresh (sparse-secret encapsulation)
// ============================================================================
//
// An exhausted `Fast30` ciphertext of the uplift pipeline (`X`-constant packing: every channel holds 9 real values
// `v_w`, each in the conjugate slot pair `(w, w + 9)` of `O_W` and constant along `X`) is refreshed by the server
// alone, with evaluation keys the client published at session setup:
// 1. `SlotToCoeff_W` (`2 -> 1` limbs): the `W`-linear map `sum_r D_r rho^r(ct)` moving `v_w` into coefficient
//    `(w, X^0)` at the gap-rich ingress scale `q_0 / (GAP_FULL_DENOM 2^k)`, so `|Delta v| / q_0 <= 1 / GAP_FULL_DENOM`
//    for `|v| <= 2^k`.
// 2. `KS(sk_dense -> sk_sparse)` modulo `q_0` with a gadget key ([`DenseToSparseKey`]): the ciphertext is now a
//    `1`-limb ingress ciphertext under the sparse key, whose `ModRaise` wrap `I` obeys `deterministic_wrap_bound(h)`.
// 3. The client-ingress uplift unchanged: `ModRaise(q_0 -> Q_L)`, `KS(sk_sparse -> sk_dense)`, `Trace_X`,
//    `CoeffToSlot_W`, and the `CosDoubleAngle` / odd-polynomial `EvalMod` that strips `q_0 I`.
//
// Data that varies along `X` would also need the `X`-direction `CoeffToSlot` / `SlotToCoeff`; this refresh covers
// the packing the uplift block itself produces and consumes.

/// Gadget digits of a balanced base-`2^base_bits` decomposition of centered residues modulo `q0`.
fn gadget_digits(q0: u64, base_bits: u32) -> usize {
    (64 - q0.leading_zeros()).div_ceil(base_bits) as usize + 1
}

/// Balanced base-`2^base_bits` digits of `x` (each in `[-2^{base_bits - 1}, 2^{base_bits - 1})`), least significant
/// first; `false` if `out` has too few digits.
fn balanced_digits(mut x: i64, base_bits: u32, out: &mut [i64]) -> bool {
    let base = 1i64 << base_bits;
    let half = base >> 1;
    for d in out.iter_mut() {
        let mut r = x.rem_euclid(base);
        if r >= half {
            r -= base;
        }
        *d = r;
        x = (x - r) >> base_bits;
    }
    x == 0
}

/// `KS(sk_dense -> sk_sparse)` modulo `q_0` alone: digit `i` is `(b_i, a_i)` with
/// `b_i = -a_i s_sparse + e_i + 2^{base_bits i} s_dense` (evaluation domain modulo `q_0`, `a_i` uniform, `e_i` from
/// `CBD(1)`), the same RLWE shape as the client's `1`-limb ingress, so the ingress floor
/// (`partial_uplift::ingress_meets_pq_floor`) covers it. It carries no special primes on purpose: a sparse-secret
/// key at modulus `q_0 P` would sit far below that floor, which is certified only for `q <= 2^30`. Together with
/// `UpliftServerKeys::encap_ks` (`sk_sparse` under `sk_dense`) it forms the key cycle of sparse-secret encapsulation.
pub struct DenseToSparseKey {
    pub base_bits: u32,
    pub digits: usize,
    pub q0: u64,
    b: Vec<Vec<u64>>,
    a: Vec<Vec<u64>>,
}

impl DenseToSparseKey {
    pub(crate) fn gen(ring: &C127Ring, sk_dense: &SecretKey, sk_sparse: &SecretKey, base_bits: u32, seeds: &SeedSource) -> Result<Self, String> {
        if !(2..=16).contains(&base_bits) {
            return Err(format!("dense-to-sparse gadget base 2^{base_bits} outside 2^2..=2^16"));
        }
        let pr0 = &ring.pr[0];
        let (q0, rl) = (pr0.p, ring.rlen());
        if q0 >= RNS30_LIMIT {
            return Err("dense-to-sparse key needs a 30-bit q_0".into());
        }
        let digits = gadget_digits(q0, base_bits);
        let batch = sk_sparse.next_batch();
        let raw_a = seeds.draw(b"c127-refresh/d2s/seed_a");
        let mut raw_e = seeds.draw(b"c127-refresh/d2s/seed_e");
        let (s_d, s_s) = (&sk_dense.s_eval[0], &sk_sparse.s_eval[0]);
        let ctx = pr0.ctx();
        let (mut b, mut a) = (Vec::with_capacity(digits), Vec::with_capacity(digits));
        for i in 0..digits {
            let mut ha = Ts::new(ds::KEYGEN);
            ha.absorb(&raw_a).absorb(b"c127-refresh/d2s/a").absorb_u64(batch).absorb_u64(i as u64);
            let mut sa = ha.reader();
            let ai: Vec<u64> = (0..rl).map(|_| pr0.from_i64(sa.next_below(q0) as i64)).collect();
            let mut he = Ts::new(ds::NOISE);
            he.absorb(&raw_e).absorb(b"c127-refresh/d2s/e").absorb_u64(batch).absorb_u64(i as u64);
            let mut se = he.reader();
            let mut e = vec![0i64; rl];
            for ch in e.chunks_mut(4) {
                let byte = se.next_byte();
                for (k, v) in ch.iter_mut().enumerate() {
                    *v = ((byte >> (2 * k)) & 1) as i64 - ((byte >> (2 * k + 1)) & 1) as i64;
                }
            }
            let mut ev: Vec<u64> = e.iter().map(|&z| pr0.from_i64(z)).collect();
            ring.fwd_r(0, &mut ev);
            let g = pr0.from_i64(powmod(2, base_bits as u64 * i as u64, q0) as i64);
            let bi: Vec<u64> = (0..rl)
                .map(|t| {
                    let x = ev[t] + ctx.mul(g, s_d[t]);
                    let x = if x >= q0 { x - q0 } else { x };
                    let y = ctx.mul(ai[t], s_s[t]);
                    if x >= y { x - y } else { x + q0 - y }
                })
                .collect();
            zeroize_slice(&mut e, 0i64);
            zeroize_slice(&mut ev, 0u64);
            b.push(bi);
            a.push(ai);
        }
        zeroize_slice(&mut raw_e, 0u8);
        Ok(Self { base_bits, digits, q0, b, a })
    }

    /// Bytes of `(b_i, a_i)` over all digits, bit-packed at `log2 q_0` bits per residue.
    pub fn wire_bytes(&self, ring: &C127Ring) -> usize {
        let bits = 64 - self.q0.leading_zeros() as usize;
        2 * self.digits * (ring.rlen() * bits).div_ceil(8)
    }

    /// Worst-case `|sum_i d_i e_i|_inf` of one key switch (`|d_i|_inf <= 2^{base_bits - 1}`, `|e_i|_inf <= 1`).
    pub fn noise_bound(&self, ring: &C127Ring) -> f64 {
        self.digits as f64 * (1u64 << (self.base_bits - 1)) as f64 * ring.mul_factor()
    }
}

/// Coefficients (in the Gaussian-period basis of `O_W`) of the `SlotToCoeff_W` diagonals `D_r`, scaled by
/// `scale_factor`: `sum_r D_r rho^r(m)` has coefficient `w` equal to `scale_factor (sigma_w(m) + sigma_{w+9}(m)) / 2`
/// for `w < 9` and `0` for `w >= 9`.
///
/// In slot coordinates the target is `sigma_l(out) = sum_{w < 9} phi(l, w) (sigma_w(m) + sigma_{w+9}(m)) / 2` with
/// `phi(l, w) = sigma_l(eta_w) = omega[(w + l) % 18]`, and `sigma_l(D_r rho^r m) = sigma_l(D_r) sigma_{l+r}(m)`, so
/// `sigma_l(D_r) = omega[(l + ((l + r) % 18) % 9) % 18] / 2`. Since `3^9 = -2 (mod 127)` and `2` generates the
/// period subgroup, `sigma_{l+9}` is complex conjugation of `sigma_l`, and every `D_r` has real coefficients.
pub fn slot_to_coeff_w_diagonals(scale_factor: f64) -> [[f64; DEG_W]; DEG_W] {
    let omega = gaussian_period_values();
    let phi_inv = |w: usize, l: usize| -> (f64, f64) {
        let (re, im) = omega[(w + l) % DEG_W];
        ((re - 7.0) / 127.0, -im / 127.0)
    };
    let mut out = [[0.0f64; DEG_W]; DEG_W];
    for r in 0..DEG_W {
        for w in 0..DEG_W {
            let (mut re_acc, mut im_acc) = (0.0, 0.0);
            for l in 0..DEG_W {
                let (pr, pi) = phi_inv(w, l);
                let (dr, di) = omega[(l + ((l + r) % DEG_W) % 9) % DEG_W];
                let (dr, di) = (0.5 * dr * scale_factor, 0.5 * di * scale_factor);
                re_acc += pr * dr - pi * di;
                im_acc += pr * di + pi * dr;
            }
            assert!(im_acc.abs() <= 1e-9 * scale_factor.abs().max(1e-300), "SlotToCoeff_W diagonal {r} is not real");
            out[r][w] = re_acc;
        }
    }
    out
}

impl PartialUpliftServer<'_> {
    /// `SlotToCoeff_W` (`lvl -> lvl - 1`) of an `X`-constant ciphertext whose slot pairs hold `v_w`, `|v| <= msg_bound`:
    /// the result encrypts `coeff_scale v_w / msg_bound` in coefficient `(w, X^0)` (`w < 9`), with bookkeeping
    /// `scale = coeff_scale` and `slot_msg_bound = 1` read as a coefficient-domain message.
    pub fn slot_to_coeff_w(&self, x: &CkksChannelCt, plan: CoeffToSlotWPlan, msg_bound: f64, coeff_scale: f64) -> Result<CkksChannelCt, String> {
        let (diags, d_slot_sum, raw_scale) = self.stc_diagonals(&x.meta(), msg_bound, coeff_scale)?;
        self.w_linear_transform(x, plan, &diags, |m, p, key| self.stc_raw_meta(m, p, key, d_slot_sum, raw_scale))
    }

    /// Bookkeeping of [`Self::slot_to_coeff_w`]'s output, without evaluating it.
    pub fn slot_to_coeff_w_meta(&self, x: &CtMeta, plan: CoeffToSlotWPlan, msg_bound: f64, coeff_scale: f64) -> Result<CtMeta, String> {
        let (_, d_slot_sum, raw_scale) = self.stc_diagonals(x, msg_bound, coeff_scale)?;
        let rot = *plan.rotations().first().ok_or("a CoeffToSlot_W plan has at least one rotation")?;
        let key = self.keys.w_rot_keys.get(&rot).ok_or_else(|| format!("missing W-rotation key {rot}"))?;
        let raw = self.stc_raw_meta(x, plan, key, d_slot_sum, raw_scale);
        self.eng.check_meta_budget(&raw)?;
        Ok(self.eng.rescale_meta(&raw, 1))
    }

    /// The `SlotToCoeff_W` diagonals for an input at `x.scale` (output `coeff_scale` per unit of `v / msg_bound` after the
    /// rescale by `q_top`), `sum_r max_l |sigma_l(D_r)|` of their encodings, and the unrescaled output scale.
    fn stc_diagonals(&self, x: &CtMeta, msg_bound: f64, coeff_scale: f64) -> Result<([[f64; DEG_W]; DEG_W], f64, f64), String> {
        if !(msg_bound > 0.0 && coeff_scale > 0.0) {
            return Err("SlotToCoeff_W needs msg_bound > 0 and coeff_scale > 0".into());
        }
        let lvl = x.level;
        if lvl < 2 {
            return Err(format!("SlotToCoeff_W needs >= 2 limbs, ciphertext has {lvl}"));
        }
        let ring = self.eng.ring;
        let work_scale = self.eng.default_scale();
        let q_top = ring.pr[lvl - 1].p as f64;
        // Output coefficient = work_scale * factor * x.scale * v after the rescale by `q_top`.
        let factor = coeff_scale / (work_scale * x.scale * msg_bound);
        let diags = slot_to_coeff_w_diagonals(factor);
        let omega = gaussian_period_values();
        let d_slot_sum: f64 = (0..DEG_W)
            .map(|r| {
                (0..DEG_W)
                    .map(|l| {
                        let (re, im) = omega[(l + ((l + r) % DEG_W) % 9) % DEG_W];
                        0.5 * re.hypot(im)
                    })
                    .fold(0.0f64, f64::max)
            })
            .sum::<f64>()
            * (factor * work_scale * q_top).abs();
        Ok((diags, d_slot_sum, coeff_scale * q_top))
    }

    /// Bookkeeping of `SlotToCoeff_W` before its rescale, bounded in the canonical embedding as `CoeffToSlot_W` is:
    /// `sigma_l(sum_r D_r rho^r(m + e)) = sum_r sigma_l(D_r) sigma_{l+r}(m + e)`, so the input and baby key-switching
    /// errors grow by `sum_r max_l |sigma_l(D_r)|`; the integer rounding `delta_r` of each encoded `D_r` (`X`-constant,
    /// `|delta_r|_inf <= 1/2`, `|sigma(delta_r)| <= phi_inf / 2`) multiplies the whole input phase; the giant steps add one
    /// key switch and one `ModDown` rounding each. The coefficient error is `phi_inv_inf` times the slot error.
    fn stc_raw_meta(&self, x: &CtMeta, plan: CoeffToSlotWPlan, key: &KsKey, d_slot_sum: f64, raw_scale: f64) -> CtMeta {
        let ring = self.eng.ring;
        let phi_inf = self.eng.enc.phi_inf_norm();
        let ks_slot = switch_slot_error(ring, key, phi_inf, x.s_can_bound, x.level);
        let phase_slot = x.scale * x.slot_msg_bound + x.slot_err_bound;
        let slot_err = d_slot_sum * (x.slot_err_bound + (plan.baby - 1) as f64 * ks_slot)
            + DEG_W as f64 * 0.5 * phi_inf * phase_slot
            + 2.0 * plan.giant as f64 * ks_slot;
        CtMeta {
            scale: raw_scale,
            slot_msg_bound: 1.0,
            slot_err_bound: slot_err,
            err_bound: self.eng.enc.phi_inv_inf_norm() * slot_err,
            ..*x
        }
    }

    /// `KS(sk_dense -> sk_sparse)` of a level-`1` ciphertext by the gadget key, returning per-channel centered
    /// coefficient vectors `(b, a)` modulo `q_0` under `sk_sparse`. Adds at most [`DenseToSparseKey::noise_bound`].
    #[allow(clippy::type_complexity)]
    pub fn key_switch_dense_to_sparse(&self, x: &CkksChannelCt, key: &DenseToSparseKey) -> Result<(Vec<Vec<i64>>, Vec<Vec<i64>>), String> {
        let ring = self.eng.ring;
        let pr0 = &ring.pr[0];
        if x.level() != 1 || key.q0 != pr0.p {
            return Err(format!("dense-to-sparse switch needs a level-1 ciphertext modulo the key's q_0, got level {}", x.level()));
        }
        let (k, rl, q0, ctx) = (x.ct.k, ring.rlen(), pr0.p, pr0.ctx());
        let out: Vec<Option<(Vec<i64>, Vec<i64>)>> = par_map(k, |c| {
            let mut a_c = x.ct.a[0][c * rl..(c + 1) * rl].to_vec();
            ring.inv_r(0, &mut a_c);
            let mut digs = vec![vec![0i64; rl]; key.digits];
            let mut tmp = vec![0i64; key.digits];
            for (t, &v) in a_c.iter().enumerate() {
                if !balanced_digits(pr0.centered(v), key.base_bits, &mut tmp) {
                    return None;
                }
                for (i, &d) in tmp.iter().enumerate() {
                    digs[i][t] = d;
                }
            }
            let mut acc_b = x.ct.b[0][c * rl..(c + 1) * rl].to_vec();
            let mut acc_a = vec![0u64; rl];
            for (i, dig) in digs.iter().enumerate() {
                let mut dv: Vec<u64> = dig.iter().map(|&z| pr0.from_i64(z)).collect();
                ring.fwd_r(0, &mut dv);
                for t in 0..rl {
                    let yb = acc_b[t] + ctx.mul(dv[t], key.b[i][t]);
                    acc_b[t] = if yb >= q0 { yb - q0 } else { yb };
                    let ya = acc_a[t] + ctx.mul(dv[t], key.a[i][t]);
                    acc_a[t] = if ya >= q0 { ya - q0 } else { ya };
                }
            }
            ring.inv_r(0, &mut acc_b);
            ring.inv_r(0, &mut acc_a);
            Some((acc_b.iter().map(|&v| pr0.centered(v)).collect(), acc_a.iter().map(|&v| pr0.centered(v)).collect()))
        });
        let mut bs = Vec::with_capacity(k);
        let mut as_ = Vec::with_capacity(k);
        for o in out {
            let (b, a) = o.ok_or("gadget decomposition needs more digits for q_0")?;
            bs.push(b);
            as_.push(a);
        }
        Ok((bs, as_))
    }

    /// Server-side level refresh of an exhausted `X`-constant ciphertext (`>= 2` limbs, slot pairs holding `v_w` with
    /// `|v| <= msg_bound`, which the caller certifies from the public circuit as the ingress client certifies `|v| <= 1`):
    /// `SlotToCoeff_W` onto the gap-rich ingress scale, `KS(sk_dense -> sk_sparse)` modulo `q_0`, then
    /// `ModRaise -> KS(sk_sparse -> sk_dense) -> Trace_X -> CoeffToSlot_W -> EvalMod` (the `spec` strip at gap
    /// `GAP_FULL_DENOM 2^k`). Returns a ciphertext at `L - 1 - spec.mul_depth()` limbs encrypting the same `v_w`.
    /// No client interaction: the keys were published at session setup.
    ///
    /// `k` is the smallest exponent with `msg_bound <= 2^k` for which the worst-case phase stays inside the strip's
    /// fitted interval at the largest wrap: `msg_bound / 2^k + GAP_FULL_DENOM e_0 / q_0 <= 1`, `e_0` the bookkeeping
    /// bound after `SlotToCoeff_W` plus [`DenseToSparseKey::noise_bound`]. With `2^k` a power of two the strip's final
    /// multiplier `(gap / 2 pi)(2 c^2 - 1)` stays an exact integer.
    pub fn refresh_levels(
        &self,
        x: &CkksChannelCt,
        key: &DenseToSparseKey,
        h_hamming: usize,
        spec: &WrapStripSpec,
        msg_bound: f64,
    ) -> Result<(CkksChannelCt, RefreshStats), String> {
        let ring = self.eng.ring;
        let (n, q0) = (ring.n, ring.pr[0].p);
        if !(msg_bound.is_finite() && msg_bound > 0.0) {
            return Err("refresh needs a finite msg_bound > 0".into());
        }
        if x.level() < 2 {
            return Err(format!("refresh needs >= 2 limbs (1 for SlotToCoeff_W), ciphertext has {}", x.level()));
        }
        let src = if x.level() > 2 {
            let cand = CtMeta { level: 2, ..x.meta() };
            self.eng.check_meta_budget(&cand).map_err(|e| format!("refresh input does not fit Q_2 / 2: {e}"))?;
            self.eng.drop_level_to(x, 2)
        } else {
            x.clone()
        };
        let plan = self.keys.cts_plan;
        let coeff_scale = q0 as f64 / GAP_FULL_DENOM;
        let k_min = msg_bound.log2().ceil().max(0.0) as u32;
        let mut chosen = None;
        for k in k_min..=REFRESH_MAX_GAP_LOG2 {
            let b_v = (1u64 << k) as f64;
            let Ok(m) = self.slot_to_coeff_w_meta(&src.meta(), plan, b_v, coeff_scale) else { continue };
            let e0 = m.err_bound + key.noise_bound(ring);
            let fill = msg_bound / b_v + GAP_FULL_DENOM * e0 / q0 as f64;
            if fill <= 1.0 {
                chosen = Some((k, e0, fill));
                break;
            }
        }
        let (k, e0, fill) = chosen.ok_or_else(|| {
            format!("no gap 2^k (k <= {REFRESH_MAX_GAP_LOG2}) keeps the refresh phase of |v| <= {msg_bound} inside the strip's interval")
        })?;
        let b_v = (1u64 << k) as f64;
        // 1. `SlotToCoeff_W` straight onto level 1 at `q_0 / GAP_FULL_DENOM` per unit of `v / 2^k`.
        let one = self.slot_to_coeff_w(&src, plan, b_v, coeff_scale)?;
        // 2. `KS(sk_dense -> sk_sparse)` modulo `q_0`.
        let (b_c, a_c) = self.key_switch_dense_to_sparse(&one, key)?;
        // 3. The ingress uplift with the refresh's error bound.
        let cur = self.raise_encap_trace_centered(&b_c, &a_c, h_hamming, n, e0)?;
        let x_slot = self.coeff_to_slot_w(&cur, plan, cts_w_diag_scale(n, q0, spec))?;
        let mut out = self.eval_wrap_strip(&x_slot, spec, GAP_FULL_DENOM * b_v)?;
        out.slot_msg_bound *= b_v;
        Ok((out, RefreshStats { gap_log2: k, ingress_err_bound: e0, interval_fill: fill }))
    }
}

/// Largest gap exponent [`PartialUpliftServer::refresh_levels`] tries.
pub const REFRESH_MAX_GAP_LOG2: u32 = 16;

/// What [`PartialUpliftServer::refresh_levels`] chose and certified.
#[derive(Clone, Copy, Debug)]
pub struct RefreshStats {
    /// The gap exponent `k` (strip gap `GAP_FULL_DENOM 2^k`).
    pub gap_log2: u32,
    /// Worst-case coefficient error of the `1`-limb sparse-key ciphertext modulo `q_0`.
    pub ingress_err_bound: f64,
    /// `msg_bound / 2^k + GAP_FULL_DENOM e_0 / q_0`, at most `1`.
    pub interval_fill: f64,
}

#[cfg(test)]
mod refresh_tests {
    use super::*;
    use crate::c127_coeff_gemm::CkksEngine;
    use crate::partial_uplift::OneShotUpliftClient;
    use crate::single_server_fhe::{AccuracyMetrics, GatedFfnWeights, ProfilePolicy, SingleServerEvaluator, SingleServerProfile};

    /// Centered coefficients of `b + a s` on limb `0` for every channel (`[c][w n + i]`).
    fn phase_coeffs(ring: &C127Ring, b: &[u64], a: &[u64], s_eval0: &[u64], k: usize) -> Vec<Vec<i64>> {
        let (rl, pr0) = (ring.rlen(), &ring.pr[0]);
        (0..k)
            .map(|c| {
                let mut v: Vec<u64> = (0..rl)
                    .map(|t| {
                        let y = b[c * rl + t] + pr0.ctx().mul(a[c * rl + t], s_eval0[t]);
                        if y >= pr0.p { y - pr0.p } else { y }
                    })
                    .collect();
                ring.inv_r(0, &mut v);
                v.into_iter().map(|x| pr0.centered(x)).collect()
            })
            .collect()
    }

    fn values(channels: usize, seed: u64) -> Vec<f64> {
        let mut st = seed;
        (0..channels * 9)
            .map(|_| {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (((st >> 33) as i64 % 49) - 24) as f64 / 32.0
            })
            .collect()
    }

    #[test]
    fn balanced_gadget_digits_cover_every_centered_30_bit_residue() {
        let q0 = (1u64 << 30) - 35;
        for base_bits in [2u32, 3, 5, 8, 16] {
            let d = gadget_digits(q0, base_bits);
            let mut out = vec![0i64; d];
            for x in [0i64, 1, -1, (q0 / 2) as i64, -((q0 / 2) as i64), 12345, -987654321] {
                assert!(balanced_digits(x, base_bits, &mut out), "x = {x}, base 2^{base_bits}");
                let half = 1i64 << (base_bits - 1);
                assert!(out.iter().all(|&v| (-half..half).contains(&v)));
                let back = out.iter().rev().fold(0i64, |acc, &v| (acc << base_bits) + v);
                assert_eq!(back, x);
            }
        }
    }

    /// Eight gated FFN layers on one `OneShotEphemeral` request with one server-side refresh and no client message
    /// between ingress and egress: the uplift lands at level `L - 1 - depth`, four layers exhaust it to level `2`
    /// (a fifth is refused), `SlotToCoeff_W` and the dense-to-sparse switch stay within their bookkeeping bounds
    /// (measured with the secret keys), the refresh restores the uplift level with positive `Q / 2` headroom, four
    /// more layers run, and the egress decrypts to the cleartext network.
    #[test]
    fn server_side_evalmod_refresh_restores_levels_for_an_eight_layer_network() {
        // 19 data limbs: 19 -> 18 (CtS) -> 10 (tail-free `P_8 + 4` strip, `K = 6 = deterministic_wrap_bound(10)`)
        // -> 2 (4 GDN) -> refresh -> 10 -> 2 (4 GDN) -> 1 (egress).
        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: 19, l_special: 3, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let (sc, half, n, rl) = (eng.enc.slot_count(), eng.enc.seq_cap(), ring.n, ring.rlen());
        let seeds = SeedSource::FixedForBenchmark(b"c127-evalmod-refresh");
        let h = 10;
        let (client, keys) =
            OneShotUpliftClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, h, 1, &seeds).unwrap();
        let d2s = client.gen_dense_to_sparse_key(5, &seeds).unwrap();
        assert_eq!(d2s.digits, gadget_digits(ring.pr[0].p, 5));
        let server = PartialUpliftServer::new(&eng, &keys);
        let ffn = SingleServerEvaluator::new(&eng, &keys.ckks, 1);
        let spec = WrapStripSpec::for_sparse_h32_hi_prec();
        assert_eq!(spec.max_wrap(), crate::partial_uplift::deterministic_wrap_bound(h));
        let (d_model, d_ff) = (4usize, 8usize);
        let layers: Vec<GatedFfnWeights> = (0..8)
            .map(|l| GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 14, true, format!("refresh-gdn-{l}").as_bytes()))
            .collect();
        let x_vals = values(d_model, 0x0E7A_1D0D);
        let ct1 = client.encrypt_1limb_gap_rich(&x_vals, d_model, GAP_FULL_DENOM, &seeds).unwrap();
        let mut want = vec![0.0f64; d_model * sc];
        for c in 0..d_model {
            for w in 0..9 {
                for t in 0..half {
                    want[c * sc + (2 * w) * half + t] = x_vals[c * 9 + w];
                    want[c * sc + (2 * w + 1) * half + t] = x_vals[c * 9 + w];
                }
            }
        }

        let mut cur = server.uplift_1limb_to_fast30(&ct1, &spec).unwrap();
        let fresh_level = cur.level();
        assert_eq!(fresh_level, ring.l - 1 - spec.mul_depth());
        let mut done = 0usize;
        while cur.level() > 2 {
            cur = ffn.eval_ffn_layer(&cur, &layers[done]).unwrap();
            want = layers[done].forward_clear(&want, sc);
            done += 1;
        }
        assert_eq!((done, cur.level()), (4, 2));
        assert!(ffn.eval_ffn_layer(&cur, &layers[done]).is_err(), "level 2 must refuse a further layer");
        let before = eng.try_decrypt_channels(client.sk_dense_for_tests(), &cur).unwrap();
        let acc_before = AccuracyMetrics::compute(&before, &want);
        // The circuit's public activation bound at the refresh point (here read off the cleartext network).
        let max_v = want.iter().fold(0.0f64, |m, v| m.max(v.abs()));
        let msg_bound = max_v * 1.05;

        // `SlotToCoeff_W` alone: coefficient `(w, X^0)` holds `(q_0 / gap) v_w / 2^k`, every other coefficient only
        // noise, all within the bookkeeping's `err_bound`.
        let q0 = ring.pr[0].p;
        let b_v = 1.0;
        let one = server.slot_to_coeff_w(&cur, keys.cts_plan, b_v, q0 as f64 / GAP_FULL_DENOM).unwrap();
        assert_eq!(one.level(), 1);
        assert_eq!(one.meta(), server.slot_to_coeff_w_meta(&cur.meta(), keys.cts_plan, b_v, q0 as f64 / GAP_FULL_DENOM).unwrap());
        let coeffs = phase_coeffs(&ring, &one.ct.b[0], &one.ct.a[0], &client.sk_dense_for_tests().s_eval[0], d_model);
        let mut stc_err = 0.0f64;
        for (c, cv) in coeffs.iter().enumerate() {
            for (idx, &z) in cv.iter().enumerate() {
                let (w, i) = (idx / n, idx % n);
                // The slot value of `v_w` is the same in every `X`-slot and both slots of its pair.
                let v = if i == 0 && w < 9 { before[c * sc + (2 * w) * half] } else { 0.0 };
                stc_err = stc_err.max((z as f64 - one.scale * v / b_v).abs());
            }
        }
        assert!(stc_err <= one.err_bound, "SlotToCoeff_W error {stc_err:.3e} exceeds its bound {:.3e}", one.err_bound);

        // `KS(sk_dense -> sk_sparse)` modulo `q_0`: the same phase under the sparse key, within `noise_bound`.
        let (b_c, a_c) = server.key_switch_dense_to_sparse(&one, &d2s).unwrap();
        let to_eval = |v: &[i64]| -> Vec<u64> {
            let mut e: Vec<u64> = v.iter().map(|&z| ring.pr[0].from_i64(z)).collect();
            ring.fwd_r(0, &mut e);
            e
        };
        let flat = |vs: &[Vec<i64>]| -> Vec<u64> { vs.iter().flat_map(|v| to_eval(v)).collect() };
        let sparse = phase_coeffs(&ring, &flat(&b_c), &flat(&a_c), &client.sk_sparse_for_tests().s_eval[0], d_model);
        let ks_err = (0..d_model).flat_map(|c| (0..rl).map(move |t| (c, t))).fold(0.0f64, |m, (c, t)| m.max((sparse[c][t] - coeffs[c][t]).abs() as f64));
        assert!(ks_err <= d2s.noise_bound(&ring), "dense-to-sparse switch error {ks_err} exceeds {}", d2s.noise_bound(&ring));

        eprintln!(
            "refresh pre-switch: |v| <= {max_v:.3}, SlotToCoeff err {stc_err:.3e} / bound {:.3e} (slot bound {:.3e}, input slot err {:.3e} at scale {:.3e}), \
             KS err {ks_err} / bound {:.0}, q_0 / gap = {:.3e}",
            one.err_bound,
            one.slot_err_bound,
            cur.slot_err_bound,
            cur.scale,
            d2s.noise_bound(&ring),
            q0 as f64 / GAP_FULL_DENOM
        );
        // The refresh, end to end.
        let (refreshed, stats) = server.refresh_levels(&cur, &d2s, h, &spec, msg_bound).unwrap();
        assert!(stats.interval_fill <= 1.0);
        let k_log2 = stats.gap_log2;
        let b_v = (1u64 << k_log2) as f64;
        assert_eq!(refreshed.level(), fresh_level, "refresh must restore the uplift level");
        let headroom = eng.check_modulus_budget(&refreshed).unwrap();
        assert!(headroom > 0.0, "refreshed ciphertext has no Q / 2 headroom");
        let after = eng.try_decrypt_channels(client.sk_dense_for_tests(), &refreshed).unwrap();
        let acc_after = AccuracyMetrics::compute(&after, &want);
        assert!(acc_after.cosine_similarity > 0.995, "refresh cos = {:.6} (before {:.6})", acc_after.cosine_similarity, acc_before.cosine_similarity);
        assert!(
            acc_after.max_abs_err <= acc_before.max_abs_err + 0.05 * b_v,
            "refresh max_err {:.3e} (before {:.3e}, bound 2^{k_log2})",
            acc_after.max_abs_err,
            acc_before.max_abs_err
        );

        cur = refreshed;
        while done < layers.len() && cur.level() > 2 {
            cur = ffn.eval_ffn_layer(&cur, &layers[done]).unwrap();
            want = layers[done].forward_clear(&want, sc);
            done += 1;
        }
        assert_eq!(done, 8, "the refresh must carry the network past its 4-layer budget");
        let egress = server.mod_switch_egress_to_1limb(&cur).unwrap();
        let got = client.decrypt_once_egress(&egress, d_model, egress.level(), egress.scale).unwrap();
        let acc = AccuracyMetrics::compute(&got, &want);
        eprintln!(
            "refresh: {stats:?}, SlotToCoeff err {stc_err:.3e} / bound {:.3e}, KS err {ks_err} / bound {:.0}, \
             headroom {headroom:.1} bits, cos before / after / final = {:.6} / {:.6} / {:.6}, final max_err {:.3e}",
            one.err_bound,
            d2s.noise_bound(&ring),
            acc_before.cosine_similarity,
            acc_after.cosine_similarity,
            acc.cosine_similarity,
            acc.max_abs_err
        );
        assert!(acc.cosine_similarity > 0.99, "8-layer refreshed network cos = {:.6}, max_err = {:.3e}", acc.cosine_similarity, acc.max_abs_err);
    }
}
