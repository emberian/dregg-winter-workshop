//! Exact share conversions between `Fp61` and power-of-two rings (rotating dealer, 1 passive corruption).
//!
//! [`fp61_to_z128_3pc`] turns 3-of-3 `Fp61` shares of a signed `v` (`|v| < 2^val_bits`, `val_bits <= 58`)
//! into 2-of-2 shares of `v` mod `2^128` with no statistical slack at all:
//! the dealer deals a uniform `Fp61` pad `u`, written as `u = r_lo + bit * (H + 1)` with `H = (p61 - 1) / 2`,
//! `r_lo in [0, H]`, `bit in {0, 1}`. Evaluator `a` alone opens `z = v + 2^val_bits + u mod p61`, which is
//! exactly uniform. Because `S = v + 2^val_bits` lies in `[0, H)`, the integer `S` equals
//! `z - r_lo + bit * k(z)` with `k(z) = -(H + 1)` if `z >= H` else `H`, so shares of `r_lo` and `bit`
//! mod `2^128` give shares of `S` mod `2^128` by linearity. Evaluator `b` learns the single bit `z >= H`,
//! which is independent of `v` because `z` is uniform.
//!
//! [`Z2kPair::trunc`] is local: for two shares mod `2^m`, `floor(sa / 2^t) + floor(sb / 2^t)` equals
//! `floor(v / 2^t)` or `floor(v / 2^t) - 1` mod `2^(m - t)`.
//!
//! [`z2k_to_int_3pc`] re-shares a small ring value as signed integers with a mask that has
//! [`STAT_SEC_BITS`] bits of statistical slack over the value bound.

use crate::field61::{fp61_add, fp61_sub, P61};
use crate::prg::{DealerPrg, DrawRange};

pub const H61: u64 = (P61 - 1) / 2;
/// Largest `val_bits` for which `v + 2^val_bits < H61` for every `|v| < 2^val_bits`.
pub const MAX_FP61_VAL_BITS: u32 = 58;
/// Statistical slack required of every integer (non-modular) mask in this crate.
pub const STAT_SEC_BITS: u32 = 40;

/// Slack of a uniform integer mask on `[0, 2^mask_bits)` (or a sum of such masks) hiding `|v| < 2^value_bits`:
/// the statistical distance between the masked images of any two admissible values is `< 2^-(slack)`.
pub const fn statistical_slack_bits(value_bits: u32, mask_bits: u32) -> i64 {
    mask_bits as i64 - value_bits as i64 - 1
}

/// Mask width used by [`z2k_to_int_3pc`] for values `|v| < 2^out_bits`.
pub const fn z2k_int_mask_bits(out_bits: u32) -> u32 {
    out_bits + 1 + STAT_SEC_BITS
}

/// 2-of-2 shares mod `2^bits` held by evaluators `a` and `b`; the dealer `d` holds `0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Z2kPair {
    pub d: usize,
    pub a: usize,
    pub b: usize,
    pub sa: u128,
    pub sb: u128,
    pub bits: u32,
}

/// Input wires authenticated when the preceding conversion produced their ring shares.
pub struct AuthenticatedRingInput {
    words: [u32; 3],
    tags: [crate::field61::AuthShare3; 3],
}

pub trait SplineInput: Sync {
    fn words(&self) -> [u32; 3];
    fn tags(&self) -> Option<&[crate::field61::AuthShare3; 3]>;
}

impl SplineInput for AuthenticatedRingInput {
    fn words(&self) -> [u32; 3] { self.words }
    fn tags(&self) -> Option<&[crate::field61::AuthShare3; 3]> { Some(&self.tags) }
}

// Direct model inputs enter the protocol for the first time at the spline.
impl SplineInput for [u32; 3] {
    fn words(&self) -> [u32; 3] { *self }
    fn tags(&self) -> Option<&[crate::field61::AuthShare3; 3]> { None }
}

impl Z2kPair {
    #[inline]
    fn mask(bits: u32) -> u128 {
        if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }
    }

    /// Reconstruct `v mod 2^bits` (client-side / tests).
    #[inline]
    pub fn open(&self) -> u128 {
        self.sa.wrapping_add(self.sb) & Self::mask(self.bits)
    }

    #[inline]
    pub fn add_public(self, c: u128) -> Self {
        Self { sa: self.sa.wrapping_add(c) & Self::mask(self.bits), ..self }
    }

    #[inline]
    pub fn scale(self, c: u128) -> Self {
        let m = Self::mask(self.bits);
        Self { sa: self.sa.wrapping_mul(c) & m, sb: self.sb.wrapping_mul(c) & m, ..self }
    }

    /// Local truncation by `t` bits: shares mod `2^(bits - t)` of `floor(v / 2^t) - c`, `c in {0, 1}`.
    #[inline]
    pub fn trunc(self, t: u32) -> Self {
        assert!(t < self.bits);
        Self { sa: self.sa >> t, sb: self.sb >> t, bits: self.bits - t, ..self }
    }

    /// Seal every owner's converted word under the MAC key of the receiving layer.
    pub fn to_authenticated_ring(
        self, bits: u32, mask: u64, ctx: &crate::spdz::SpdzLayerContext,
        draws: &crate::prg::DrawRange, index: u64,
    ) -> AuthenticatedRingInput {
        let words = self.to_ring_3pc(bits, mask);
        let tags = std::array::from_fn(|p| {
            let (pad, rho) = ctx.dealer_auth_random_at(draws, b"dark-nonlin/converted-ring-input", index, p as u32);
            pad.add_public(crate::field61::fp61_sub(words[p] as u64, rho), ctx.alpha_shares())
        });
        AuthenticatedRingInput { words, tags }
    }

    /// Uniform 3-of-3 shares of `v mod 2^ring_bits` (`ring_bits <= 32`), re-randomized with a dealer zero-sharing.
    #[inline]
    pub fn to_ring_3pc(self, ring_bits: u32, zero_mask: u64) -> [u32; 3] {
        assert!(ring_bits <= 32 && ring_bits <= self.bits);
        let m = Self::mask(ring_bits) as u32;
        let (zm0, zm1) = (zero_mask as u32 & m, (zero_mask >> 32) as u32 & m);
        let mut out = [0u32; 3];
        out[self.a] = (self.sa as u32).wrapping_add(zm0) & m;
        out[self.b] = (self.sb as u32).wrapping_add(zm1) & m;
        out[self.d] = 0u32.wrapping_sub(zm0).wrapping_sub(zm1) & m;
        out
    }
}

fn par_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    if n < 4096 || workers < 2 {
        return (0..n).map(f).collect();
    }
    let chunk = n.div_ceil(workers);
    let f = &f;
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..n).step_by(chunk).map(|lo| s.spawn(move || (lo..(lo + chunk).min(n)).map(f).collect::<Vec<T>>())).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}

#[inline]
fn u128_of(lo: u64, hi: u64) -> u128 {
    (lo as u128) | ((hi as u128) << 64)
}

fn fp61_to_z128_one(x: [u64; 3], val_bits: u32, rng: &DrawRange, k: u64) -> Z2kPair {
    let (d, a, b) = ((k % 3) as usize, ((k + 1) % 3) as usize, ((k + 2) % 3) as usize);
    let [u, pd, pa] = rng.fp61::<3>(b"dark-nonlin/conv/fp61-pad", k);
    let w = rng.words::<4>(b"dark-nonlin/conv/z128-masks", k);
    let bit = (u > H61) as u64;
    let r_lo = (u - bit * (H61 + 1)) as u128;
    let (ra, ba) = (u128_of(w[0], w[1]), u128_of(w[2], w[3]));
    let (rb, bb) = (r_lo.wrapping_sub(ra), (bit as u128).wrapping_sub(ba));
    let pb = fp61_sub(u, fp61_add(pd, pa));

    // `d` and `b` send `x_d + pd`, `x_b + pb` to `a` only; `a` adds the public offset `2^val_bits`.
    let z_masked = fp61_add(fp61_add(fp61_add(x[d], pd), fp61_add(x[a], pa)), fp61_add(x[b], pb));
    let z = fp61_add(z_masked, 1u64 << val_bits);
    // `a` tells `b` the bit `z >= H`.
    let kz: u128 = if z >= H61 { (-((H61 as i128) + 1)) as u128 } else { H61 as u128 };
    let off = 1u128 << val_bits;
    let sa = (z as u128).wrapping_sub(ra).wrapping_add(ba.wrapping_mul(kz)).wrapping_sub(off);
    let sb = 0u128.wrapping_sub(rb).wrapping_add(bb.wrapping_mul(kz));
    Z2kPair { d, a, b, sa, sb, bits: 128 }
}

/// Exact conversion of `Fp61` shares of signed `|v| < 2^val_bits` into 2-of-2 shares of `v mod 2^128`.
pub fn fp61_to_z128_3pc(xs: &[[u64; 3]], val_bits: u32, prg: &DealerPrg) -> Vec<Z2kPair> {
    assert!(val_bits <= MAX_FP61_VAL_BITS, "val_bits {val_bits} > {MAX_FP61_VAL_BITS}: unwrap would not be exact");
    if xs.is_empty() {
        return Vec::new();
    }
    let rng = prg.reserve(xs.len() as u64);
    par_collect(xs.len(), |i| fp61_to_z128_one(xs[i], val_bits, &rng, i as u64))
}

/// Re-share ring values `|v| < 2^out_bits` as signed integers `[i128; 3]`, statistically masked.
/// `b` holds `-R`, `a` holds the opening `v + R` (b sends `sb + R_b mod 2^bits` to `a` only), and
/// a dealer zero-sharing gives `d` a share.
pub fn z2k_to_int_3pc(xs: &[Z2kPair], out_bits: u32, prg: &DealerPrg) -> Vec<[i128; 3]> {
    let mask_bits = z2k_int_mask_bits(out_bits);
    assert!(statistical_slack_bits(out_bits, mask_bits) >= STAT_SEC_BITS as i64);
    assert!(mask_bits <= 124, "integer mask {mask_bits} bits exceeds i128 headroom");
    if xs.is_empty() {
        return Vec::new();
    }
    let rng = prg.reserve(xs.len() as u64);
    let mmask = (1u128 << mask_bits) - 1;
    par_collect(xs.len(), |i| {
        let x = xs[i];
        assert!(x.bits >= mask_bits + 2, "ring of {} bits too small for a {mask_bits}-bit mask", x.bits);
        let ring = Z2kPair::mask(x.bits);
        let w = rng.words::<8>(b"dark-nonlin/conv/int-reshare", i as u64);
        let r_full = u128_of(w[0], w[1]) & mmask;
        let r_a = u128_of(w[2], w[3]) & ring;
        let r_b = r_full.wrapping_sub(r_a) & ring;
        let (zm0, zm1) = ((u128_of(w[4], w[5]) & mmask) as i128, (u128_of(w[6], w[7]) & mmask) as i128);
        let off = 1u128 << out_bits;
        let wv = x.sa.wrapping_add(r_a).wrapping_add(x.sb.wrapping_add(r_b)).wrapping_add(off) & ring;
        let mut out = [0i128; 3];
        out[x.a] = (wv as i128) - (off as i128) + zm0;
        out[x.b] = -(r_full as i128) + zm1;
        out[x.d] = -zm0 - zm1;
        out
    })
}

/// `Fp61 -> Fp61` rescale: shares of `round(v / 2^shift)` (error `<= 1`) for signed `|v| < 2^val_bits`.
pub fn rescale_fp61_3pc(xs: &[[u64; 3]], val_bits: u32, shift: u32, prg: &DealerPrg) -> Vec<[u64; 3]> {
    rescale_fp61_to_i128_3pc(xs, val_bits, shift, prg)
        .into_iter()
        .map(|s| s.map(|v| v.rem_euclid(P61 as i128) as u64))
        .collect()
}

/// `Fp61 -> Z` rescale: signed integer shares of `round(v / 2^shift)` (error `<= 1`) for `|v| < 2^val_bits`,
/// masked with [`STAT_SEC_BITS`] of slack.
pub fn rescale_fp61_to_i128_3pc(xs: &[[u64; 3]], val_bits: u32, shift: u32, prg: &DealerPrg) -> Vec<[i128; 3]> {
    assert!(shift <= val_bits);
    let half = if shift > 0 { 1u128 << (shift - 1) } else { 0 };
    let z: Vec<Z2kPair> = fp61_to_z128_3pc(xs, val_bits, prg).into_iter().map(|p| p.add_public(half).trunc(shift)).collect();
    z2k_to_int_3pc(&z, val_bits - shift + 1, prg)
}

#[cfg(test)]
mod ring_binding_tests {
    use super::*;
    use crate::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext, SplineError};
    use crate::tables::SplineTable4096;

    #[test]
    fn spline_rejects_a_changed_conversion_output() {
        let mut ctx = SpdzLayerContext::new([4; 16]);
        let draw = ctx.prg().reserve(1);
        let z = Z2kPair { d: 0, a: 1, b: 2, sa: 17, sb: 3, bits: 32 };
        let mut input = z.to_authenticated_ring(32, 9, &ctx, &draw, 0);
        input.words[0] ^= 1;
        eval_spline_layer_3pc(&SplineTable4096::silu(), &[input], &mut ctx, &FaultInjection::default()).unwrap();
        assert!(matches!(ctx.verify_layer_batch(b"converted-input"), Err(SplineError::SpdzMacCheckFailed { .. })));
    }
}
