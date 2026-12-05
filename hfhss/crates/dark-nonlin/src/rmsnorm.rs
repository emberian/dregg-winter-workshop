//! 3-Custodian `RMSNorm(x) = gamma * x * rsqrt(mean(x^2) + eps)`.
//!
//! 1. Squares: uniform `Fp61` square tuples `([a], [a^2])`; the opening `e_j = x_j - a_j` is uniform in `Fp61`,
//!    and `[x_j^2] = [a^2] + 2 e_j [a] + e_j^2`. Summing gives `[S]`, `S = sum_j x_j^2` in `Q40`.
//! 2. `[S]` is converted exactly to 2-of-2 shares mod `2^128` ([`crate::convert::fp61_to_z128_3pc`]), scaled
//!    by the public `C = round(2^96 * 2^32 / (d * width * 2^40))`, and truncated locally by 96 bits, which
//!    yields shares mod `2^32` of the spline input (within 1 ulp), re-randomized to uniform 3-of-3 shares.
//!    Range: `S < 2^RMS_SUM_SQ_BITS = 2^58 < (p61 - 1) / 2`, checked by the input owner in [`share_f64_vec_q20`];
//!    the whole rsqrt table domain must fit (`d * (x_min + width) * 2^40 < 2^58`), checked here.
//! 3. One rsqrt DPF spline (`Q40`), rescaled exactly to `Q20` in `Fp61`.
//! 4. `[gamma_j x_j]_Q20 * [inv_rms]_Q20 -> [y_j]_Q40` by 3-of-3 `Fp61` Beaver products.
//!
//! Every correlated draw comes from fresh counters on the context's dealer PRG.

use crate::convert::{fp61_to_z128_3pc, rescale_fp61_3pc, statistical_slack_bits, MAX_FP61_VAL_BITS, STAT_SEC_BITS};
use crate::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use crate::prg::DrawRange;
use crate::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext, SplineError};
use crate::tables::SplineTable4096;
use crate::turboshake::{ts256_domain_words, ts256_fp61_vec};

pub const RMS_IN_SCALE_BITS: u32 = 20;
/// The input owner guarantees `sum_j x_j^2 < 2^RMS_SUM_SQ_BITS` (`Q40`).
pub const RMS_SUM_SQ_BITS: u32 = MAX_FP61_VAL_BITS;
/// `|x_j| < 2^29` in `Q20`, implied by the sum-of-squares bound.
pub const SHARE_Q20_VALUE_BITS: u32 = RMS_SUM_SQ_BITS.div_ceil(2);
/// Width of each uniform integer mask in [`share_f64_vec_q20`].
pub const SHARE_Q20_MASK_BITS: u32 = SHARE_Q20_VALUE_BITS + 1 + STAT_SEC_BITS;
const GAMMA_SHIFT: u32 = 24;
const GAMMA_Q24_BITS: u32 = 40;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RmsInputError {
    SumOfSquaresTooLarge { sum_sq_q40: u128 },
}

/// Input owner: share a plaintext `f64` vector into 3-of-3 signed `Q20` integer shares
/// (`x_0 + x_1 + x_2 == round(x * 2^20)`), each mask uniform on `SHARE_Q20_MASK_BITS` bits.
/// Rejects rows whose `Q40` sum of squares reaches `2^RMS_SUM_SQ_BITS`.
pub fn share_f64_vec_q20(xs: &[f64], seed: &[u8]) -> Result<Vec<[i128; 3]>, RmsInputError> {
    const _: () = assert!(statistical_slack_bits(SHARE_Q20_VALUE_BITS, SHARE_Q20_MASK_BITS) >= STAT_SEC_BITS as i64);
    let scale = (1i64 << RMS_IN_SCALE_BITS) as f64;
    let seed_slice = &seed[..seed.len().min(64)];
    let q: Vec<i64> = xs.iter().map(|&x| (x * scale).round() as i64).collect();
    let sum_sq = q.iter().map(|&v| (v as i128 * v as i128) as u128).fold(0u128, u128::saturating_add);
    if sum_sq >= 1u128 << RMS_SUM_SQ_BITS {
        return Err(RmsInputError::SumOfSquaresTooLarge { sum_sq_q40: sum_sq });
    }
    let half = 1i128 << (SHARE_Q20_MASK_BITS - 1);
    Ok(q.iter()
        .enumerate()
        .map(|(i, &qv)| {
            let mw = ts256_domain_words::<4>(seed_slice, b"dark-nonlin/rms/share-q20", i as u64);
            let m0 = ((((mw[0] as u128) | ((mw[1] as u128) << 64)) >> (128 - SHARE_Q20_MASK_BITS)) as i128) - half;
            let m1 = ((((mw[2] as u128) | ((mw[3] as u128) << 64)) >> (128 - SHARE_Q20_MASK_BITS)) as i128) - half;
            [m0, m1, qv as i128 - m0 - m1]
        })
        .collect())
}

/// Dealer square tuple: uniform `Fp61` shares of `a` and of `a^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SquareTuple {
    pub a: [u64; 3],
    pub a_sq: [u64; 3],
}

#[inline]
pub fn square_tuple_fp61(rng: &DrawRange, k: u64) -> SquareTuple {
    let w = rng.fp61::<5>(b"dark-nonlin/rms/sq-tuple", k);
    let a_clear = fp61_add(fp61_add(w[0], w[1]), w[2]);
    let sq2 = fp61_sub(fp61_mul(a_clear, a_clear), fp61_add(w[3], w[4]));
    SquareTuple { a: [w[0], w[1], w[2]], a_sq: [w[3], w[4], sq2] }
}

/// Public opening `e = x - a` of the square-tuple mask.
#[inline]
pub fn open_square_mask(x: [u64; 3], t: &SquareTuple) -> u64 {
    fp61_add(fp61_add(fp61_sub(x[0], t.a[0]), fp61_sub(x[1], t.a[1])), fp61_sub(x[2], t.a[2]))
}

/// Shares of `x^2` from the tuple and the opening `e`.
#[inline]
pub fn square_from_tuple(t: &SquareTuple, e: u64) -> [u64; 3] {
    let two_e = fp61_add(e, e);
    [
        fp61_add(fp61_add(t.a_sq[0], fp61_mul(two_e, t.a[0])), fp61_mul(e, e)),
        fp61_add(t.a_sq[1], fp61_mul(two_e, t.a[1])),
        fp61_add(t.a_sq[2], fp61_mul(two_e, t.a[2])),
    ]
}

#[derive(Clone, Debug)]
pub struct RmsNormOutput {
    /// 3-of-3 `Fp61` shares of `y_j` in `Q40`.
    pub y_q40: Vec<[u64; 3]>,
    pub dpf_key_bytes: usize,
    /// Public square-tuple openings `e_j = x_j - a_j`.
    pub square_openings: Vec<u64>,
}

/// Evaluate 3-custodian `RMSNorm` on `d`-dimensional shared `Q20` activations.
/// Precondition (checked by the input owner in [`share_f64_vec_q20`]): `sum_j x_j^2 < 2^58` in `Q40`.
pub fn eval_rmsnorm_3pc(
    x_q20: &[[i128; 3]],
    gamma: &[f64],
    eps: f64,
    rsqrt_table: &SplineTable4096,
    ctx: &mut SpdzLayerContext,
) -> Result<RmsNormOutput, SplineError> {
    let d = x_q20.len();
    assert!(d > 0);
    assert_eq!(d, gamma.len());
    let domain_top_q40 = (d as f64) * (rsqrt_table.x_min + rsqrt_table.width) * ((1u64 << 40) as f64);
    assert!(domain_top_q40 < (1u64 << RMS_SUM_SQ_BITS) as f64, "rsqrt table domain exceeds the exact-unwrap range for d = {d}");

    // Public parameters, quantized before touching shares.
    let c_q96 = ((2f64).powi(88) / ((d as f64) * rsqrt_table.width)).round() as u128;
    let offset_u32 = (((eps - rsqrt_table.x_min) / rsqrt_table.width) * ((1u64 << 32) as f64)).round() as i64 as u32;
    let gamma_q24: Vec<i128> = gamma.iter().map(|&g| (g * ((1u64 << GAMMA_SHIFT) as f64)).round() as i128).collect();
    assert!(gamma_q24.iter().all(|g| g.unsigned_abs() < 1u128 << GAMMA_Q24_BITS), "gamma exceeds 2^16");
    let inv_bits = 40 + (0.5 * (1.0 / rsqrt_table.x_min).log2()).ceil().max(0.0) as u32 + 2;
    assert!(inv_bits <= MAX_FP61_VAL_BITS);

    let row = ctx.prg().reserve(d as u64);

    // Step 1: uniform `Fp61` square tuples.
    let mut s_sh = [0u64; 3];
    let mut square_openings = Vec::with_capacity(d);
    for (j, xs) in x_q20.iter().enumerate() {
        let x_fp = xs.map(|v| v.rem_euclid(P61 as i128) as u64);
        let t = square_tuple_fp61(&row, j as u64);
        let e = open_square_mask(x_fp, &t);
        square_openings.push(e);
        let sq = square_from_tuple(&t, e);
        for p in 0..3 {
            s_sh[p] = fp61_add(s_sh[p], sq[p]);
        }
    }

    // Step 2: exact `Fp61 -> Z_2^128`, public scale, local truncation to `Z_2^32`.
    let s_z = fp61_to_z128_3pc(&[s_sh], RMS_SUM_SQ_BITS, ctx.prg())[0];
    let v_z = s_z.scale(c_q96).add_public(1u128 << 95).trunc(96).add_public(offset_u32 as u128);
    let draw = ctx.prg().reserve(1);
    let zm = draw.words::<1>(b"dark-nonlin/rms/v-zmask", 0)[0];
    let v_shares = [v_z.to_authenticated_ring(32, zm, ctx, &draw, 0)];

    // Step 3: rsqrt spline (`Q40`), exact rescale to `Q20`.
    let (inv_rms_vec, _views, key_bytes) = eval_spline_layer_3pc(rsqrt_table, &v_shares, ctx, &FaultInjection::default())?;
    let inv_q20 = rescale_fp61_3pc(&inv_rms_vec, inv_bits, 20, ctx.prg())[0];

    // Step 4: 3-of-3 Beaver products `[gamma_j x_j]_Q20 * [inv_rms]_Q20 -> [y_j]_Q40`.
    let half_g = 1i128 << (GAMMA_SHIFT - 1);
    let mut out = Vec::with_capacity(d);
    for (j, (xs, &g24)) in x_q20.iter().zip(&gamma_q24).enumerate() {
        let x_fp = xs.map(|v| ((v * g24 + half_g) >> GAMMA_SHIFT).rem_euclid(P61 as i128) as u64);
        let bv = row.fp61::<8>(b"dark-nonlin/rms/beaver-3pc", j as u64);
        out.push(mul_fp61_3pc_with_triple(x_fp, inv_q20, &bv));
    }
    Ok(RmsNormOutput { y_q40: out, dpf_key_bytes: key_bytes, square_openings })
}

/// 3-of-3 `Fp61` Beaver multiplication from 8 independent uniform `Fp61` draws
/// (`ba[0..3]`, `bb[0..3]`, `bc0`, `bc1`; `bc2 = a*b - bc0 - bc1`).
#[inline]
pub fn mul_fp61_3pc_with_triple(x: [u64; 3], y: [u64; 3], bv: &[u64; 8]) -> [u64; 3] {
    let ba = [bv[0], bv[1], bv[2]];
    let bb = [bv[3], bv[4], bv[5]];
    let (bc0, bc1) = (bv[6], bv[7]);
    let a_sum = fp61_add(fp61_add(ba[0], ba[1]), ba[2]);
    let b_sum = fp61_add(fp61_add(bb[0], bb[1]), bb[2]);
    let bc2 = fp61_sub(fp61_mul(a_sum, b_sum), fp61_add(bc0, bc1));
    let e = fp61_add(fp61_add(fp61_sub(x[0], ba[0]), fp61_sub(x[1], ba[1])), fp61_sub(x[2], ba[2]));
    let f = fp61_add(fp61_add(fp61_sub(y[0], bb[0]), fp61_sub(y[1], bb[1])), fp61_sub(y[2], bb[2]));
    [
        fp61_add(bc0, fp61_add(fp61_mul(e, bb[0]), fp61_add(fp61_mul(f, ba[0]), fp61_mul(e, f)))),
        fp61_add(bc1, fp61_add(fp61_mul(e, bb[1]), fp61_mul(f, ba[1]))),
        fp61_add(bc2, fp61_add(fp61_mul(e, bb[2]), fp61_mul(f, ba[2]))),
    ]
}

/// [`mul_fp61_3pc_with_triple`] with the triple drawn from `TurboSHAKE256(seed, label, idx)`.
/// The caller owns `(seed, label, idx)` uniqueness.
#[inline]
pub fn mul_fp61_3pc_ts256(x: [u64; 3], y: [u64; 3], seed: &[u8], label: &[u8], idx: u64) -> [u64; 3] {
    mul_fp61_3pc_with_triple(x, y, &ts256_fp61_vec::<8>(seed, label, idx))
}
