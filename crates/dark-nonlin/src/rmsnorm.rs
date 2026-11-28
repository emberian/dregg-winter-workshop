//! 3-Custodian Verifiable `RMSNorm(x) = gamma * x * rsqrt(mean(x^2) + eps)`.
//! Uses independent domain-separated `TurboSHAKE256` CSPRNG streams (`0` shared PRG blocks,
//! `0` correlated Beaver shares, and `0` floating-point arithmetic on secret shares!) +
//! ONE `rsqrt` `DPF`-shifted Taylor spline + `B61Ext5` SPDZ linear MAC verification.

use crate::field61::{fp61_add, fp61_from_i64, fp61_mul, fp61_sub, P61};
use crate::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext, SplineError};
use crate::tables::SplineTable4096;
use crate::turboshake::{ts256_domain_words, ts256_fp61_vec};

pub const RMS_IN_SCALE_BITS: u32 = 20;

/// Share a plaintext `f64` vector into 3-of-3 signed `Q20` integer shares (`x_0 + x_1 + x_2 == round(x * 2^20)`).
pub fn share_f64_vec_q20(xs: &[f64], seed: &[u8]) -> Vec<[i64; 3]> {
    let scale = (1i64 << RMS_IN_SCALE_BITS) as f64;
    let seed_slice = &seed[..seed.len().min(64)];
    xs.iter()
        .enumerate()
        .map(|(i, &x)| {
            let q = (x * scale).round() as i64;
            let mw = ts256_domain_words::<2>(seed_slice, b"dark-nonlin/rms/share-q20", i as u64);
            let m0 = (mw[0] as i64) >> 24;
            let m1 = (mw[1] as i64) >> 24;
            [m0, m1, q - m0 - m1]
        })
        .collect()
}

/// Evaluate 3-custodian `RMSNorm` on `d`-dimensional shared `Q20` activations, returning 3-of-3 `Fp61` (`Q40`) shares.
/// Zero `f64` operations touch any secret share; public constants (`gamma`, `d`, `eps`, `table`) are pre-quantized to integers.
pub fn eval_rmsnorm_3pc(
    x_q20: &[[i64; 3]],
    gamma: &[f64],
    eps: f64,
    rsqrt_table: &SplineTable4096,
    ctx: &mut SpdzLayerContext,
) -> Result<(Vec<[u64; 3]>, usize), SplineError> {
    let d = x_q20.len();
    assert_eq!(d, gamma.len());

    // Pre-quantize PUBLIC model parameters (`d`, `eps`, `gamma`) to fixed-point integers before touching shares.
    const K_SHIFT: u32 = 56;
    const GAMMA_SHIFT: u32 = 24;
    let coeff_q56 = (((1u128 << K_SHIFT) as f64) * ((1u64 << 32) as f64)
        / ((d as f64) * rsqrt_table.width * ((1u64 << 40) as f64)))
        .round() as i128;
    let offset_u32 = (((eps - rsqrt_table.x_min) / rsqrt_table.width) * ((1u64 << 32) as f64)).round() as i64 as u32;
    let gamma_q24: Vec<i128> = gamma.iter().map(|&g| (g * ((1u64 << GAMMA_SHIFT) as f64)).round() as i128).collect();

    // Step 1: Independent `TurboSHAKE256` correlated square-tuple stream per coordinate (`0` Beaver byte reuse).
    let mut sum_sq_sh = [0i128; 3];
    for (j, xs) in x_q20.iter().enumerate() {
        let sqw = ts256_domain_words::<5>(&ctx.prg_seed, b"dark-nonlin/rms/sq-tuple", j as u64);
        let a0 = (sqw[0] as i64) >> 28;
        let a1 = (sqw[1] as i64) >> 28;
        let a2 = (sqw[2] as i64) >> 28;
        let sq0 = ((sqw[3] as i64) >> 16) as i128;
        let sq1 = ((sqw[4] as i64) >> 16) as i128;
        let a_clear = (a0 + a1 + a2) as i128;
        let sq2 = a_clear * a_clear - sq0 - sq1;
        let e_j = ((xs[0] - a0) + (xs[1] - a1) + (xs[2] - a2)) as i128;
        sum_sq_sh[0] += sq0 + 2 * e_j * (a0 as i128) + e_j * e_j;
        sum_sq_sh[1] += sq1 + 2 * e_j * (a1 as i128);
        sum_sq_sh[2] += sq2 + 2 * e_j * (a2 as i128);
    }

    // Step 2: Pure integer `i128` fixed-point map of `sum_sq_sh` into `Z_{2^32}` shares (`0` `f64` ops on shares!).
    let half_k = 1i128 << (K_SHIFT - 1);
    let r0 = (((sum_sq_sh[0] * coeff_q56 + half_k) >> K_SHIFT) as u32).wrapping_add(offset_u32);
    let r1 = ((sum_sq_sh[1] * coeff_q56 + half_k) >> K_SHIFT) as u32;
    let r2 = ((sum_sq_sh[2] * coeff_q56 + half_k) >> K_SHIFT) as u32;
    let zm = ts256_domain_words::<1>(&ctx.prg_seed, b"dark-nonlin/rms/v-zmask", 0)[0];
    let (zm0, zm1) = (zm as u32, (zm >> 32) as u32);
    let zm2 = 0u32.wrapping_sub(zm0).wrapping_sub(zm1);
    let v_shares = [[r0.wrapping_add(zm0), r1.wrapping_add(zm1), r2.wrapping_add(zm2)]];

    // Step 3: Evaluate ONE 3-custodian DPF-shifted Taylor spline for `rsqrt([v])` (`Q40` in `Fp61`).
    let (inv_rms_vec, _views, key_bytes) = eval_spline_layer_3pc(rsqrt_table, &v_shares, ctx, &FaultInjection::default())?;
    let inv_q20 = rescale_q40_to_q20_3pc(inv_rms_vec[0], &ctx.prg_seed);

    // Step 4: Genuine 3-of-3 Beaver product `[gamma_j * x_j]_Q20 * [inv_rms]_Q20 -> [y_j]_Q40` in `Fp61`.
    let half_g = 1i128 << (GAMMA_SHIFT - 1);
    let mut out = Vec::with_capacity(d);
    for (j, (&xs, &g24)) in x_q20.iter().zip(&gamma_q24).enumerate() {
        let x_fp = [
            fp61_from_i64(((xs[0] as i128 * g24 + half_g) >> GAMMA_SHIFT) as i64),
            fp61_from_i64(((xs[1] as i128 * g24 + half_g) >> GAMMA_SHIFT) as i64),
            fp61_from_i64(((xs[2] as i128 * g24 + half_g) >> GAMMA_SHIFT) as i64),
        ];
        out.push(mul_fp61_3pc_ts256(x_fp, inv_q20, &ctx.prg_seed, b"dark-nonlin/rms/beaver-3pc", j as u64));
    }
    Ok((out, key_bytes))
}

fn rescale_q40_to_q20_3pc(y_q40: [u64; 3], seed: &[u8; 16]) -> [u64; 3] {
    let rw = ts256_domain_words::<1>(seed, b"dark-nonlin/rms/rescale-rmask", 0);
    let fpm = ts256_fp61_vec::<4>(seed, b"dark-nonlin/rms/rescale-fpmasks", 0);
    let r_clear = ((rw[0] & ((1u64 << 52) - 1)) as i64) - (1i64 << 51);
    let r_fp = fp61_from_i64(r_clear);
    let (m0, m1) = (fpm[0], fpm[1]);
    let m2 = fp61_sub(r_fp, fp61_add(m0, m1));
    let hat = fp61_add(fp61_add(fp61_add(y_q40[0], m0), fp61_add(y_q40[1], m1)), fp61_add(y_q40[2], m2));
    let hat_signed = if hat <= P61 / 2 { hat as i64 } else { -((P61 - hat) as i64) };
    let (z0, z1) = (fpm[2], fpm[3]);
    let z2 = fp61_sub(0, fp61_add(z0, z1));
    [fp61_add(fp61_sub(0, fp61_from_i64(r_clear >> 20)), z0), fp61_add(fp61_from_i64(hat_signed >> 20), z1), z2]
}

/// Genuine 3-of-3 `Fp61` Beaver multiplication using 8 independent `TurboSHAKE256` `Fp61` draws
/// (`ba[0..3]`, `bb[0..3]`, `bc0`, `bc1` all independent uniform in `Fp61`, `bc2 = a*b - bc0 - bc1`).
#[inline]
pub fn mul_fp61_3pc_ts256(x: [u64; 3], y: [u64; 3], seed: &[u8], label: &[u8], idx: u64) -> [u64; 3] {
    let bv = ts256_fp61_vec::<8>(seed, label, idx);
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
