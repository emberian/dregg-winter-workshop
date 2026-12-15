//! Sublinear `O(320 * sqrt(N))` public tensor tables and branch-free byte-LUT evaluators.

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::fp::reduce122;
use dsig_field::{Ext5, Fp, WordChannel, par, poly};

use crate::params::{BIN_BITS, LOG_BIN_SLOTS, RingSwitchClaim, RingSwitchParams, WitnessCommitment};

pub type NibbleLut = [[[u64; 5]; 16]; 80];

/// Expand `[1, x, x^2, ..., x^{len-1}]` in `Ext5`.
pub fn powers_ext(x: Ext5, len: usize) -> Vec<Ext5> {
    core::iter::successors(Some(Ext5::ONE), |p| Some(*p * x)).take(len).collect()
}

/// Build 80 L1-resident 4-bit lookup tables (`50 KB` on stack, zero heap/mmap) for 320 `Ext5` weights.
pub fn build_nibble_lut(weights: &[Ext5]) -> NibbleLut {
    assert_eq!(weights.len(), BIN_BITS);
    let mut lut = [[[0u64; 5]; 16]; 80];
    for nib in 0..80 {
        for m in 1usize..16 {
            let lsb = m.trailing_zeros() as usize;
            let prev = lut[nib][m & (m - 1)];
            let w = weights[4 * nib + lsb];
            for l in 0..5 {
                let s = Fp::from_canonical(prev[l]).unwrap() + w.0[l];
                lut[nib][m][l] = s.value();
            }
        }
    }
    lut
}

/// Branch-free L1-resident evaluation of `sum_{s=0..319} weights[s] * bit_s(z)`.
#[inline(always)]
pub fn eval_lut(lut: &NibbleLut, z: BinExt) -> Ext5 {
    let mut total = [0u128; 5];
    for k in 0..5 {
        let mut w = z.0[k].0;
        let base = 16 * k;
        let (mut acc0, mut acc1) = ([0u64; 5], [0u64; 5]);
        for j in 0..8 {
            let e = &lut[base + j][(w & 0xf) as usize];
            for l in 0..5 {
                acc0[l] += e[l];
            }
            w >>= 4;
        }
        for j in 8..16 {
            let e = &lut[base + j][(w & 0xf) as usize];
            for l in 0..5 {
                acc1[l] += e[l];
            }
            w >>= 4;
        }
        for l in 0..5 {
            total[l] += acc0[l] as u128 + acc1[l] as u128;
        }
    }
    Ext5(total.map(|x| Fp::from_canonical(reduce122(x)).unwrap()))
}

#[inline(always)]
const fn step_x_gf64(w: u64) -> u64 {
    (w << 1) ^ ((w >> 63).wrapping_neg() & 0x1b)
}

/// Multiply `z` by `X` in `GF(2^64)[Y]/(Y^5 + Y^2 + 1)` (`X^64 = X^4 + X^3 + X + 1 = 0x1b`).
#[inline(always)]
pub const fn mul_x_binext(z: BinExt) -> BinExt {
    BinExt([
        GF2_64(step_x_gf64(z.0[0].0)),
        GF2_64(step_x_gf64(z.0[1].0)),
        GF2_64(step_x_gf64(z.0[2].0)),
        GF2_64(step_x_gf64(z.0[3].0)),
        GF2_64(step_x_gf64(z.0[4].0)),
    ])
}

/// Multiply `z` by `Y` in `GF(2^64)[Y]/(Y^5 + Y^2 + 1)` (`Y^5 = Y^2 + 1`).
#[inline(always)]
pub const fn mul_y_binext(z: BinExt) -> BinExt {
    let c4 = z.0[4].0;
    BinExt([GF2_64(c4), z.0[0], GF2_64(z.0[1].0 ^ c4), z.0[2], z.0[3]])
}

/// Stage-1 table `A(u) = sum_{t=0..319} eta_t * eq_bin(r_u, u)_t` for `u in 0..2^l1`.
pub fn alpha_combined_table(r_u: &[BinExt], eta: &[Ext5]) -> Vec<Ext5> {
    let alphas = dsig_binfield::poly::eq_table(r_u);
    let lut = build_nibble_lut(eta);
    par::map_range(alphas.len(), 4096, |u| eval_lut(&lut, alphas[u]))
}

/// Verifier's `O(2^l1)` zero-thread streaming evaluation of `A~(pt_u)`.
pub fn eval_alpha_combined_mle(r_u: &[BinExt], eta: &[Ext5], pt_u: &[Ext5]) -> Ext5 {
    let eq_u = poly::eq_table(pt_u);
    let alphas = dsig_binfield::poly::eq_table(r_u);
    let lut = build_nibble_lut(eta);
    eq_u.iter()
        .zip(&alphas)
        .fold(Ext5::ZERO, |acc, (&eu, &au)| acc + eu * eval_lut(&lut, au))
}

/// Stage-2 table `W(t + 512 * v) = sum_{s=0..319} lambda_s * M(beta_v)_{t, s}`.
pub fn beta_lambda_table(r_v: &[BinExt], lambda: &[Ext5]) -> Vec<Ext5> {
    let betas = dsig_binfield::poly::eq_table(r_v);
    let lut = build_nibble_lut(lambda);
    let rows = betas.len();
    let stride = 1usize << LOG_BIN_SLOTS;
    let chunks = par::map_range(rows, 256, |v| {
        let mut row = [Ext5::ZERO; 1 << LOG_BIN_SLOTS];
        let mut yd = betas[v];
        for d in 0..5 {
            let mut cur = yd;
            for b in 0..64 {
                row[64 * d + b] = eval_lut(&lut, cur);
                cur = mul_x_binext(cur);
            }
            yd = mul_y_binext(yd);
        }
        row
    });
    let mut flat = Vec::with_capacity(rows * stride);
    for r in chunks {
        flat.extend_from_slice(&r);
    }
    flat
}

/// Verifier's `O(320 * 2^l2)` streaming evaluation of `W~(pt_t, pt_v)` without materializing `W`.
pub fn eval_beta_lambda_mle(
    r_v: &[BinExt],
    lambda: &[Ext5],
    pt_t: &[Ext5],
    pt_v: &[Ext5],
) -> Ext5 {
    let eq_t = poly::eq_table(pt_t);
    let eq_v = poly::eq_table(pt_v);
    let betas = dsig_binfield::poly::eq_table(r_v);
    let lut = build_nibble_lut(lambda);
    par::fold_range(
        betas.len(),
        2048,
        || Ext5::ZERO,
        |acc, v| {
            let mut row_sum = Ext5::ZERO;
            let mut yd = betas[v];
            for d in 0..5 {
                let mut cur = yd;
                for b in 0..64 {
                    row_sum += eq_t[64 * d + b] * eval_lut(&lut, cur);
                    cur = mul_x_binext(cur);
                }
                yd = mul_y_binext(yd);
            }
            acc + eq_v[v] * row_sum
        },
        |a, b| a + b,
    )
}

/// Rank-1 tensor MLE `P_2~(pt_t, pt_v)` for `P_2(t, v) = 1_{t<320} lambda_t * 1_{v<k2} (2 * 8^v)`.
/// The `v` factor has only `k2` nonzero entries, so it is evaluated in `O(k2 * l2)` with
/// [`poly::eq_at_index`] instead of materializing the `2^l2` table `eq(pt_v, .)`.
pub fn eval_p2_mle(lambda: &[Ext5], k2: usize, pt_t: &[Ext5], pt_v: &[Ext5]) -> Ext5 {
    assert!(k2 <= 1usize << pt_v.len(), "k2 digit rows must fit in 2^l2");
    let eq_t = poly::eq_table(pt_t);
    let st: Ext5 = (0..BIN_BITS).map(|t| eq_t[t] * lambda[t]).sum();
    let (sv, _) = (0..k2).fold((Ext5::ZERO, Fp::TWO), |(acc, p8), v| {
        (acc + poly::eq_at_index(pt_v, v) * p8, p8 * Fp::new(8))
    });
    st * sv
}

/// Product `prod_{c=0..radix-1} (x - c)` over `Ext5`.
#[inline(always)]
pub fn digit_product(x: Ext5, radix: usize) -> Ext5 {
    // Pair roots c and radix-1-c. All factors then share x(x-(radix-1)).
    if !matches!(radix, 2 | 4 | 8) {
        return (0..radix).fold(Ext5::ONE, |acc, c| acc * (x - Fp::new(c as u64)));
    }
    let end = radix - 1;
    let pair = x * (x - Fp::new(end as u64));
    (1..radix / 2).fold(pair, |acc, c| acc * (pair + Fp::new((c * (end - c)) as u64)))
}

/// `n` challenges of `Ext5`.
pub(crate) fn draw_exts<T: WordChannel>(t: &mut T, n: usize) -> Vec<Ext5> {
    (0..n).map(|_| t.challenge::<Ext5>()).collect()
}

/// Bind caller-supplied parameters, commitment, and dual claim into the transcript (Law L0).
pub fn bind_statement<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    claim: &RingSwitchClaim,
    t: &mut T,
) {
    let geom = [
        params.log_n as u64,
        params.l1 as u64,
        params.l2 as u64,
        params.k1 as u64,
        params.top_radix1 as u64,
        params.k2 as u64,
        params.top_radix2 as u64,
        params.aux_cols as u64,
    ];
    t.absorb_words(b"dsig-rs/geom", &geom);
    t.absorb_bytes(b"dsig-rs/b-whir", &params.b_whir.descriptor());
    t.absorb_bytes(b"dsig-rs/aux-whir", &params.aux_whir.descriptor());
    t.absorb_bytes(b"dsig-rs/b-comm", &comm.0.to_bytes());
    t.absorb_field(b"dsig-rs/r-p", &claim.r_p);
    t.absorb_field(b"dsig-rs/v-p", &[claim.v_p]);
    t.absorb_field(b"dsig-rs/r-bin", &claim.r_bin);
    t.absorb_field(b"dsig-rs/v-bin", &[claim.v_bin]);
}
