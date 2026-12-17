//! 2-tier `Ring71` PCS -> `OuterLab` relation assembly (`fold_rel.rs`).
//!
//! Witness `W_1` layout entering `OuterLab` round 0:
//! - `z` (`gw * n_col` rings): folded leaf row `sum_{i < m_rows} c[i] * leaf_row[i]`
//! - `g_t` (`m_rows * kappa_1 * d_t` rings): balanced base-`2^b_t` digits of `tier1`
//! - `blinders` (`kappa_0` rings): short root blinders
//! - `g_m` (`len_gm` rings): optional balanced base-`2^b_m` digits of blinded bridge masks
//! - `g_v` (`3 * m_rows * d_v` rings): balanced base-`2^b_v` digits of row eval rings `v_{i, s} = <H_s, leaf_row[i]>`
//!
//! All `Ring71` equations (`root = B (g_t || blinders || g_m)`, `u_v = B_v g_v`,
//! `A z - sum c[i] G(g_t[i]) = 0`, `<H_s, z> - sum c[i] G(g_v[i, s]) = 0`, and round 0's `3`
//! merged JL + trace equations `<l_tr[t], W_1> = tr_rings[t]`) are batched into ONE `Ring71`
//! linear form using powers of one uniform `alpha in Ring71 = GF(p61^70)`.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::transcript::WordChannel;

use crate::commit::OuterLab71Commitment;
use crate::outer_lab::ExtraTrace;
use crate::params::{OuterLab71Params, ColumnKind, DECOMP_BITS, LEAF_SCALARS_PER_RING};
use crate::ring71::{DEG71, NTT71_LEN, Ring71Acc, Ring71Coeff, Ring71Ntt, add_mul_deg2_acc, mul_deg2_71};
use crate::jl::JL_COPIES;

/// Optional linear-form claim on the committed blinded bridge mask `m`:
/// proves `sum_{idx < mask_counts} eta_powers[idx] * m[idx] == mask_eval` in `Ext5`
/// (checked via `JL_COPIES = 3` random `Fp61^5` projections merged into round 0's JL trace rings).
#[derive(Clone, Copy, Debug)]
pub struct BridgeMaskClaim<'a> {
    /// Powers `eta^(320 * v + t)` for `0 <= idx < mask_counts` (len == `params.shape.mask_counts`).
    pub eta_powers: &'a [Ext5],
    /// Claimed `sum_{idx} eta_powers[idx] * m[idx]` in `Ext5`.
    pub mask_eval: Ext5,
}

/// Radix weights `2^{11 l}` of the leaf limbs of `kind` (as `Ext5`).
pub fn limb_weights(kind: ColumnKind) -> Vec<Ext5> {
    (0..kind.limb_count())
        .map(|l| Ext5::from_base(Fp::new(1u64 << (DECOMP_BITS as usize * l))))
        .collect()
}

pub fn radix_vec(bits: u32, limbs: usize) -> Vec<Fp> {
    (0..limbs).map(|m| Fp::new(1u64 << (bits as usize * m))).collect()
}

#[inline]
fn dual_theta_weights(scale_ext: Ext5, theta: &[Fp; 5]) -> [Fp; 5] {
    core::array::from_fn(|c| {
        let mut basis = [Fp::ZERO; 5];
        basis[c] = Fp::ONE;
        let prod = scale_ext * Ext5(basis);
        let mut acc = Fp::ZERO;
        for m in 0..5 {
            acc += theta[m] * prod.0[m];
        }
        acc
    })
}

/// Precompute the `5` `Ring71` trace-duals of the `5` `Fp61` coordinate slices of `e_lo`.
/// Only `5` `crt_forward` calls total!
pub fn precompute_e_lo_duals(e_lo: &[Ext5; LEAF_SCALARS_PER_RING]) -> [Ring71Ntt; 5] {
    core::array::from_fn(|c| {
        let w: [Fp; LEAF_SCALARS_PER_RING] = core::array::from_fn(|k| e_lo[k].0[c]);
        Ring71Coeff::coeff_dual_64(&w).to_ntt()
    })
}

/// Build the `3` shared evaluation dual vectors `H_s` (`s in 0..3`, each length `gw * n_col`),
/// such that `Tr(<H_s, row>) == <theta_s, sum_{l, col} limb_w[l] * e_col[col] * <e_lo, coeffs(row[l, col])>>`.
pub fn build_eval_duals(
    e_lo: &[Ext5; LEAF_SCALARS_PER_RING],
    e_col: &[Ext5],
    limb_w: &[Ext5],
    thetas: &[[Fp; 5]; 3],
) -> [Vec<Ring71Ntt>; 3] {
    let elo_duals = precompute_e_lo_duals(e_lo);
    let n_col = e_col.len();
    let l_col = n_col.trailing_zeros();
    let total = limb_w.len() * n_col;
    core::array::from_fn(|s| {
        let theta = &thetas[s];
        par::map_range(total, 16, |j| {
            let scale = limb_w[j >> l_col] * e_col[j & (n_col - 1)];
            let dual = dual_theta_weights(scale, theta);
            let mut acc = [0u128; NTT71_LEN];
            for c in 0..5 {
                let dc = dual[c].value() as u128;
                let ed = &elo_duals[c];
                for slot in 0..NTT71_LEN {
                    acc[slot] += dc * ed.0[slot].value() as u128;
                }
            }
            Ring71Ntt(acc.map(Fp::from_u128))
        })
    })
}

/// Build the extra `Fp61` trace equations merged into round 0's `JL_COPIES = 3` trace rings:
/// 1. `sum_{i < m, s < 3} psi_t^(3i + s) Tr(G_{b_v}(g_v[i, s])) == sum_{i, s} psi_t^(3i + s) <theta_s, U[i]>`
/// 2. If `mask_claim` is present:
///    `sum_{idx < mask_counts} <phi_m_t, eta_powers[idx]> * G_{b_m}(g_m[idx]) == <phi_m_t, mask_eval>`.
pub fn build_round0_extra_traces<T: WordChannel>(
    params: &OuterLab71Params,
    kind: ColumnKind,
    row_evals: &[Ext5],
    thetas: &[[Fp; 5]; 3],
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Vec<ExtraTrace> {
    let s = &params.shape;
    let gw = kind.limb_count();
    let off_z = 0usize;
    let off_gt = off_z + gw * s.n_col;
    let off_gm = off_gt + s.len_gt() + s.kappa_0;
    let off_gv = off_gm + s.len_gm();

    let mut out = Vec::with_capacity(2);

    // 1. Trace check on `g_v`: `Tr(G(g_v[i, s])) == <theta_s, U[i]>` for all `i < m, s < 3`.
    let psis: [Fp; JL_COPIES] = core::array::from_fn(|_| tr.challenge::<Fp>());
    let radix_v = radix_vec(s.b_v, s.d_v);
    let fp70 = Fp::new(70);
    let mut weights_v: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; s.len_gv() * DEG71]);
    let mut targets_v = [Fp::ZERO; JL_COPIES];

    for t in 0..JL_COPIES {
        let psi = psis[t];
        let mut pw = Fp::ONE;
        for (i, u_i) in row_evals.iter().enumerate() {
            for si in 0..3 {
                let mut dot = Fp::ZERO;
                for m in 0..5 {
                    dot += thetas[si][m] * u_i.0[m];
                }
                targets_v[t] += pw * dot;
                let ring_base = (i * 3 + si) * s.d_v;
                for d in 0..s.d_v {
                    let scale = pw * radix_v[d];
                    let neg_scale = -scale;
                    let base = (ring_base + d) * DEG71;
                    weights_v[t][base] = scale * fp70;
                    for k in 1..DEG71 {
                        weights_v[t][base + k] = neg_scale;
                    }
                }
                pw *= psi;
            }
        }
    }
    out.push(ExtraTrace { offset_rings: off_gv, weights: weights_v, targets: targets_v });

    // 2. Optional blinded bridge mask check on `g_m`:
    //    `sum_{idx} <phi_m_t, eta_powers[idx]> * G(g_m[idx]) == <phi_m_t, mask_eval>`.
    if let Some(mc) = mask_claim {
        assert_eq!(mc.eta_powers.len(), s.mask_counts);
        let phis: [[Fp; 5]; JL_COPIES] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge::<Fp>()));
        let radix_m = radix_vec(s.b_m, s.d_m);
        let mut weights_m: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; s.len_gm() * DEG71]);
        let mut targets_m = [Fp::ZERO; JL_COPIES];
        for t in 0..JL_COPIES {
            let phi = &phis[t];
            let mut tgt = Fp::ZERO;
            for m in 0..5 {
                tgt += phi[m] * mc.mask_eval.0[m];
            }
            targets_m[t] = tgt;
            for (idx, eta_p) in mc.eta_powers.iter().enumerate() {
                let mut w_fp = Fp::ZERO;
                for m in 0..5 {
                    w_fp += phi[m] * eta_p.0[m];
                }
                let q = idx / DEG71;
                let k = idx % DEG71;
                for d in 0..s.d_m {
                    weights_m[t][(q * s.d_m + d) * DEG71 + k] = w_fp * radix_m[d];
                }
            }
        }
        out.push(ExtraTrace { offset_rings: off_gm, weights: weights_m, targets: targets_m });
    }

    out
}

/// Public data of the 2-tier `Ring71` PCS relation batched into `OuterLab` round 0.
pub struct OuterLab71FoldPublic<'a> {
    pub params: &'a OuterLab71Params,
    pub kind: ColumnKind,
    pub root: &'a OuterLab71Commitment,
    pub u_v: &'a [Ring71Coeff],
    pub c_rows: &'a [Ring71Ntt],
    pub h_duals: &'a [Vec<Ring71Ntt>; 3],
}

impl OuterLab71FoldPublic<'_> {
    /// Batch ALL PCS constraints (via powers of `alpha in GF(p61^70)`) plus round 0's `3` merged
    /// JL/trace equations (via independent degree-2 challenges `gammas[0..3]` in `S_3`, `|S_3| = p61^3
    /// ~ 2^182.97`) into ONE `Ring71` linear form `(lane, rhs)` over `W_1` (padded to `padded_len`).
    ///
    /// Multiplying the `3` JL duals by `gammas[0..3]` in coefficient domain and adding directly to
    /// the reduced PCS accumulator eliminates `3 * padded_len` forward CRT transforms!
    pub fn aggregated_lane(
        &self,
        alpha: &Ring71Ntt,
        gammas: &[[Fp; 3]; JL_COPIES],
        ws: &[Vec<Fp>; JL_COPIES],
        tr_rings: &[Ring71Coeff; JL_COPIES],
        padded_len: usize,
    ) -> (Vec<Ring71Ntt>, Ring71Coeff) {
        self.aggregated_lane_inner(alpha, gammas, ws, tr_rings, padded_len, None)
    }

    pub(crate) fn aggregated_lane_inner(
        &self,
        alpha: &Ring71Ntt,
        gammas: &[[Fp; 3]; JL_COPIES],
        ws: &[Vec<Fp>; JL_COPIES],
        tr_rings: &[Ring71Coeff; JL_COPIES],
        padded_len: usize,
        pending: Option<&mut crate::verifier::setup::Trace>,
    ) -> (Vec<Ring71Ntt>, Ring71Coeff) {
        let defer = pending.is_some();
        let p = self.params;
        let s = &p.shape;
        let gw = self.kind.limb_count();
        let len_z = gw * s.n_col;
        let len_gt = s.len_gt();
        let len_root = s.len_root_witness();
        let w1_len = s.w1_len(self.kind);
        debug_assert_eq!(len_z + len_root + s.len_gv(), w1_len);
        debug_assert!(padded_len >= w1_len);

        let mut cur = *alpha;
        let mut next_w = || {
            let w = cur;
            cur = cur.mul(alpha).reduce().to_ntt();
            w
        };
        let mut rhs_acc = Ring71Acc::ZERO;

        let w_root: Vec<Ring71Ntt> = (0..s.kappa_0)
            .map(|r| {
                let w = next_w();
                rhs_acc.add_assign(&w.mul(&self.root.0[r].to_ntt()));
                w
            })
            .collect();
        let w_uv: Vec<Ring71Ntt> = (0..s.kappa_v)
            .map(|r| {
                let w = next_w();
                rhs_acc.add_assign(&w.mul(&self.u_v[r].to_ntt()));
                w
            })
            .collect();
        let w_a: Vec<Ring71Ntt> = (0..s.kappa_1).map(|_| next_w()).collect();
        let w_h: [Ring71Ntt; 3] = core::array::from_fn(|_| next_w());

        let mut rhs = rhs_acc.reduce();
        for t in 0..JL_COPIES {
            rhs = rhs.add(&mul_deg2_71(&tr_rings[t], &gammas[t]));
        }

        let radix_t = radix_vec(s.b_t, s.d_t);
        let radix_v = radix_vec(s.b_v, s.d_v);

        let neg_cw_a: Vec<Ring71Ntt> = (0..s.m_rows)
            .flat_map(|i| {
                let ci = self.c_rows[i];
                let wa = &w_a;
                (0..s.kappa_1).map(move |r| Ring71Ntt::ZERO.sub(&ci.mul(&wa[r]).reduce().to_ntt()))
            })
            .collect();

        let neg_cw_h: Vec<Ring71Ntt> = (0..s.m_rows)
            .flat_map(|i| {
                let ci = self.c_rows[i];
                let wh = &w_h;
                (0..3).map(move |si| Ring71Ntt::ZERO.sub(&ci.mul(&wh[si]).reduce().to_ntt()))
            })
            .collect();

        let lane: Vec<Ring71Ntt> = par::map_range(padded_len, 8, |idx| {
            let mut tr_acc = [0u128; DEG71];
            for t in 0..JL_COPIES {
                let chunk: &[Fp; DEG71] = ws[t][idx * DEG71..(idx + 1) * DEG71].try_into().unwrap();
                let c = Ring71Coeff::coeff_dual(chunk);
                add_mul_deg2_acc(&mut tr_acc, &c, &gammas[t]);
            }

            if idx >= w1_len {
                return Ring71Coeff(tr_acc.map(Fp::from_u128)).to_ntt();
            }

            let mut acc = [0u128; NTT71_LEN];
            let mut out = Ring71Acc::ZERO;
            let mut cnt = 0usize;
            let mut add_prod = |a: &Ring71Ntt, b: &Ring71Ntt| {
                for slot in 0..NTT71_LEN {
                    acc[slot] += a.0[slot].value() as u128 * b.0[slot].value() as u128;
                }
                cnt += 1;
                if cnt % 32 == 0 {
                    for slot in 0..NTT71_LEN {
                        out.0[slot] += Fp::from_u128(acc[slot]);
                        acc[slot] = 0;
                    }
                }
            };

            if idx < len_z {
                if !defer {
                    for r in 0..s.kappa_1 {
                        add_prod(&p.a_ntt[r][idx], &w_a[r]);
                    }
                }
                for si in 0..3 {
                    add_prod(&self.h_duals[si][idx], &w_h[si]);
                }
            } else if idx < len_z + len_root {
                let col = idx - len_z;
                if !defer {
                    for r in 0..s.kappa_0 {
                        add_prod(&p.b_ntt[r][col], &w_root[r]);
                    }
                }
                if col < len_gt {
                    let ring_idx = col / s.d_t;
                    let d = col % s.d_t;
                    let scaled = neg_cw_a[ring_idx].scale_fp(radix_t[d]);
                    out.add_assign(&Ring71Acc(scaled.0));
                }
            } else {
                let col = idx - (len_z + len_root);
                if !defer {
                    for r in 0..s.kappa_v {
                        add_prod(&p.bv_ntt[r][col], &w_uv[r]);
                    }
                }
                let ring_idx = col / s.d_v;
                let d = col % s.d_v;
                let scaled = neg_cw_h[ring_idx].scale_fp(radix_v[d]);
                out.add_assign(&Ring71Acc(scaled.0));
            }

            for slot in 0..NTT71_LEN {
                out.0[slot] += Fp::from_u128(acc[slot]);
            }
            let mut coeff = out.reduce();
            for k in 0..DEG71 {
                coeff.0[k] += Fp::from_u128(tr_acc[k]);
            }
            coeff.to_ntt()
        });

        if let Some(trace) = pending {
            trace.initial = [w_a, w_root, w_uv];
        }
        (lane, rhs)
    }
}
