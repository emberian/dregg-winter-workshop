//! Fast rank-5 `SuperNeo` + shared-matrix merged-leaf `Akita -> LaBRADOR` assembly (`fold_rel.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;

use crate::commit::AkitaCommitment;
use crate::params::{AkitaParams, GENERAL_LIMBS, LIMB_BITS, SIS_RANK};
use crate::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt};
use crate::sumcheck::{FOLD_LANES, MAX_UPPER_DIM, Subring4Chal};

pub fn precompute_e_lo_conj_ntt(e_lo: &[Ext5; RING_DIM]) -> [Ring64Ntt; 5] {
    core::array::from_fn(|c| {
        let mut cf = [Fp::ZERO; RING_DIM];
        cf[0] = e_lo[0].0[c];
        for k in 1..RING_DIM {
            cf[RING_DIM - k] = -e_lo[k].0[c];
        }
        Ring64Coeff(cf).to_ntt()
    })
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

/// Build the lane-independent `SuperNeo` conjugation polynomial vector `H_s` (`len = gw * d2`).
pub fn build_superneo_shared_poly(
    e_lo: &[Ext5; RING_DIM],
    e_2: &[Ext5],
    gamma_eval: Ext5,
    theta: &[Fp; 5],
    gw: usize,
) -> Vec<Ring64Ntt> {
    let elo_ntt = precompute_e_lo_conj_ntt(e_lo);
    let d2 = e_2.len();
    let mut g_pows = Vec::with_capacity(gw);
    let mut gp = Ext5::ONE;
    for _ in 0..gw {
        g_pows.push(gp);
        gp *= gamma_eval;
    }
    par::map_range(gw * d2, 256, |j| {
        let l = j / d2;
        let i2 = j % d2;
        let dual = dual_theta_weights(g_pows[l] * e_2[i2], theta);
        let mut acc = [0u128; RING_DIM];
        for c in 0..5 {
            let dc = dual[c].value() as u128;
            for s in 0..RING_DIM {
                acc[s] += dc * elo_ntt[c].0[s].value() as u128;
            }
        }
        Ring64Ntt(acc.map(Fp::from_u128))
    })
}

#[inline]
fn add_scaled_limbs(dst: &mut [Ring64Ntt], base_idx: usize, ring: &Ring64Ntt, pow16: &[Fp; GENERAL_LIMBS]) {
    for b in 0..GENERAL_LIMBS {
        let s = pow16[b];
        let target = &mut dst[base_idx + b];
        for slot in 0..RING_DIM {
            target.0[slot] += ring.0[slot] * s;
        }
    }
}

pub fn build_aggregated_relation(
    params: &AkitaParams,
    gw: usize,
    root: &AkitaCommitment,
    t2_folded: &[AkitaCommitment; FOLD_LANES],
    t1_folded: &[AkitaCommitment; FOLD_LANES],
    c0: &[[Subring4Chal; MAX_UPPER_DIM]; FOLD_LANES],
    c1: &[[Subring4Chal; MAX_UPPER_DIM]; FOLD_LANES],
    e_lo: &[Ext5; RING_DIM],
    e_2: &[Ext5],
    gamma_eval: Ext5,
    thetas: &[[Fp; 5]; 3],
    eval_rings: &[[Ring64Ntt; 3]; FOLD_LANES],
    alpha_merge: &Ring64Ntt,
    alpha_agg: &Ring64Ntt,
) -> (Vec<Ring64Ntt>, Ring64Ntt) {
    let (d0, d1, d2) = (params.shape.d0, params.shape.d1, params.shape.d2);
    let len_u2 = GENERAL_LIMBS * SIS_RANK * d0 + SIS_RANK;
    let raw_u1_len = GENERAL_LIMBS * SIS_RANK * d1;
    let len_z1 = FOLD_LANES * raw_u1_len * GENERAL_LIMBS;
    let raw_leaf_len = gw * d2;
    let len_w = raw_leaf_len * GENERAL_LIMBS; // 1 merged leaf vector (`3x` smaller!)!

    let mut l_vec = vec![Ring64Ntt::ZERO; len_u2 + len_z1 + len_w];
    let mut rhs = Ring64Ntt::ZERO;
    let mut cur_weight = Ring64Ntt::ONE;
    let mut next_w = || {
        let w = cur_weight;
        cur_weight = cur_weight.mul(alpha_agg);
        w
    };

    let pow16: [Fp; GENERAL_LIMBS] = core::array::from_fn(|b| Fp::new(1u64 << (LIMB_BITS as usize * b)));
    let c0_ntt: Vec<Vec<Ring64Ntt>> = (0..FOLD_LANES)
        .map(|ln| (0..d0).map(|i0| c0[ln][i0].to_ring_coeff().to_ntt()).collect())
        .collect();
    let c1_ntt: Vec<Vec<Ring64Ntt>> = (0..FOLD_LANES)
        .map(|ln| (0..d1).map(|i1| c1[ln][i1].to_ring_coeff().to_ntt()).collect())
        .collect();

    for r in 0..SIS_RANK {
        let w = next_w();
        rhs = rhs.add(&root.0[r].mul(&w));
        for j in 0..len_u2 {
            l_vec[j] = l_vec[j].add(&params.a0_ntt[r][j].mul(&w));
        }
    }
    for ln in 0..FOLD_LANES {
        for r in 0..SIS_RANK {
            let w = next_w();
            rhs = rhs.add(&t2_folded[ln].0[r].mul(&w));
            for i0 in 0..d0 {
                let wc = w.mul(&c0_ntt[ln][i0]);
                add_scaled_limbs(&mut l_vec, (i0 * SIS_RANK + r) * GENERAL_LIMBS, &wc, &pow16);
            }
        }
    }

    let off_z1 = len_u2;
    for ln in 0..FOLD_LANES {
        let mut z1_base = vec![Ring64Ntt::ZERO; raw_u1_len];
        for r in 0..SIS_RANK {
            let w = next_w();
            rhs = rhs.add(&t2_folded[ln].0[r].mul(&w));
            for j in 0..raw_u1_len {
                z1_base[j] = z1_base[j].add(&params.a1_ntt[r][j].mul(&w));
            }
        }
        for r in 0..SIS_RANK {
            let w = next_w();
            rhs = rhs.add(&t1_folded[ln].0[r].mul(&w));
            for i1 in 0..d1 {
                let wc = w.mul(&c1_ntt[ln][i1]);
                add_scaled_limbs(&mut z1_base, (i1 * SIS_RANK + r) * GENERAL_LIMBS, &wc, &pow16);
            }
        }
        let base_ln = off_z1 + ln * raw_u1_len * GENERAL_LIMBS;
        for (j, br) in z1_base.iter().enumerate() {
            add_scaled_limbs(&mut l_vec, base_ln + j * GENERAL_LIMBS, br, &pow16);
        }
    }

    // Shared-matrix leaf merge: `t1_merged = sum_ln alpha_merge^ln t1_folded[ln]` and `er_merged[s]`!
    let merge_pows = [Ring64Ntt::ONE, *alpha_merge, alpha_merge.mul(alpha_merge)];
    let w_a2: [Ring64Ntt; SIS_RANK] = core::array::from_fn(|r| {
        let w = next_w();
        let mut t1_m = Ring64Ntt::ZERO;
        for ln in 0..FOLD_LANES {
            t1_m = t1_m.add(&t1_folded[ln].0[r].mul(&merge_pows[ln]));
        }
        rhs = rhs.add(&t1_m.mul(&w));
        w
    });
    let w_eval: [Ring64Ntt; 3] = core::array::from_fn(|s| {
        let w = next_w();
        let mut er_m = Ring64Ntt::ZERO;
        for ln in 0..FOLD_LANES {
            er_m = er_m.add(&eval_rings[ln][s].mul(&merge_pows[ln]));
        }
        rhs = rhs.add(&er_m.mul(&w));
        w
    });

    let elo_ntt = precompute_e_lo_conj_ntt(e_lo);
    let elo_w: [[Ring64Ntt; 5]; 3] =
        core::array::from_fn(|s| core::array::from_fn(|c| elo_ntt[c].mul(&w_eval[s])));
    let mut g_pows = Vec::with_capacity(gw);
    let mut gp = Ext5::ONE;
    for _ in 0..gw {
        g_pows.push(gp);
        gp *= gamma_eval;
    }

    let off_w = len_u2 + len_z1;
    // Write `GENERAL_LIMBS`-aligned chunks directly in-place (`0` intermediate `Vec` allocation!):
    let leaf_slice = &mut l_vec[off_w..];
    let workers = par::threads().min(raw_leaf_len.div_ceil(256)).max(1);
    let j_chunk = raw_leaf_len.div_ceil(workers);
    std::thread::scope(|sc| {
        for (w_idx, part) in leaf_slice.chunks_mut(j_chunk * GENERAL_LIMBS).enumerate() {
            let j_base = w_idx * j_chunk;
            let g_pows = &g_pows;
            let elo_w = &elo_w;
            let w_a2 = &w_a2;
            sc.spawn(move || {
                let count = part.len() / GENERAL_LIMBS;
                for local_j in 0..count {
                    let j = j_base + local_j;
                    let l = j / d2;
                    let i2 = j % d2;
                    let scale_ext = g_pows[l] * e_2[i2];
                    let mut acc = [0u128; RING_DIM];
                    for r in 0..SIS_RANK {
                        let a_ring = &params.a2_ntt[r][j];
                        let wr = &w_a2[r];
                        for slot in 0..RING_DIM {
                            acc[slot] += a_ring.0[slot].value() as u128 * wr.0[slot].value() as u128;
                        }
                    }
                    for s in 0..3 {
                        let dual = dual_theta_weights(scale_ext, &thetas[s]);
                        for c in 0..5 {
                            let dc = dual[c].value() as u128;
                            let er = &elo_w[s][c];
                            for slot in 0..RING_DIM {
                                acc[slot] += dc * er.0[slot].value() as u128;
                            }
                        }
                    }
                    let base_ring = Ring64Ntt(acc.map(Fp::from_u128));
                    for b in 0..GENERAL_LIMBS {
                        part[local_j * GENERAL_LIMBS + b] = base_ring.scale_fp(pow16[b]);
                    }
                }
            });
        }
    });
    (l_vec, rhs)
}
