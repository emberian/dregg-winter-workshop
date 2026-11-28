//! Multi-tier `Akita` + `LaBRADOR` PCS Proof & Prover (`prover.rs`).

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval_base};
use dsig_field::transcript::Transcript;

use crate::challenge::sample_short_challenge;
use crate::commit::{AkitaCommitment, AkitaProverState};
use crate::fold_rel::{build_aggregated_relation, build_superneo_shared_poly};
use crate::jl_norm::{JL_ROWS, JlMatrix2Mode, jl_to_fp};
use crate::labrador::{LabradorProof, prove_labrador};
use crate::params::{AkitaParams, COMMIT_WIRE_BYTES, ColumnKind, GENERAL_LIMBS, LIMB_BITS};
use crate::ring64::{
    RING_DIM, RING_WIRE_BYTES, Ring64Ntt, centered_fp, decompose_balanced, dot_ring_ntt,
};
use crate::sumcheck::{
    Deg3RoundMsg, FOLD_LANES, Subring4Chal, eval_e4_ring, prove_batched_sumcheck_ext,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AkitaProof {
    pub kind: ColumnKind,
    pub limb_eval_claims: Vec<Ext5>,
    pub limb_sq_norms: Vec<u128>,
    pub jl_proj: [i64; JL_ROWS],
    pub sumcheck_msgs: Vec<Deg3RoundMsg>,
    /// Present (`len == num_vars`) iff `kind == ColumnKind::Ternary` for degree-4 `eq(tau, x) * w(w-1)(w+1)`.
    pub trit_round_eval4: Vec<Ext5>,
    pub sumcheck_final_limbs: Vec<Ext5>,
    pub tier0_e4: Vec<[Ext5; 4]>,                 // length d0
    pub t2_folded: [AkitaCommitment; FOLD_LANES],
    pub tier1_e4: [Vec<[Ext5; 4]>; FOLD_LANES],   // [3][d1]
    pub t1_folded: [AkitaCommitment; FOLD_LANES],
    pub eval_rings: [[Ring64Ntt; 3]; FOLD_LANES],
    pub labrador: LabradorProof,
}

impl AkitaProof {
    /// Exact serialized wire size in bytes (`< 64 KiB` across `N = 2^16 .. 2^25`!).
    pub fn wire_bytes(&self) -> usize {
        let sc_bytes = self.sumcheck_msgs.len() * 3 * EXT_BYTES
            + self.trit_round_eval4.len() * EXT_BYTES
            + (self.limb_eval_claims.len() + self.sumcheck_final_limbs.len()) * EXT_BYTES;
        let norm_jl_bytes = self.limb_sq_norms.len() * 16 + JL_ROWS * 8;
        let t0_bytes = self.tier0_e4.len() * 4 * EXT_BYTES;
        let t1_bytes: usize = self.tier1_e4.iter().map(|v| v.len() * 4 * EXT_BYTES).sum();
        let commits_bytes = 2 * FOLD_LANES * COMMIT_WIRE_BYTES;
        let eval_ring_bytes = 3 * FOLD_LANES * RING_WIRE_BYTES;
        1 + sc_bytes + norm_jl_bytes + t0_bytes + t1_bytes + commits_bytes + eval_ring_bytes + self.labrador.wire_bytes()
    }
}

pub fn prove_open(
    params: &AkitaParams,
    state: &AkitaProverState,
    point: &[Ext5],
    tr: &mut Transcript,
) -> (Ext5, AkitaProof) {
    let shape = params.shape;
    assert_eq!(point.len(), shape.num_vars);
    let n = shape.num_scalars();
    let gw = state.kind.limb_count();
    let (d0, d1, d2) = (shape.d0, shape.d1, shape.d2);

    tr.absorb(b"akita/root", &state.root.to_wire_bytes());
    tr.absorb_ext(b"akita/point", point);

    // Flatten each limb `l in 0..gw` as both centered `i64` and `Fp`.
    let mut limb_i64 = vec![vec![0i64; n]; gw];
    let mut limb_fp = vec![vec![Fp::ZERO; n]; gw];
    for s in 0..(d0 * d1) {
        for l in 0..gw {
            for i2 in 0..d2 {
                let ring = &state.leaf_limbs[s][l * d2 + i2];
                let base = (s * d2 + i2) * RING_DIM;
                for k in 0..RING_DIM {
                    limb_fp[l][base + k] = ring.0[k];
                    limb_i64[l][base + k] = centered_fp(ring.0[k]);
                }
            }
        }
    }

    let v_claim = mle_eval_base(&state.evals, point);
    let limb_eval_claims: Vec<Ext5> = (0..gw).map(|l| mle_eval_base(&limb_fp[l], point)).collect();
    let limb_sq_norms: Vec<u128> = (0..gw)
        .map(|l| limb_i64[l].iter().map(|&x| (x.unsigned_abs() as u128).pow(2)).sum())
        .collect();

    tr.absorb_ext(b"akita/v_claim", &[v_claim]);
    tr.absorb_ext(b"akita/limb_evals", &limb_eval_claims);
    for &sq in &limb_sq_norms {
        tr.absorb(b"akita/sq_norm", &sq.to_le_bytes());
    }

    // Sample Rademacher `+-1` limb weights for JL, then 2-mode Kronecker `{0, +-1}` JL matrix.
    let limb_jl_signs: [i64; GENERAL_LIMBS] =
        core::array::from_fn(|_| if tr.challenge_index(1) == 0 { 1 } else { -1 });
    let jl_mat = JlMatrix2Mode::sample(tr, shape.num_vars);
    let comb_i64: Vec<i64> = par::map_range(n, 4096, |idx| {
        (0..gw).map(|l| limb_jl_signs[l] * limb_i64[l][idx]).sum()
    });
    let jl_proj = jl_mat.project_centered(&comb_i64);
    tr.absorb_fp(b"akita/jl_proj", &jl_to_fp(&jl_proj));

    // Batching challenges for Phase-1 sumcheck.
    let alpha_eval = tr.challenge_ext();
    let alpha_jl = tr.challenge_ext();
    let alpha_bool = if state.kind == ColumnKind::Bit { tr.challenge_ext() } else { Ext5::ZERO };
    let alpha_trit = if state.kind == ColumnKind::Ternary { tr.challenge_ext() } else { Ext5::ZERO };
    let gamma_limb = tr.challenge_ext();
    let gamma_sq = tr.challenge_ext();
    let beta_jl: [Ext5; JL_ROWS] = core::array::from_fn(|_| tr.challenge_ext());
    let tau = tr.challenge_exts(shape.num_vars);

    let eq_eval = eq_table(point);
    let eq_tau = eq_table(&tau);
    let jl_weights = jl_mat.combined_table(&beta_jl);
    let gamma_sq_pows: Vec<Ext5> = (0..gw)
        .scan(Ext5::ONE, |st, _| { let v = *st; *st *= gamma_sq; Some(v) })
        .collect();
    let gamma_limb_pows: Vec<Ext5> = (0..gw)
        .scan(Ext5::ONE, |st, _| { let v = *st; *st *= gamma_limb; Some(v) })
        .collect();

    let m_weights: Vec<Vec<Ext5>> = (0..gw)
        .map(|l| {
            let c_eval = alpha_eval * gamma_limb_pows[l];
            let c_jl = if limb_jl_signs[l] == 1 { alpha_jl } else { -alpha_jl };
            par::map_range(n, 4096, |i| c_eval * eq_eval[i] + c_jl * jl_weights[i])
        })
        .collect();
    let limbs_ext: Vec<Vec<Ext5>> = (0..gw)
        .map(|l| par::map_range(n, 4096, |i| Ext5::from_base(limb_fp[l][i])))
        .collect();

    let (sumcheck_msgs, trit_round_eval4, z_star, sumcheck_final_limbs) =
        prove_batched_sumcheck_ext(tr, limbs_ext, m_weights, eq_tau, &gamma_sq_pows, alpha_bool, alpha_trit);
    tr.absorb_ext(b"akita/sc_final", &sumcheck_final_limbs);
    let gamma_eval = tr.challenge_ext();

    // Phase 2: 3-tier `Akita` Subring4 folding + `LaBRADOR` `K = 2` outer compression!
    let e_lo_vec = eq_table(&z_star[..6]);
    let e_lo: [Ext5; RING_DIM] = e_lo_vec.try_into().unwrap();
    let e_2 = eq_table(&z_star[6..6 + shape.l2]);
    let e_1 = eq_table(&z_star[6 + shape.l2..6 + shape.l2 + shape.l1]);

    // Precompute `E_4` on every `(i0, i1)` slice (`d0 * d1 <= 256` slices!).
    let slice_e4: Vec<[Ext5; 4]> = (0..(d0 * d1))
        .map(|s| {
            let mut acc = [Ext5::ZERO; 4];
            let mut g_pow = Ext5::ONE;
            for l in 0..gw {
                for i2 in 0..d2 {
                    let r_e4 = eval_e4_ring(&e_lo, &state.leaf_limbs[s][l * d2 + i2]);
                    for a in 0..4 {
                        acc[a] += g_pow * e_2[i2] * r_e4[a];
                    }
                }
                g_pow *= gamma_eval;
            }
            acc
        })
        .collect();

    let tier0_e4: Vec<[Ext5; 4]> = (0..d0)
        .map(|i0| {
            let mut acc = [Ext5::ZERO; 4];
            for i1 in 0..d1 {
                for a in 0..4 {
                    acc[a] += e_1[i1] * slice_e4[i0 * d1 + i1][a];
                }
            }
            acc
        })
        .collect();
    for e4 in &tier0_e4 {
        tr.absorb_ext(b"akita/t0_e4", e4);
    }

    let mut c0 = [[Subring4Chal([0; 4]); crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES];
    for ln in 0..FOLD_LANES {
        for i0 in 0..d0 {
            c0[ln][i0] = Subring4Chal::sample(tr, &[ln as u8, i0 as u8]);
        }
    }

    let t2_folded: [AkitaCommitment; FOLD_LANES] = core::array::from_fn(|ln| {
        let mut acc = [Ring64Ntt::ZERO; crate::params::SIS_RANK];
        for i0 in 0..d0 {
            let cn = c0[ln][i0].to_ring_coeff().to_ntt();
            for r in 0..crate::params::SIS_RANK {
                acc[r] = acc[r].add(&state.tier2[i0][r].mul(&cn));
            }
        }
        AkitaCommitment(acc)
    });
    for c in &t2_folded {
        tr.absorb(b"akita/t2_fold", &c.to_wire_bytes());
    }

    let tier1_e4: [Vec<[Ext5; 4]>; FOLD_LANES] = core::array::from_fn(|ln| {
        (0..d1)
            .map(|i1| {
                let mut acc = [Ext5::ZERO; 4];
                for i0 in 0..d0 {
                    let applied = c0[ln][i0].apply_e4(slice_e4[i0 * d1 + i1]);
                    for a in 0..4 {
                        acc[a] += applied[a];
                    }
                }
                acc
            })
            .collect()
    });
    for ln in 0..FOLD_LANES {
        for e4 in &tier1_e4[ln] {
            tr.absorb_ext(b"akita/t1_e4", e4);
        }
    }

    let mut c1 = [[Subring4Chal([0; 4]); crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES];
    for ln in 0..FOLD_LANES {
        for i1 in 0..d1 {
            c1[ln][i1] = Subring4Chal::sample(tr, &[ln as u8 + 16, i1 as u8]);
        }
    }

    let (t1_folded, eval_rings, labrador) =
        prove_outer_labrador_tail(params, state, &c0, &c1, &t2_folded, &e_lo, &e_2, gamma_eval, tr);

    let proof = AkitaProof {
        kind: state.kind,
        limb_eval_claims,
        limb_sq_norms,
        jl_proj,
        sumcheck_msgs,
        trit_round_eval4,
        sumcheck_final_limbs,
        tier0_e4,
        t2_folded,
        tier1_e4,
        t1_folded,
        eval_rings,
        labrador,
    };
    (v_claim, proof)
}

fn prove_outer_labrador_tail(
    params: &AkitaParams,
    state: &AkitaProverState,
    c0: &[[Subring4Chal; crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES],
    c1: &[[Subring4Chal; crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES],
    t2_folded: &[AkitaCommitment; FOLD_LANES],
    e_lo: &[Ext5; RING_DIM],
    e_2: &[Ext5],
    gamma_eval: Ext5,
    tr: &mut Transcript,
) -> ([AkitaCommitment; FOLD_LANES], [[Ring64Ntt; 3]; FOLD_LANES], LabradorProof) {
    let (d0, d1, d2) = (params.shape.d0, params.shape.d1, params.shape.d2);
    let gw = state.kind.limb_count();
    let c0_ntt: Vec<Vec<Ring64Ntt>> = (0..FOLD_LANES)
        .map(|ln| (0..d0).map(|i0| c0[ln][i0].to_ring_coeff().to_ntt()).collect())
        .collect();
    let c1_ntt: Vec<Vec<Ring64Ntt>> = (0..FOLD_LANES)
        .map(|ln| (0..d1).map(|i1| c1[ln][i1].to_ring_coeff().to_ntt()).collect())
        .collect();

    let mut z1_decomp_all = Vec::new();
    let mut w_leaf_raw_ntt: Vec<Vec<Ring64Ntt>> = Vec::with_capacity(FOLD_LANES);
    let mut t1_folded = [AkitaCommitment::ZERO; FOLD_LANES];
    let raw_leaf_len = gw * d2;

    for ln in 0..FOLD_LANES {
        let raw_u1_len = GENERAL_LIMBS * crate::params::SIS_RANK * d1;
        let mut z1_ntt = vec![Ring64Ntt::ZERO; raw_u1_len];
        for i0 in 0..d0 {
            let cn = &c0_ntt[ln][i0];
            for j in 0..raw_u1_len {
                z1_ntt[j] = z1_ntt[j].add(&state.tier1_decomp[i0][j].to_ntt().mul(cn));
            }
        }
        for r_ntt in &z1_ntt {
            z1_decomp_all.extend(decompose_balanced(&r_ntt.to_coeff(), LIMB_BITS, GENERAL_LIMBS));
        }

        let mut acc_t1 = [Ring64Ntt::ZERO; crate::params::SIS_RANK];
        for i0 in 0..d0 {
            for i1 in 0..d1 {
                let weight = c0_ntt[ln][i0].mul(&c1_ntt[ln][i1]);
                for r in 0..crate::params::SIS_RANK {
                    acc_t1[r] = acc_t1[r].add(&state.tier1[i0 * d1 + i1][r].mul(&weight));
                }
            }
        }
        t1_folded[ln] = AkitaCommitment(acc_t1);

        let w_ntt: Vec<Ring64Ntt> = par::map_range(raw_leaf_len, 128, |j| {
            let mut acc = [0u128; RING_DIM];
            for i0 in 0..d0 {
                for i1 in 0..d1 {
                    let weight = c0_ntt[ln][i0].mul(&c1_ntt[ln][i1]);
                    let s_ntt = state.leaf_limbs[i0 * d1 + i1][j].to_ntt();
                    for slot in 0..RING_DIM {
                        acc[slot] += weight.0[slot].value() as u128 * s_ntt.0[slot].value() as u128;
                    }
                }
            }
            Ring64Ntt(acc.map(Fp::from_u128))
        });
        w_leaf_raw_ntt.push(w_ntt);
    }

    for c in &t1_folded {
        tr.absorb(b"akita/t1_fold", &c.to_wire_bytes());
    }
    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge_fp()));
    let h_polys: [Vec<Ring64Ntt>; 3] =
        core::array::from_fn(|s| build_superneo_shared_poly(e_lo, e_2, gamma_eval, &thetas[s], gw));
    let eval_rings: [[Ring64Ntt; 3]; FOLD_LANES] = core::array::from_fn(|ln| {
        core::array::from_fn(|s| dot_ring_ntt(&h_polys[s], &w_leaf_raw_ntt[ln]))
    });
    for ln in 0..FOLD_LANES {
        for er in &eval_rings[ln] {
            tr.absorb(b"akita/eval_ring", &er.to_wire_bytes());
        }
    }

    let (_, alpha_merge) = sample_short_challenge(tr, b"akita/merge_leaf");
    let merge_pows = [Ring64Ntt::ONE, alpha_merge, alpha_merge.mul(&alpha_merge)];
    let w_leaf_decomp_all: Vec<_> = par::map_range(raw_leaf_len, 128, |j| {
        let mut m = Ring64Ntt::ZERO;
        for ln in 0..FOLD_LANES {
            m = m.add(&w_leaf_raw_ntt[ln][j].mul(&merge_pows[ln]));
        }
        decompose_balanced(&m.to_coeff(), LIMB_BITS, GENERAL_LIMBS)
    })
    .into_iter()
    .flatten()
    .collect();

    let (_, alpha_agg) = sample_short_challenge(tr, b"akita/agg_rel");
    let (l_vec, rhs) = build_aggregated_relation(
        params, gw, &state.root, t2_folded, &t1_folded, c0, c1,
        e_lo, e_2, gamma_eval, &thetas, &eval_rings, &alpha_merge, &alpha_agg,
    );
    let mut full_witness = state.tier2_decomp.clone();
    full_witness.extend(z1_decomp_all);
    full_witness.extend(w_leaf_decomp_all);

    let labrador = prove_labrador(&params.labrador_crs, tr, l_vec, full_witness, rhs);
    (t1_folded, eval_rings, labrador)
}
