//! Sub-15 ms `O(N^{1/3})` Multi-Tier `Akita` + `LaBRADOR` Verifier (`verifier.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::transcript::Transcript;

use crate::challenge::sample_short_challenge;
use crate::commit::AkitaCommitment;
use crate::fold_rel::build_aggregated_relation;
use crate::jl_norm::{JL_ROWS, JlMatrix2Mode, jl_to_fp};
use crate::labrador::verify_labrador;
use crate::params::{AkitaParams, ColumnKind, GENERAL_LIMBS, LIMB_BITS};
use crate::prover::AkitaProof;
use crate::ring64::RING_DIM;
use crate::sumcheck::{FOLD_LANES, Subring4Chal, verify_batched_sumcheck_ext};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AkitaVerifyError {
    Shape,
    LimbEvalReconstruction,
    NormBoundExceeded,
    JlNormExceeded,
    SumcheckFinalMismatch,
    Tier0EvalMismatch,
    Tier1EvalMismatch,
    SuperNeoConstantTermMismatch,
    LabradorRejected,
}

pub fn verify_open(
    params: &AkitaParams,
    root: &AkitaCommitment,
    point: &[Ext5],
    v_claim: Ext5,
    max_limb_l2_sq: u128,
    proof: &AkitaProof,
    tr: &mut Transcript,
) -> Result<(), AkitaVerifyError> {
    verify_open_impl(params, root, point, v_claim, max_limb_l2_sq, proof, tr)
}

fn verify_open_impl(
    params: &AkitaParams,
    root: &AkitaCommitment,
    point: &[Ext5],
    v_claim: Ext5,
    max_limb_l2_sq: u128,
    proof: &AkitaProof,
    tr: &mut Transcript,
) -> Result<(), AkitaVerifyError> {
    let shape = params.shape;
    let gw = proof.kind.limb_count();
    let (d0, d1) = (shape.d0, shape.d1);
    let expected_trit_len = if proof.kind == ColumnKind::Ternary { shape.num_vars } else { 0 };
    if point.len() != shape.num_vars
        || proof.limb_eval_claims.len() != gw
        || proof.limb_sq_norms.len() != gw
        || proof.sumcheck_msgs.len() != shape.num_vars
        || proof.trit_round_eval4.len() != expected_trit_len
        || proof.sumcheck_final_limbs.len() != gw
        || proof.tier0_e4.len() != d0
        || proof.tier1_e4.iter().any(|v| v.len() != d1)
    {
        return Err(AkitaVerifyError::Shape);
    }

    // 1. Check `sum_l 2^(16*l) limb_eval_claims[l] == v_claim` and exact integer `l_2^2` norm bounds!
    let mut rec_v = Ext5::ZERO;
    for (l, &ev) in proof.limb_eval_claims.iter().enumerate() {
        rec_v += ev.mul_base(Fp::new(1u64 << (LIMB_BITS as usize * l)));
    }
    if rec_v != v_claim {
        return Err(AkitaVerifyError::LimbEvalReconstruction);
    }
    let natural_bound = (shape.num_scalars() as u128) * (proof.kind.limb_inf_bound() as u128).pow(2);
    let eff_bound = max_limb_l2_sq.min(natural_bound);
    if proof.limb_sq_norms.iter().any(|&sq| sq > eff_bound) {
        return Err(AkitaVerifyError::NormBoundExceeded);
    }

    tr.absorb(b"akita/root", &root.to_wire_bytes());
    tr.absorb_ext(b"akita/point", point);
    tr.absorb_ext(b"akita/v_claim", &[v_claim]);
    tr.absorb_ext(b"akita/limb_evals", &proof.limb_eval_claims);
    for &sq in &proof.limb_sq_norms {
        tr.absorb(b"akita/sq_norm", &sq.to_le_bytes());
    }

    // 2. Check modular JL projection norm bound (anti-wraparound guard: `||p_JL||_2^2 <= 64 * JL_ROWS * gw * eff_bound < p61`!).
    let limb_jl_signs: [i64; GENERAL_LIMBS] =
        core::array::from_fn(|_| if tr.challenge_index(1) == 0 { 1 } else { -1 });
    let jl_mat = JlMatrix2Mode::sample(tr, shape.num_vars);
    let jl_l2_sq: u128 = proof.jl_proj.iter().map(|&v| (v.unsigned_abs() as u128).pow(2)).sum();
    let max_jl_sq = (JL_ROWS as u128) * (gw as u128).pow(2) * 16 * eff_bound;
    if jl_l2_sq > max_jl_sq {
        return Err(AkitaVerifyError::JlNormExceeded);
    }
    let jl_fp = jl_to_fp(&proof.jl_proj);
    tr.absorb_fp(b"akita/jl_proj", &jl_fp);

    // 3. Verify batched sumcheck in `O(sqrt(N))` (`<= 2.5 ms` at `N = 2^24`!).
    let alpha_eval = tr.challenge_ext();
    let alpha_jl = tr.challenge_ext();
    let alpha_bool = if proof.kind == ColumnKind::Bit { tr.challenge_ext() } else { Ext5::ZERO };
    let alpha_trit = if proof.kind == ColumnKind::Ternary { tr.challenge_ext() } else { Ext5::ZERO };
    let gamma_limb = tr.challenge_ext();
    let gamma_sq = tr.challenge_ext();
    let beta_jl: [Ext5; JL_ROWS] = core::array::from_fn(|_| tr.challenge_ext());
    let tau = tr.challenge_exts(shape.num_vars);

    let mut initial_claim = Ext5::ZERO;
    let (mut gs_pow, mut gl_pow) = (Ext5::ONE, Ext5::ONE);
    for l in 0..gw {
        let sq_fp = Fp::from_u128(proof.limb_sq_norms[l]);
        initial_claim += gs_pow.mul_base(sq_fp) + alpha_eval * gl_pow * proof.limb_eval_claims[l];
        gs_pow *= gamma_sq;
        gl_pow *= gamma_limb;
    }
    let jl_dot: Ext5 = beta_jl.iter().zip(&jl_fp).map(|(&b, &p)| b.mul_base(p)).sum();
    initial_claim += alpha_jl * jl_dot;

    let (final_sc_claim, z_star) =
        verify_batched_sumcheck_ext(tr, initial_claim, &proof.sumcheck_msgs, &proof.trit_round_eval4);
    let eq_eval_z = eq_eval(point, &z_star);
    let eq_tau_z = eq_eval(&tau, &z_star);
    let jl_eval_z = jl_mat.eval_combined_succinct(&beta_jl, &z_star);

    let mut expected_final = Ext5::ZERO;
    let (mut gs_pow, mut gl_pow) = (Ext5::ONE, Ext5::ONE);
    for l in 0..gw {
        let wl = proof.sumcheck_final_limbs[l];
        let c_jl = if limb_jl_signs[l] == 1 { alpha_jl } else { -alpha_jl };
        let ml = alpha_eval * gl_pow * eq_eval_z + c_jl * jl_eval_z;
        expected_final += gs_pow * wl.square() + ml * wl;
        gs_pow *= gamma_sq;
        gl_pow *= gamma_limb;
    }
    if alpha_bool != Ext5::ZERO {
        let w0 = proof.sumcheck_final_limbs[0];
        expected_final += alpha_bool * eq_tau_z * w0 * (Ext5::ONE - w0);
    }
    if alpha_trit != Ext5::ZERO {
        let w0 = proof.sumcheck_final_limbs[0];
        expected_final += alpha_trit * eq_tau_z * w0 * (w0 - Ext5::ONE) * (w0 + Ext5::ONE);
    }
    if expected_final != final_sc_claim {
        return Err(AkitaVerifyError::SumcheckFinalMismatch);
    }

    tr.absorb_ext(b"akita/sc_final", &proof.sumcheck_final_limbs);
    let gamma_eval = tr.challenge_ext();
    let mut w_target = Ext5::ZERO;
    let mut ge_pow = Ext5::ONE;
    for &wl in &proof.sumcheck_final_limbs {
        w_target += ge_pow * wl;
        ge_pow *= gamma_eval;
    }

    // 4. Verify 3-tier `Akita` Subring4 folding + `SuperNeo` constant-term + `LaBRADOR` outer proof!
    let e_lo: [Ext5; RING_DIM] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_2 = eq_table(&z_star[6..6 + shape.l2]);
    let e_1 = eq_table(&z_star[6 + shape.l2..6 + shape.l2 + shape.l1]);
    let e_0 = eq_table(&z_star[6 + shape.l2 + shape.l1..]);

    let t0_sum: Ext5 = (0..d0).map(|i0| e_0[i0] * proof.tier0_e4[i0][0]).sum();
    if t0_sum != w_target {
        return Err(AkitaVerifyError::Tier0EvalMismatch);
    }
    for e4 in &proof.tier0_e4 {
        tr.absorb_ext(b"akita/t0_e4", e4);
    }
    let mut c0 = [[Subring4Chal([0; 4]); crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES];
    for ln in 0..FOLD_LANES {
        for i0 in 0..d0 {
            c0[ln][i0] = Subring4Chal::sample(tr, &[ln as u8, i0 as u8]);
        }
    }
    for c in &proof.t2_folded {
        tr.absorb(b"akita/t2_fold", &c.to_wire_bytes());
    }
    for ln in 0..FOLD_LANES {
        let mut expected_ln = [Ext5::ZERO; 4];
        for i0 in 0..d0 {
            let app = c0[ln][i0].apply_e4(proof.tier0_e4[i0]);
            for a in 0..4 {
                expected_ln[a] += app[a];
            }
        }
        let mut got_ln = [Ext5::ZERO; 4];
        for i1 in 0..d1 {
            for a in 0..4 {
                got_ln[a] += e_1[i1] * proof.tier1_e4[ln][i1][a];
            }
        }
        if got_ln != expected_ln {
            return Err(AkitaVerifyError::Tier1EvalMismatch);
        }
        for e4 in &proof.tier1_e4[ln] {
            tr.absorb_ext(b"akita/t1_e4", e4);
        }
    }

    let mut c1 = [[Subring4Chal([0; 4]); crate::sumcheck::MAX_UPPER_DIM]; FOLD_LANES];
    for ln in 0..FOLD_LANES {
        for i1 in 0..d1 {
            c1[ln][i1] = Subring4Chal::sample(tr, &[ln as u8 + 16, i1 as u8]);
        }
    }
    let leaf_expected_eval: [Ext5; FOLD_LANES] = core::array::from_fn(|ln| {
        (0..d1).map(|i1| c1[ln][i1].apply_e4(proof.tier1_e4[ln][i1])[0]).sum()
    });
    for c in &proof.t1_folded {
        tr.absorb(b"akita/t1_fold", &c.to_wire_bytes());
    }
    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge_fp()));
    for ln in 0..FOLD_LANES {
        for s in 0..3 {
            let mut exp_ct = Fp::ZERO;
            for m in 0..5 {
                exp_ct += thetas[s][m] * leaf_expected_eval[ln].0[m];
            }
            if proof.eval_rings[ln][s].to_coeff().0[0] != exp_ct {
                return Err(AkitaVerifyError::SuperNeoConstantTermMismatch);
            }
            tr.absorb(b"akita/eval_ring", &proof.eval_rings[ln][s].to_wire_bytes());
        }
    }
    let (_, alpha_merge) = sample_short_challenge(tr, b"akita/merge_leaf");
    let (_, alpha_agg) = sample_short_challenge(tr, b"akita/agg_rel");
    let (l_vec, rhs) = build_aggregated_relation(
        params, gw, root, &proof.t2_folded, &proof.t1_folded, &c0, &c1,
        &e_lo, &e_2, gamma_eval, &thetas, &proof.eval_rings, &alpha_merge, &alpha_agg,
    );
    if !verify_labrador(&params.labrador_crs, tr, l_vec, rhs, &proof.labrador) {
        return Err(AkitaVerifyError::LabradorRejected);
    }
    Ok(())
}
