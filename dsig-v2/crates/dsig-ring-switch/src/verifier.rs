//! Sublinear `O(320 * sqrt(N))` verifier for HVZK cross-characteristic ring-switching.

use dsig_field::{Ext5, WordChannel, poly};
use dsig_whir::stacked_point;

use crate::libra::{pad_point, replay_sumcheck};
use crate::params::{
    BIN_BITS, LOG_BIN_SLOTS, RingSwitchClaim, RingSwitchError, RingSwitchParams, RingSwitchProof,
    WitnessCommitment, libra_slot_vars, sumcheck_rounds,
};
use crate::prover::eval_stage2_point;
use crate::tables::{
    bind_statement, draw_exts, eval_alpha_combined_mle, eval_beta_lambda_mle, eval_p2_mle,
    powers_ext,
};

pub type WhirClaims = Vec<(Vec<Ext5>, Ext5)>;

/// Verify the cross-characteristic ring-switching PIOP (`Stage 1 + Stage 2` sumchecks + `O(320 * sqrt(N))`
/// public `alpha` and `M(beta)` `lambda_s`-combined MLE evaluations), returning the reduced `(b, aux)` WHIR claims.
pub fn verify_ring_switch_piop<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    claim: &RingSwitchClaim,
    proof: &RingSwitchProof,
    t: &mut T,
) -> Result<(WhirClaims, WhirClaims), RingSwitchError> {
    params.validate()?;
    if claim.r_p.len() != params.log_n
        || claim.r_bin.len() != params.log_n
        || proof.aux_blinded_evals.len() != params.aux_cols - 1
        || comm.0.tree_nonce.is_some() != params.b_whir.zk()
        || proof.aux_commit.tree_nonce.is_some() != params.aux_whir.zk()
    {
        return Err(RingSwitchError::Shape);
    }
    bind_statement(params, comm, claim, t);
    t.absorb_bytes(b"dsig-rs/aux-comm", &proof.aux_commit.to_bytes());

    let sigma_v = draw_exts(t, params.l2);
    let eta = powers_ext(t.challenge::<Ext5>(), BIN_BITS);
    let lambda = powers_ext(t.challenge::<Ext5>(), BIN_BITS);
    let tau_b = draw_exts(t, params.log_n);
    let gamma_a = t.challenge::<Ext5>();
    let tau_aux_t = draw_exts(t, LOG_BIN_SLOTS);
    let tau_aux_v = draw_exts(t, params.l2);
    let gammas_b = powers_ext(t.challenge::<Ext5>(), params.k1 + 5)[1..].to_vec();

    t.absorb_field(b"dsig-rs/bridge-u0", &[proof.bridge_u0]);
    let rho = t.challenge::<Ext5>();
    t.absorb_field(b"dsig-rs/bridge-ca", &[proof.bridge_ca]);

    let v_lambda: Ext5 = (0..BIN_BITS)
        .filter(|&s| claim.v_bin.bit(s) == 1)
        .fold(Ext5::ZERO, |acc, s| acc + lambda[s]);
    let claim_a = proof.bridge_ca;
    let claim_b = gammas_b[0] * v_lambda + rho * proof.bridge_u0 - proof.bridge_ca;

    let (rounds_a, rounds_b) = sumcheck_rounds(params.log_n, params.l2);
    let slot_vars = libra_slot_vars(params.log_n, params.l2);
    let mut aux_claims = Vec::with_capacity(rounds_a + rounds_b + params.aux_cols);

    let (pt_a, reduced_a) = replay_sumcheck(
        rounds_a,
        0,
        slot_vars,
        rounds_b,
        params.aux_cols - 1,
        params.aux_cols,
        params.aux_whir.num_vars(),
        2,
        claim_a,
        rho,
        &proof.stage1_sc,
        &mut aux_claims,
        t,
    )?;
    t.absorb_field(b"dsig-rs/b-eval", &[proof.b_blinded_eval]);

    let (pt_u, rest_a) = pt_a.split_at(params.l1);
    let (pt_v_a, z_a_slice) = rest_a.split_at(params.l2);
    let z_mask_a = Ext5::ONE - z_a_slice[0];
    let w1_eval =
        eval_alpha_combined_mle(&claim.r_bin[..params.l1], &eta, pt_u) * poly::eq_eval(&sigma_v, pt_v_a);
    let eq_tb_eval = poly::eq_eval(&tau_b, &pt_a[..params.log_n]);
    let b_ev = proof.b_blinded_eval;
    if reduced_a != z_mask_a * b_ev * (w1_eval + gamma_a * eq_tb_eval * (Ext5::ONE - b_ev)) {
        return Err(RingSwitchError::SumcheckStage1);
    }

    let (pt_b, reduced_b) = replay_sumcheck(
        rounds_b,
        rounds_a,
        slot_vars,
        rounds_b,
        params.aux_cols - 1,
        params.aux_cols,
        params.aux_whir.num_vars(),
        4,
        claim_b,
        rho,
        &proof.stage2_sc,
        &mut aux_claims,
        t,
    )?;
    t.absorb_field(b"dsig-rs/aux-evals", &proof.aux_blinded_evals);

    let (pt_t_b, rest_b) = pt_b.split_at(LOG_BIN_SLOTS);
    let (pt_v_b, z_b_slice) = rest_b.split_at(params.l2);
    let z_mask_b = Ext5::ONE - z_b_slice[0];
    let eq_t_tab = poly::eq_table(pt_t_b);
    let eta_eval: Ext5 = (0..BIN_BITS).map(|ti| eq_t_tab[ti] * eta[ti]).sum();
    let s1_wt_eval = eta_eval * poly::eq_eval(&sigma_v, pt_v_b);
    let w_eval = eval_beta_lambda_mle(&claim.r_bin[params.l1..], &lambda, pt_t_b, pt_v_b);
    let p2_eval = eval_p2_mle(&lambda, params.k2, pt_t_b, pt_v_b);
    let eq_tt_eval = poly::eq_eval(&tau_aux_t, pt_t_b);
    let eq_aux_eval = eq_tt_eval * poly::eq_eval(&tau_aux_v, pt_v_b);
    let top_v_eval = eq_tt_eval * poly::eq_at_index(pt_v_b, params.k2 - 1);

    let mut point_vals = Vec::with_capacity(6 + params.aux_cols - 1);
    point_vals.extend_from_slice(&[z_mask_b, s1_wt_eval, w_eval, p2_eval, eq_aux_eval, top_v_eval]);
    point_vals.extend_from_slice(&proof.aux_blinded_evals);
    let expected_b =
        eval_stage2_point(&point_vals, params.k1, params.top_radix1, params.top_radix2, &gammas_b);
    if reduced_b != expected_b {
        return Err(RingSwitchError::SumcheckStage2);
    }

    let mut r_p_pt = claim.r_p.clone();
    r_p_pt.push(Ext5::ZERO);
    let b_claims = vec![
        (pad_point(r_p_pt, params.b_whir.num_vars()), claim.v_p),
        (pad_point(pt_a, params.b_whir.num_vars()), proof.b_blinded_eval),
    ];
    for (i, &val) in proof.aux_blinded_evals.iter().enumerate() {
        let sp = pad_point(stacked_point(i, params.aux_cols, &pt_b), params.aux_whir.num_vars());
        aux_claims.push((sp, val));
    }
    Ok((b_claims, aux_claims))
}

/// Full end-to-end verification: ring-switching PIOP (`O(320 * sqrt(N))`) + both HVZK `dsig-whir` openings.
pub fn verify_ring_switch<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    claim: &RingSwitchClaim,
    proof: &RingSwitchProof,
    t: &mut T,
) -> Result<(), RingSwitchError> {
    let (b_claims, aux_claims) = verify_ring_switch_piop(params, comm, claim, proof, t)?;
    dsig_whir::verify(&params.b_whir, &comm.0, &b_claims, &proof.b_whir_proof, t)
        .map_err(RingSwitchError::WhirBits)?;
    dsig_whir::verify(&params.aux_whir, &proof.aux_commit, &aux_claims, &proof.aux_whir_proof, t)
        .map_err(RingSwitchError::WhirAux)?;
    Ok(())
}
