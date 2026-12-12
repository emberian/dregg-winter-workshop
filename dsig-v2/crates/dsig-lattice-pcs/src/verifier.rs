//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS verifier (`verifier.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::transcript::WordChannel;

use crate::commit::AkitaCommitment;
use crate::fold_rel::{
    AkitaFoldPublic, BridgeMaskClaim, build_eval_duals, build_round0_extra_traces, limb_weights,
};
use crate::outer_lab::{absorb_round0_commit, verify_after_round0_jl, verify_round0_jl};
use crate::params::{AkitaParams, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::prover::{
    AkitaProof, LinearForm, absorb_linear_header, absorb_open_header, sample_opening_terms,
    sample_row_fold_chals,
};
use crate::ring71::{CHAL71_MAX_TRIALS, sample_deg2_71, sample_uniform71};
use crate::sumcheck::verify_opening_sumcheck;
use crate::jl::TailError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AkitaVerifyError {
    Shape,
    /// The proof is for a different [`ColumnKind`] than the caller expects.
    KindMismatch,
    /// A weight bound was requested for a `GeneralFp` column, which carries no norm claim.
    WeightClaimUnsupported,
    WeightBoundExceeded,
    SumcheckFinalMismatch,
    RowEvalMismatch,
    Tail(TailError),
}

/// Verify an opening of `root` (committed as `expected_kind`) at `point` to `v_claim`.
#[allow(clippy::too_many_arguments)]
pub fn verify_open<T: WordChannel>(
    params: &AkitaParams,
    root: &AkitaCommitment,
    point: &[Ext5],
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &AkitaProof,
    tr: &mut T,
) -> Result<(), AkitaVerifyError> {
    if point.len() != params.shape.num_vars || params.shape.mask_counts != 0 {
        return Err(AkitaVerifyError::Shape);
    }
    verify_open_with(
        params,
        root,
        |tr| absorb_open_header(tr, params, expected_kind, root, point),
        |z| eq_eval(point, z),
        v_claim,
        expected_kind,
        max_weight,
        None,
        proof,
        tr,
    )
}

/// Verify an opening of the linear form `sum_x W(x) f(x) = v_claim`.
#[allow(clippy::too_many_arguments)]
pub fn verify_open_linear<T: WordChannel>(
    params: &AkitaParams,
    root: &AkitaCommitment,
    form: &(impl LinearForm + ?Sized),
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &AkitaProof,
    tr: &mut T,
) -> Result<(), AkitaVerifyError> {
    if form.num_weights() != params.shape.num_scalars() || params.shape.mask_counts != 0 {
        return Err(AkitaVerifyError::Shape);
    }
    verify_open_with(
        params,
        root,
        |tr| absorb_linear_header(tr, params, expected_kind, root, form, None),
        |z| form.weight_at(z),
        v_claim,
        expected_kind,
        max_weight,
        None,
        proof,
        tr,
    )
}

/// Verify an opening of a linear form together with an optional blinded bridge mask evaluation claim.
#[allow(clippy::too_many_arguments)]
pub fn verify_open_linear_with_mask<T: WordChannel>(
    params: &AkitaParams,
    root: &AkitaCommitment,
    form: &(impl LinearForm + ?Sized),
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    mask_claim: Option<BridgeMaskClaim<'_>>,
    proof: &AkitaProof,
    tr: &mut T,
) -> Result<(), AkitaVerifyError> {
    if form.num_weights() != params.shape.num_scalars() || mask_claim.is_some() != (params.shape.mask_counts > 0) {
        return Err(AkitaVerifyError::Shape);
    }
    if let Some(mc) = mask_claim {
        if mc.eta_powers.len() != params.shape.mask_counts {
            return Err(AkitaVerifyError::Shape);
        }
    }
    verify_open_with(
        params,
        root,
        |tr| absorb_linear_header(tr, params, expected_kind, root, form, mask_claim),
        |z| form.weight_at(z),
        v_claim,
        expected_kind,
        max_weight,
        mask_claim,
        proof,
        tr,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_open_with<T: WordChannel>(
    params: &AkitaParams,
    root: &AkitaCommitment,
    header: impl FnOnce(&mut T),
    weight_at: impl FnOnce(&[Ext5]) -> Ext5,
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    mask_claim: Option<BridgeMaskClaim<'_>>,
    proof: &AkitaProof,
    tr: &mut T,
) -> Result<(), AkitaVerifyError> {
    let s = &params.shape;
    let kind = expected_kind;
    if proof.kind != kind {
        return Err(AkitaVerifyError::KindMismatch);
    }
    if !kind.has_weight_claim() && max_weight.is_some() {
        return Err(AkitaVerifyError::WeightClaimUnsupported);
    }
    let expected_p4 = if kind == ColumnKind::Ternary { s.num_vars } else { 0 };
    if !s.supports(kind)
        || root.rank() != s.kappa_0
        || proof.weight.is_some() != kind.has_weight_claim()
        || proof.sumcheck_msgs.len() != s.num_vars
        || proof.sumcheck_p4.len() != expected_p4
        || proof.row_evals.len() != s.m_rows
        || proof.u_v.len() != s.kappa_v
        || proof.row_fold_nonce >= CHAL71_MAX_TRIALS
    {
        return Err(AkitaVerifyError::Shape);
    }

    // 1. Header, evaluation and weight claims.
    header(tr);
    tr.absorb_field(b"akita71/v_claim", &[v_claim]);
    if let Some(wt) = proof.weight {
        let bound = max_weight.unwrap_or(u128::MAX).min(s.num_scalars() as u128);
        if wt > bound {
            return Err(AkitaVerifyError::WeightBoundExceeded);
        }
        tr.absorb_words(b"akita71/weight", &[wt as u64, (wt >> 64) as u64]);
    }

    // 2. Opening sumcheck.
    let (terms, tau) = sample_opening_terms(tr, kind, s.num_vars);
    let initial_claim = terms.c_sq.mul_base(Fp::from_u128(proof.weight.unwrap_or(0))) + terms.c_eval * v_claim;
    let (final_claim, z_star) =
        verify_opening_sumcheck(tr, initial_claim, &proof.sumcheck_msgs, &proof.sumcheck_p4);
    let eq_tau_z = if tau.is_empty() { Ext5::ZERO } else { eq_eval(&tau, &z_star) };
    if terms.summand(proof.sumcheck_final, weight_at(&z_star), eq_tau_z) != final_claim {
        return Err(AkitaVerifyError::SumcheckFinalMismatch);
    }
    tr.absorb_field(b"akita71/sc_final", &[proof.sumcheck_final]);

    // 3. 2-tier `Ring71` row evaluation check at `z*`.
    let e_lo: [Ext5; LEAF_SCALARS_PER_RING] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_col = eq_table(&z_star[6..6 + s.l_col]);
    let e_row = eq_table(&z_star[6 + s.l_col..]);

    let row_sum: Ext5 = e_row.iter().zip(&proof.row_evals).map(|(&er, &u)| er * u).sum();
    if row_sum != proof.sumcheck_final {
        return Err(AkitaVerifyError::RowEvalMismatch);
    }
    tr.absorb_field(b"akita71/row_evals", &proof.row_evals);

    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge::<Fp>()));
    let limb_w = limb_weights(kind);
    let h_duals = build_eval_duals(&e_lo, &e_col, &limb_w, &thetas);

    for e in &proof.u_v {
        tr.absorb_bytes(b"akita71/u_v", &e.to_wire_bytes());
    }
    tr.absorb_bytes(b"akita71/row-fold-nonce", &[proof.row_fold_nonce]);
    let c_rows = sample_row_fold_chals(tr, s.m_rows, s.tier);

    // 4. Outer-committed LaBRADOR + Exact-`l_2` Tail verification.
    let (plan, crs) = params.lab_for(kind);
    absorb_round0_commit(plan, tr, &proof.outer_lab).map_err(AkitaVerifyError::Tail)?;
    let ws0 = verify_round0_jl(plan, tr, &proof.outer_lab.rounds[0].jl, |t| {
        build_round0_extra_traces(params, kind, &proof.row_evals, &thetas, mask_claim, t)
    })
    .map_err(AkitaVerifyError::Tail)?;

    let alpha0 = sample_uniform71(tr, b"akita71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; 3] = core::array::from_fn(|t| sample_deg2_71(tr, b"akita71/jl_gamma", &[t as u8]));
    let fold_pub = AkitaFoldPublic {
        params,
        kind,
        root,
        u_v: &proof.u_v,
        c_rows: &c_rows,
        h_duals: &h_duals,
    };
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) =
        fold_pub.aggregated_lane(&alpha0, &gammas0, &ws0, &proof.outer_lab.rounds[0].jl.trace_elems, padded_len);
    verify_after_round0_jl(crs, plan, tr, lane0, rhs0, &proof.outer_lab, None).map_err(AkitaVerifyError::Tail)
}
