//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS verifier (`verifier.rs`).

pub(crate) mod setup;
pub use setup::PendingSetup;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::transcript::WordChannel;

use crate::commit::AkitaCommitment;
use crate::fastbool::{FastBoolParams, verifier_absorb_and_sample};
use crate::fold_rel::{
    AkitaFoldPublic, BridgeMaskClaim, build_eval_duals, build_round0_extra_traces, limb_weights,
};
use crate::jl::TailError;
use crate::outer_lab::{absorb_round0_commit, verify_after_round0_jl_inner, verify_round0_jl};
use crate::params::{AkitaParams, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::prover::{
    AkitaProof, LinearForm, absorb_linear_header, absorb_open_header, sample_opening_terms,
    sample_row_fold_chals,
};
use crate::ring71::{CHAL71_MAX_TRIALS, sample_deg2_71, sample_uniform71};
use crate::sumcheck::verify_opening_sumcheck;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AkitaVerifyError {
    Shape,
    /// The proof is for a different [`ColumnKind`] than the caller expects.
    KindMismatch,
    /// A weight bound was requested for a `GeneralFp` column, which carries no norm claim.
    WeightClaimUnsupported,
    WeightBoundExceeded,
    /// The `FastBool` 5-layer ternary projection failed its per-chain squared-norm cap `C`
    /// or retry counter bound.
    FastBoolNormBound,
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
        None,
    )
}

/// Run the transcript-dependent part of an MLE opening. The caller must complete
/// both outstanding equations with [`PendingSetup::decide`] before accepting.
#[allow(clippy::too_many_arguments)]
pub fn verify_open_deferred<'p, T: WordChannel>(
    params: &'p AkitaParams,
    root: &AkitaCommitment,
    point: &[Ext5],
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &'p AkitaProof,
    tr: &mut T,
) -> Result<PendingSetup<'p>, AkitaVerifyError> {
    if point.len() != params.shape.num_vars || params.shape.mask_counts != 0 {
        return Err(AkitaVerifyError::Shape);
    }
    let mut pending = PendingSetup::new(params, expected_kind, &proof.outer_lab.final_witness);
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
        Some(&mut pending.trace),
    )?;
    Ok(pending)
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
        None,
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
        None,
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
    mut pending: Option<&mut setup::Trace>,
) -> Result<(), AkitaVerifyError> {
    let s = &params.shape;
    let kind = expected_kind;
    if proof.kind != kind {
        return Err(AkitaVerifyError::KindMismatch);
    }
    if !kind.has_weight_claim() && max_weight.is_some() {
        return Err(AkitaVerifyError::WeightClaimUnsupported);
    }
    let expected_deg = if kind == ColumnKind::Ternary { 4 } else { 2 };
    if !s.supports(kind)
        || root.rank() != s.kappa_0
        || proof.weight.is_some() != kind.has_weight_claim()
        || proof.fastbool_proj.is_some() != (kind == ColumnKind::Bit)
        || proof.sumcheck_msgs.num_rounds() != s.num_vars
        || proof.sumcheck_msgs.degree() != expected_deg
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

    // 2. `FastBool` 5-layer ternary projection (for `Bit`) + MSB-first opening sumcheck.
    let fb_checked = if let Some(ref proj) = proof.fastbool_proj {
        let fb_params = FastBoolParams::for_num_vars(s.num_vars).ok_or(AkitaVerifyError::Shape)?;
        let (cores, lambda) =
            verifier_absorb_and_sample(fb_params, proj, tr).ok_or(AkitaVerifyError::FastBoolNormBound)?;
        Some((cores, lambda, proj.dot_lambda(&lambda)))
    } else {
        None
    };

    let (terms, tau) = sample_opening_terms(tr, kind, s.num_vars);
    let mut initial_claim = terms.c_sq.mul_base(Fp::from_u128(proof.weight.unwrap_or(0))) + terms.c_eval * v_claim;
    if let Some((_, _, lam_dot_y)) = fb_checked {
        initial_claim += lam_dot_y;
    }
    let (final_claim, z_star) = verify_opening_sumcheck(tr, initial_claim, &proof.sumcheck_msgs);
    let aux_z = if let Some((ref cores, ref lambda, _)) = fb_checked {
        cores.eval_weight_at(lambda, &z_star)
    } else if !tau.is_empty() {
        eq_eval(&tau, &z_star)
    } else {
        Ext5::ZERO
    };
    if terms.summand(proof.sumcheck_final, weight_at(&z_star), aux_z) != final_claim {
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
    let (lane0, rhs0) = fold_pub.aggregated_lane_inner(
        &alpha0,
        &gammas0,
        &ws0,
        &proof.outer_lab.rounds[0].jl.trace_elems,
        padded_len,
        pending.as_deref_mut(),
    );
    verify_after_round0_jl_inner(crs, plan, tr, lane0, rhs0, &proof.outer_lab, None, pending)
        .map_err(AkitaVerifyError::Tail)
}
