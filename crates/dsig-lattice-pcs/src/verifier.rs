//! Multi-tier `Akita` + `LaBRADOR` verifier (`verifier.rs`). Work is linear in the `LaBRADOR`
//! witness length, which is `O(N^{1/3})` for every [`crate::params::AkitaShape`], plus the
//! `O(N^{1/3})` tier checks and the `O(log N)` sumcheck.

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::transcript::Transcript;

use crate::challenge::sample_uniform_ring;
use crate::commit::AkitaCommitment;
use crate::fold_rel::AkitaFoldPublic;
use crate::labrador::{LIN_LANES, LabradorError, absorb_labrador_commit, verify_labrador};
use crate::params::{AkitaParams, ColumnKind};
use crate::prover::{
    AkitaProof, absorb_linear_header, absorb_open_header, agg_label, sample_fold_chals, sample_opening_terms,
};
use crate::ring64::{RING_DIM, Ring64Ntt};
use crate::sumcheck::{FOLD_LANES, verify_opening_sumcheck};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AkitaVerifyError {
    Shape,
    /// The proof is for a different [`ColumnKind`] than the caller expects.
    KindMismatch,
    /// A weight bound was requested for a `GeneralFp` column, which carries no norm claim.
    WeightClaimUnsupported,
    WeightBoundExceeded,
    LimbEvalReconstruction,
    SumcheckFinalMismatch,
    Tier0EvalMismatch,
    Tier1EvalMismatch,
    SuperNeoConstantTermMismatch,
    Labrador(LabradorError),
}

/// Verify an opening of `root` (committed as `expected_kind`) at `point` to `v_claim`.
///
/// `max_weight` bounds the exact Hamming weight `sum_x w(x)^2` of a `Bit` / `Ternary` column
/// (`None`: only the trivial bound `N`); it must be `None` for `GeneralFp`.
#[allow(clippy::too_many_arguments)]
pub fn verify_open(
    params: &AkitaParams,
    root: &AkitaCommitment,
    point: &[Ext5],
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &AkitaProof,
    tr: &mut Transcript,
) -> Result<(), AkitaVerifyError> {
    if point.len() != params.shape.num_vars {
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
        proof,
        tr,
    )
}

/// Verify an opening of the linear form `sum_x W(x) f(x) = v_claim` made by
/// [`crate::prover::prove_open_linear`]. `weight_at(z)` must return the multilinear extension of
/// the weight table `W` at `z`, and `tr` must already bind everything `W` is computed from: the
/// form is not absorbed here.
#[allow(clippy::too_many_arguments)]
pub fn verify_open_linear(
    params: &AkitaParams,
    root: &AkitaCommitment,
    weight_at: impl FnOnce(&[Ext5]) -> Ext5,
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &AkitaProof,
    tr: &mut Transcript,
) -> Result<(), AkitaVerifyError> {
    verify_open_with(
        params,
        root,
        |tr| absorb_linear_header(tr, params, expected_kind, root),
        weight_at,
        v_claim,
        expected_kind,
        max_weight,
        proof,
        tr,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_open_with(
    params: &AkitaParams,
    root: &AkitaCommitment,
    header: impl FnOnce(&mut Transcript),
    weight_at: impl FnOnce(&[Ext5]) -> Ext5,
    v_claim: Ext5,
    expected_kind: ColumnKind,
    max_weight: Option<u128>,
    proof: &AkitaProof,
    tr: &mut Transcript,
) -> Result<(), AkitaVerifyError> {
    let shape = params.shape;
    let kind = expected_kind;
    if proof.kind != kind {
        return Err(AkitaVerifyError::KindMismatch);
    }
    if !kind.has_weight_claim() && max_weight.is_some() {
        return Err(AkitaVerifyError::WeightClaimUnsupported);
    }
    let (d0, d1) = (shape.d0, shape.d1);
    let expected_p4 = if kind == ColumnKind::Ternary { shape.num_vars } else { 0 };
    if !shape.supports(kind)
        || proof.weight.is_some() != kind.has_weight_claim()
        || proof.sumcheck_msgs.len() != shape.num_vars
        || proof.sumcheck_p4.len() != expected_p4
        || proof.tier0_e4.len() != d0
        || proof.tier1_e4.iter().any(|v| v.len() != d1)
    {
        return Err(AkitaVerifyError::Shape);
    }

    // 1. Header, evaluation and weight claims.
    header(tr);
    tr.absorb_ext(b"akita/v_claim", &[v_claim]);
    if let Some(wt) = proof.weight {
        let bound = max_weight.unwrap_or(u128::MAX).min(shape.num_scalars() as u128);
        if wt > bound {
            return Err(AkitaVerifyError::WeightBoundExceeded);
        }
        tr.absorb(b"akita/weight", &wt.to_le_bytes());
    }

    // 2. Opening sumcheck: `w` in range (zerocheck), `sum w^2 = weight` (exact: no wrap once in range),
    //    and `f(point) = v_claim`, all reduced to `f(z*)`.
    let (terms, tau) = sample_opening_terms(tr, kind, shape.num_vars);
    let initial_claim = terms.c_sq.mul_base(Fp::from_u128(proof.weight.unwrap_or(0))) + terms.c_eval * v_claim;
    let (final_claim, z_star) =
        verify_opening_sumcheck(tr, initial_claim, &proof.sumcheck_msgs, &proof.sumcheck_p4);
    let eq_tau_z = if tau.is_empty() { Ext5::ZERO } else { eq_eval(&tau, &z_star) };
    if terms.summand(proof.sumcheck_final, weight_at(&z_star), eq_tau_z) != final_claim {
        return Err(AkitaVerifyError::SumcheckFinalMismatch);
    }
    tr.absorb_ext(b"akita/sc_final", &[proof.sumcheck_final]);

    // 3. Tier checks at `z*`.
    let e_lo: [Ext5; RING_DIM] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_2 = eq_table(&z_star[6..6 + shape.l2]);
    let e_1 = eq_table(&z_star[6 + shape.l2..6 + shape.l2 + shape.l1]);
    let e_0 = eq_table(&z_star[6 + shape.l2 + shape.l1..]);

    let t0_sum: Ext5 = (0..d0).map(|i0| e_0[i0] * proof.tier0_e4[i0][0]).sum();
    if t0_sum != proof.sumcheck_final {
        return Err(AkitaVerifyError::Tier0EvalMismatch);
    }
    for e4 in &proof.tier0_e4 {
        tr.absorb_ext(b"akita/t0_e4", e4);
    }
    let c0 = sample_fold_chals(tr, d0, 0);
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
    }
    for lane in &proof.tier1_e4 {
        for e4 in lane {
            tr.absorb_ext(b"akita/t1_e4", e4);
        }
    }
    let c1 = sample_fold_chals(tr, d1, 1);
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
        }
    }
    for lane in &proof.eval_rings {
        for er in lane {
            tr.absorb(b"akita/eval_ring", &er.to_wire_bytes());
        }
    }

    // 4. `LaBRADOR`: witness commitment, aggregation lanes, commit-and-fold.
    let fold_pub = AkitaFoldPublic {
        params,
        kind,
        root,
        t2_folded: &proof.t2_folded,
        t1_folded: &proof.t1_folded,
        c0: &c0,
        c1: &c1,
        e_lo: &e_lo,
        e_2: &e_2,
        thetas: &thetas,
        eval_rings: &proof.eval_rings,
    };
    absorb_labrador_commit(tr, fold_pub.witness_len(), &proof.labrador).map_err(AkitaVerifyError::Labrador)?;
    let alphas: [Ring64Ntt; LIN_LANES] = core::array::from_fn(|k| sample_uniform_ring(tr, &agg_label(k)));
    let mut lanes = Vec::with_capacity(LIN_LANES);
    let mut rhs = [Ring64Ntt::ZERO; LIN_LANES];
    for (k, alpha) in alphas.iter().enumerate() {
        let (l, r) = fold_pub.aggregated_lane(alpha);
        lanes.push(l);
        rhs[k] = r;
    }
    let lanes: [Vec<Ring64Ntt>; LIN_LANES] = lanes.try_into().expect("LIN_LANES lanes");
    verify_labrador(&params.labrador_crs, tr, lanes, rhs, &proof.labrador).map_err(AkitaVerifyError::Labrador)
}
