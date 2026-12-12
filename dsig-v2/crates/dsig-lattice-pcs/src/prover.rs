//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS prover (`prover.rs`).

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval_base};
use dsig_field::transcript::WordChannel;

use crate::commit::{AkitaCommitment, AkitaMaskedProverState, AkitaProverState};
use crate::fold_rel::{
    AkitaFoldPublic, BridgeMaskClaim, build_eval_duals, build_round0_extra_traces, limb_weights,
};
use crate::outer_lab::{
    OuterLabProof, commit_round0, prove_after_round0_jl, prove_round0_jl, rings_l2_sq,
};
use crate::params::{AkitaParams, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::ring71::{
    CHAL71_MAX_TRIALS, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt,
    SecurityTier, decompose_balanced71_into, dot71, sample_chal71_for_tier, sample_deg2_71,
    sample_uniform71,
};
use crate::jl::ProveError;
use crate::sumcheck::{Deg3RoundMsg, OpeningTerms, ZeroCheck, prove_opening_sumcheck};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AkitaProof {
    pub kind: ColumnKind,
    /// Exact `sum_x w(x)^2` (the Hamming weight), present iff `kind.has_weight_claim()`.
    pub weight: Option<u128>,
    pub sumcheck_msgs: Vec<Deg3RoundMsg>,
    /// `p(4)` of every round, present (`len == num_vars`) iff `kind == ColumnKind::Ternary`.
    pub sumcheck_p4: Vec<Ext5>,
    /// `f(z*)` for the committed value polynomial `f = sum_l 2^{11 l} limb_l`.
    pub sumcheck_final: Ext5,
    /// Row evaluations `U[0..m_rows]` in `Ext5` (`sum_i e_row[i] U[i] == sumcheck_final`).
    pub row_evals: Vec<Ext5>,
    /// Outer commitment `u_v = B_v * G^{-1}(v)` to the `3 * m_rows` row-evaluation rings `v_{i, s}`.
    pub u_v: Vec<Ring71Coeff>,
    /// `[HKKTW26]` challenge-selection nonce in `0..CHAL71_MAX_TRIALS` bound before `sample_row_fold_chals`.
    pub row_fold_nonce: u8,
    /// Outer-committed `LaBRADOR` + exact-`l_2` tail proof over `Ring71`.
    pub outer_lab: OuterLabProof,
}

impl AkitaProof {
    /// Serialized size in bytes.
    pub fn wire_bytes(&self) -> usize {
        let sc_bytes = (self.sumcheck_msgs.len() * 3 + self.sumcheck_p4.len() + 1) * EXT_BYTES;
        let weight_bytes = if self.weight.is_some() { 16 } else { 0 };
        let row_bytes = self.row_evals.len() * EXT_BYTES;
        let uv_bytes = self.u_v.len() * RING71_WIRE_BYTES;
        1 + weight_bytes + sc_bytes + row_bytes + uv_bytes + 1 + self.outer_lab.wire_bytes()
    }
}

/// Binds the public parameters, column kind, commitment, and point.
pub(crate) fn absorb_open_header<T: WordChannel>(
    tr: &mut T,
    params: &AkitaParams,
    kind: ColumnKind,
    root: &AkitaCommitment,
    point: &[Ext5],
) {
    tr.absorb_bytes(b"akita71/params", &params.transcript_descriptor());
    tr.absorb_bytes(b"akita71/kind", &[kind.tag()]);
    tr.absorb_bytes(b"akita71/root", &root.to_wire_bytes());
    tr.absorb_field(b"akita71/point", point);
}

/// A public multilinear weight function. Its transcript encoding must determine every weight.
/// Structured forms may encode their defining parameters and evaluate without expanding a table.
pub trait LinearForm {
    fn num_weights(&self) -> usize;
    fn absorb<T: WordChannel>(&self, tr: &mut T);
    fn weights(&self) -> Vec<Ext5>;
    fn weight_at(&self, z: &[Ext5]) -> Ext5;
}

impl LinearForm for [Ext5] {
    fn num_weights(&self) -> usize { self.len() }
    fn absorb<T: WordChannel>(&self, tr: &mut T) { tr.absorb_field(b"akita71/dense-weights", self); }
    fn weights(&self) -> Vec<Ext5> { self.to_vec() }
    fn weight_at(&self, z: &[Ext5]) -> Ext5 { dsig_field::poly::mle_eval(self, z) }
}

/// Binds the public parameters, column kind, and commitment for a linear-form opening.
pub(crate) fn absorb_linear_header<T: WordChannel>(
    tr: &mut T,
    params: &AkitaParams,
    kind: ColumnKind,
    root: &AkitaCommitment,
    form: &(impl LinearForm + ?Sized),
    mask: Option<BridgeMaskClaim<'_>>,
) {
    tr.absorb_bytes(b"akita71/params", &params.transcript_descriptor());
    tr.absorb_bytes(b"akita71/kind", &[kind.tag()]);
    tr.absorb_bytes(b"akita71/root", &root.to_wire_bytes());
    tr.absorb_bytes(b"akita71/linear-form/v2", &[]);
    form.absorb(tr);
    if let Some(mask) = mask {
        tr.absorb_field(b"akita71/mask-weights", mask.eta_powers);
        tr.absorb_field(b"akita71/mask-value", &[mask.mask_eval]);
    }
}

/// Opening-sumcheck coefficients, drawn after the evaluation and weight claims are absorbed.
pub(crate) fn sample_opening_terms<T: WordChannel>(
    tr: &mut T,
    kind: ColumnKind,
    num_vars: usize,
) -> (OpeningTerms, Vec<Ext5>) {
    match kind {
        ColumnKind::GeneralFp => (
            OpeningTerms { c_sq: Ext5::ZERO, c_eval: Ext5::ONE, c_zero: Ext5::ZERO, zero: ZeroCheck::None },
            Vec::new(),
        ),
        ColumnKind::Bit | ColumnKind::Ternary => {
            let c_sq = tr.challenge::<Ext5>();
            let c_eval = tr.challenge::<Ext5>();
            let c_zero = tr.challenge::<Ext5>();
            let tau = (0..num_vars).map(|_| tr.challenge::<Ext5>()).collect();
            let zero = if kind == ColumnKind::Bit { ZeroCheck::Bool } else { ZeroCheck::Trit };
            (OpeningTerms { c_sq, c_eval, c_zero, zero }, tau)
        }
    }
}

pub(crate) fn sample_row_fold_chals<T: WordChannel>(tr: &mut T, m_rows: usize, tier: SecurityTier) -> Vec<Ring71Ntt> {
    (0..m_rows)
        .map(|i| sample_chal71_for_tier(tr, b"akita71/row-fold", &(i as u32).to_le_bytes(), tier).to_ntt())
        .collect()
}

/// Open the committed column at `point`: proves `f(point) = v` for the returned `v`.
pub fn prove_open<T: WordChannel + Clone>(
    params: &AkitaParams,
    state: &AkitaProverState,
    point: &[Ext5],
    tr: &mut T,
) -> Result<(Ext5, AkitaProof), ProveError> {
    assert_eq!(point.len(), params.shape.num_vars);
    assert!(params.shape.supports(state.kind));
    assert_eq!(params.shape.mask_counts, 0);
    absorb_open_header(tr, params, state.kind, &state.root, point);
    let v_claim = mle_eval_base(&state.evals, point);
    Ok((v_claim, prove_open_after_header(params, state, eq_table(point), v_claim, None, tr)?))
}

/// Open a public linear form of the committed column: proves `sum_x weights[x] f(x) = v`.
pub fn prove_open_linear<T: WordChannel + Clone>(
    params: &AkitaParams,
    state: &AkitaProverState,
    form: &(impl LinearForm + ?Sized),
    tr: &mut T,
) -> Result<(Ext5, AkitaProof), ProveError> {
    assert_eq!(params.shape.mask_counts, 0);
    prove_open_linear_with_mask_ref(params, state, form, None, tr)
}

/// Open a public linear form together with a blinded bridge mask evaluation claim
/// (`sum_idx eta_powers[idx] * mask[idx] == mask_eval`, with `mask` committed inside `root`).
///
/// Consumes `state` by value so the commitment's one-time parity mask cannot be reused across two
/// openings.
pub fn prove_open_linear_with_mask<T: WordChannel + Clone>(
    params: &AkitaParams,
    state: AkitaMaskedProverState,
    form: &(impl LinearForm + ?Sized),
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<(Ext5, AkitaProof), ProveError> {
    prove_open_linear_with_mask_ref(params, &state.state, form, mask_claim, tr)
}

impl AkitaMaskedProverState {
    /// Atomically consume this commitment state to build the blinded bridge linear form from its
    /// private one-time `mask_raw` and immediately produce its single `Ring71` opening proof.
    pub fn open_once<Ctx, T: WordChannel + Clone, F, X, E>(
        self,
        params: &AkitaParams,
        ctx: &mut Ctx,
        build: impl FnOnce(&[i64], &mut Ctx) -> Result<(F, Vec<Ext5>, Ext5, X), E>,
        transcript: impl FnOnce(&mut Ctx) -> &mut T,
    ) -> Result<(AkitaCommitment, Ext5, AkitaProof, X), Result<E, ProveError>>
    where
        F: LinearForm,
    {
        let (form, eta_powers, mask_eval, extra) = build(&self.state.mask_raw, ctx).map_err(Ok)?;
        let mc = BridgeMaskClaim { eta_powers: &eta_powers, mask_eval };
        let (val, proof) = prove_open_linear_with_mask_ref(params, &self.state, &form, Some(mc), transcript(ctx))
            .map_err(Err)?;
        Ok((self.state.root, val, proof, extra))
    }
}

pub(crate) fn prove_open_linear_with_mask_ref<T: WordChannel + Clone>(
    params: &AkitaParams,
    state: &AkitaProverState,
    form: &(impl LinearForm + ?Sized),
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<(Ext5, AkitaProof), ProveError> {
    assert_eq!(form.num_weights(), params.shape.num_scalars());
    assert!(params.shape.supports(state.kind));
    assert_eq!(mask_claim.is_some(), params.shape.mask_counts > 0);
    assert!(mask_claim.is_none_or(|m| m.eta_powers.len() == params.shape.mask_counts));
    absorb_linear_header(tr, params, state.kind, &state.root, form, mask_claim);
    let weights = form.weights();
    let v_claim = par::fold_range(
        weights.len(),
        4096,
        || Ext5::ZERO,
        |acc, x| if state.evals[x] == Fp::ZERO { acc } else { acc + weights[x].mul_base(state.evals[x]) },
        |a, b| a + b,
    );
    Ok((v_claim, prove_open_after_header(params, state, weights, v_claim, mask_claim, tr)?))
}

fn prove_open_after_header<T: WordChannel + Clone>(
    params: &AkitaParams,
    state: &AkitaProverState,
    weights: Vec<Ext5>,
    v_claim: Ext5,
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<AkitaProof, ProveError> {
    let s = &params.shape;
    let kind = state.kind;
    let (m_rows, n_col) = (s.m_rows, s.n_col);
    let gw = kind.limb_count();
    let row_rings = gw * n_col;

    tr.absorb_field(b"akita71/v_claim", &[v_claim]);
    let weight = kind.has_weight_claim().then(|| {
        state.evals.iter().filter(|&&v| v != Fp::ZERO).count() as u128
    });
    if let Some(wt) = weight {
        tr.absorb_words(b"akita71/weight", &[wt as u64, (wt >> 64) as u64]);
    }

    // Phase 1: opening sumcheck over `Ext5`.
    let (terms, tau) = sample_opening_terms(tr, kind, s.num_vars);
    let eq_tau = if tau.is_empty() { Vec::new() } else { eq_table(&tau) };
    let (sumcheck_msgs, sumcheck_p4, z_star, sumcheck_final) =
        prove_opening_sumcheck(tr, &state.evals, weights, eq_tau, &terms);
    tr.absorb_field(b"akita71/sc_final", &[sumcheck_final]);

    // Phase 2: 2-tier `Ring71` row evaluation reduction at `z*`.
    let e_lo: [Ext5; LEAF_SCALARS_PER_RING] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_col = eq_table(&z_star[6..6 + s.l_col]);
    let limb_w = limb_weights(kind);

    let row_evals: Vec<Ext5> = par::map_range(m_rows, 1, |row| {
        let mut acc = Ext5::ZERO;
        for l in 0..gw {
            let lw = limb_w[l];
            for col in 0..n_col {
                let ring = &state.leaf_limbs[row][l * n_col + col];
                let mut inner = Ext5::ZERO;
                for k in 0..LEAF_SCALARS_PER_RING {
                    let c = ring.0[k];
                    if c != Fp::ZERO {
                        inner += e_lo[k].mul_base(c);
                    }
                }
                acc += (lw * e_col[col]) * inner;
            }
        }
        acc
    });
    tr.absorb_field(b"akita71/row_evals", &row_evals);

    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge::<Fp>()));
    let h_duals = build_eval_duals(&e_lo, &e_col, &limb_w, &thetas);

    // Transform leaf rows to CRT evaluation domain once (reused for `v_{i, s}` and row folding `z`).
    let leaf_ntt: Vec<Vec<Ring71Ntt>> = par::map_range(m_rows, 1, |row| {
        state.leaf_limbs[row][..row_rings].iter().map(Ring71Coeff::to_ntt).collect()
    });

    // Compute `v[i][s] = <H_s, leaf_row[i]>` (`3 * m_rows` rings), decompose to `g_v`, commit `u_v = B_v g_v`.
    let v_rings: Vec<Ring71Coeff> = par::map_range(m_rows, 1, |row| {
        [
            dot71(&h_duals[0], &leaf_ntt[row]),
            dot71(&h_duals[1], &leaf_ntt[row]),
            dot71(&h_duals[2], &leaf_ntt[row]),
        ]
    })
    .into_iter()
    .flatten()
    .collect();

    let mut g_v = vec![Ring71Coeff::ZERO; s.len_gv()];
    for (idx, v) in v_rings.iter().enumerate() {
        decompose_balanced71_into(v, s.b_v, &mut g_v[idx * s.d_v..(idx + 1) * s.d_v]);
    }
    let g_v_ntt: Vec<Ring71Ntt> = par::map_range(g_v.len(), 32, |i| g_v[i].to_ntt());
    let u_v: Vec<Ring71Coeff> = par::map_range(s.kappa_v, 1, |r| dot71(&params.bv_ntt[r], &g_v_ntt));
    for e in &u_v {
        tr.absorb_bytes(b"akita71/u_v", &e.to_wire_bytes());
    }

    // Fold the `m_rows` leaf rows with short challenges `c_rows[0..m_rows]` in `C_{28, 9}`,
    // using `[HKKTW26]` (`ePrint 2026/016`) deterministic 64-trial rejection sampling so
    // correlated-column witnesses never trigger `chi^2_1` / `Exp(1)` JL tails (`<= 6` bits RO loss).
    let (plan, crs) = params.lab_for(kind);
    let rest_sq = rings_l2_sq(&state.g_t)
        .saturating_add(rings_l2_sq(&state.blinders))
        .saturating_add(rings_l2_sq(&state.g_m))
        .saturating_add(rings_l2_sq(&g_v));
    let w1_target_sq = plan.in_bound_sq.saturating_sub(plan.in_bound_sq * 3 / 20);

    let mut best_row_fold: Option<(u8, T, Vec<Ring71Ntt>, Vec<Ring71Coeff>, u128)> = None;
    for cand_nonce in 0..CHAL71_MAX_TRIALS {
        let mut cand_tr = tr.clone();
        cand_tr.absorb_bytes(b"akita71/row-fold-nonce", &[cand_nonce]);
        let cand_c_rows = sample_row_fold_chals(&mut cand_tr, m_rows, s.tier);
        let cand_z: Vec<Ring71Coeff> = par::map_range(row_rings, 32, |j| {
            let mut acc = [0u128; NTT71_LEN];
            let mut out = Ring71Acc::ZERO;
            for row in 0..m_rows {
                let cr = &cand_c_rows[row];
                let lr = &leaf_ntt[row][j];
                for slot in 0..NTT71_LEN {
                    acc[slot] += cr.0[slot].value() as u128 * lr.0[slot].value() as u128;
                }
                if row % 32 == 31 {
                    for slot in 0..NTT71_LEN {
                        out.0[slot] += Fp::from_u128(acc[slot]);
                        acc[slot] = 0;
                    }
                }
            }
            for slot in 0..NTT71_LEN {
                out.0[slot] += Fp::from_u128(acc[slot]);
            }
            out.reduce()
        });
        let w1_sq = rest_sq.saturating_add(rings_l2_sq(&cand_z));
        if w1_sq <= w1_target_sq {
            best_row_fold = Some((cand_nonce, cand_tr, cand_c_rows, cand_z, w1_sq));
            break;
        }
        if best_row_fold.as_ref().is_none_or(|b| w1_sq < b.4) {
            best_row_fold = Some((cand_nonce, cand_tr, cand_c_rows, cand_z, w1_sq));
        }
    }
    let (row_fold_nonce, chosen_tr, c_rows, z, _) = best_row_fold.expect("CHAL71_MAX_TRIALS > 0");
    *tr = chosen_tr;

    // Assemble `W_1 = (z || g_t || blinders || g_m || g_v)`.
    let mut w1 = Vec::with_capacity(s.w1_len(kind));
    w1.extend(z);
    w1.extend_from_slice(&state.g_t);
    w1.extend_from_slice(&state.blinders);
    w1.extend_from_slice(&state.g_m);
    w1.extend(g_v);
    debug_assert_eq!(w1.len(), s.w1_len(kind));

    // Phase 3: Outer-committed LaBRADOR + Exact-`l_2` Tail with merged round-0 trace checks.
    let committed = commit_round0(crs, plan, tr, w1);
    let (jl0, ws0) = prove_round0_jl(plan, tr, &committed, |t| {
        build_round0_extra_traces(params, kind, &row_evals, &thetas, mask_claim, t)
    })?;

    let alpha0 = sample_uniform71(tr, b"akita71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; 3] = core::array::from_fn(|t| sample_deg2_71(tr, b"akita71/jl_gamma", &[t as u8]));
    let fold_pub = AkitaFoldPublic {
        params,
        kind,
        root: &state.root,
        u_v: &u_v,
        c_rows: &c_rows,
        h_duals: &h_duals,
    };
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) = fold_pub.aggregated_lane(&alpha0, &gammas0, &ws0, &jl0.trace_elems, padded_len);
    let outer_lab = prove_after_round0_jl(crs, plan, tr, committed, jl0, lane0, rhs0, None)?;

    Ok(AkitaProof {
        kind,
        weight,
        sumcheck_msgs,
        sumcheck_p4,
        sumcheck_final,
        row_evals,
        u_v,
        row_fold_nonce,
        outer_lab,
    })
}
