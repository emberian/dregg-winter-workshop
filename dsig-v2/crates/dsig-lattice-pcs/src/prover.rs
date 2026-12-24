//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS prover (`prover.rs`).

mod packed_z;

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval_base};
use dsig_field::transcript::WordChannel;

use crate::commit::{OuterLab71Commitment, OuterLab71MaskedProverState, OuterLab71ProverState, PackedWitness};
use crate::fastbool::{
    FastBoolParams, FastBoolProjectionProof, forward_fp_exact, forward_packed_bits,
    sample_fastbool_lambda,
};
use crate::fold_rel::{
    OuterLab71FoldPublic, BridgeMaskClaim, build_eval_duals, build_round0_extra_traces, limb_weights,
};
use crate::jl::ProveError;
use crate::outer_lab::{
    OuterLabProof, commit_round0, prove_after_round0_jl, prove_round0_jl, rings_l2_sq,
};
use crate::params::{OuterLab71Params, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::ring71::{
    CHAL71_MAX_TRIALS, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt,
    SecurityTier, decompose_balanced71_into, dot71, sample_chal71_for_tier, sample_deg2_71,
    sample_uniform71,
};
use crate::sumcheck::{
    OpeningSumcheckMsgs, OpeningTerms, OpeningWeights, WeightBlocks, ZeroCheck, expand_factored, fastbool_point_eq_k,
    prepare_block_bits, prepare_factored_bits, prepare_factored_ternary, prepare_point_eq_bits,
    prepare_point_eq_ternary, prove_opening_sumcheck,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLab71Proof {
    pub kind: ColumnKind,
    /// Exact `sum_x w(x)^2` (the Hamming weight), present iff `kind.has_weight_claim()`.
    pub weight: Option<u128>,
    /// `FastBool` (`ePrint 2026/3264`) 5-layer ternary Kronecker projection `(retry, y[160])`,
    /// present iff `kind == ColumnKind::Bit`.
    pub fastbool_proj: Option<FastBoolProjectionProof>,
    /// MSB-first opening sumcheck round messages (`Deg2` for `Bit`/`GeneralFp`, `Deg4` for `Ternary`).
    pub sumcheck_msgs: OpeningSumcheckMsgs,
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

impl OuterLab71Proof {
    /// Serialized size in bytes.
    pub fn wire_bytes(&self) -> usize {
        let weight_bytes = if self.weight.is_some() { 16 } else { 0 };
        let fb_bytes = if self.fastbool_proj.is_some() { FastBoolProjectionProof::WIRE_BYTES } else { 0 };
        let sc_bytes = self.sumcheck_msgs.wire_bytes() + EXT_BYTES;
        let row_bytes = self.row_evals.len() * EXT_BYTES;
        let uv_bytes = self.u_v.len() * RING71_WIRE_BYTES;
        1 + weight_bytes + fb_bytes + sc_bytes + row_bytes + uv_bytes + 1 + self.outer_lab.wire_bytes()
    }
}

/// Binds the public parameters, column kind, commitment, and point.
pub(crate) fn absorb_open_header<T: WordChannel>(
    tr: &mut T,
    params: &OuterLab71Params,
    kind: ColumnKind,
    root: &OuterLab71Commitment,
    point: &[Ext5],
) {
    tr.absorb_bytes(b"outerlab71/params", &params.transcript_descriptor());
    tr.absorb_bytes(b"outerlab71/kind", &[kind.tag()]);
    tr.absorb_bytes(b"outerlab71/root", &root.to_wire_bytes());
    tr.absorb_field(b"outerlab71/point", point);
}

/// A public multilinear weight function. Its transcript encoding must determine every weight.
/// Structured forms may encode their defining parameters and evaluate without expanding a table.
pub trait LinearForm {
    fn num_weights(&self) -> usize;
    fn absorb<T: WordChannel>(&self, tr: &mut T);
    fn weights(&self) -> Vec<Ext5>;
    fn weight_at(&self, z: &[Ext5]) -> Ext5;

    /// Optional factored weights: terms `(lo_j, hi_j)`, all of one split, with
    /// `W(x_lo, x_hi) = Σ_j hi_j[x_hi] * lo_j[x_lo]` (`x = x_hi · |lo| + x_lo`), so packed-word
    /// openings never expand an `N`-entry dense weight vector.
    fn factored_weights(&self) -> Option<Vec<(Vec<Ext5>, Vec<Ext5>)>> {
        None
    }

    /// Optional weights made a block at a time, for a form whose factors would be tables of `N` entries.
    /// The opening of a packed bit column takes these first.
    fn weight_blocks(&self) -> Option<WeightBlocks<'_>> {
        None
    }
}

impl LinearForm for [Ext5] {
    fn num_weights(&self) -> usize {
        self.len()
    }
    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_field(b"outerlab71/dense-weights", self);
    }
    fn weights(&self) -> Vec<Ext5> {
        self.to_vec()
    }
    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        dsig_field::poly::mle_eval(self, z)
    }
}

/// Binds the public parameters, column kind, and commitment for a linear-form opening.
pub(crate) fn absorb_linear_header<T: WordChannel>(
    tr: &mut T,
    params: &OuterLab71Params,
    kind: ColumnKind,
    root: &OuterLab71Commitment,
    form: &(impl LinearForm + ?Sized),
    mask: Option<BridgeMaskClaim<'_>>,
) {
    tr.absorb_bytes(b"outerlab71/params", &params.transcript_descriptor());
    tr.absorb_bytes(b"outerlab71/kind", &[kind.tag()]);
    tr.absorb_bytes(b"outerlab71/root", &root.to_wire_bytes());
    tr.absorb_bytes(b"outerlab71/linear-form/v2", &[]);
    form.absorb(tr);
    if let Some(mask) = mask {
        tr.absorb_field(b"outerlab71/mask-weights", mask.eta_powers);
        tr.absorb_field(b"outerlab71/mask-value", &[mask.mask_eval]);
    }
}

/// Opening-sumcheck coefficients, drawn after the evaluation, weight, and (for `Bit`) `FastBool`
/// projection claims are absorbed.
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
        ColumnKind::Bit => {
            let c_sq = tr.challenge::<Ext5>();
            let c_eval = tr.challenge::<Ext5>();
            let c_zero = tr.challenge::<Ext5>();
            (OpeningTerms { c_sq, c_eval, c_zero, zero: ZeroCheck::FastBool }, Vec::new())
        }
        ColumnKind::Ternary => {
            let c_sq = tr.challenge::<Ext5>();
            let c_eval = tr.challenge::<Ext5>();
            let c_zero = tr.challenge::<Ext5>();
            let tau = (0..num_vars).map(|_| tr.challenge::<Ext5>()).collect();
            (OpeningTerms { c_sq, c_eval, c_zero, zero: ZeroCheck::Trit }, tau)
        }
    }
}

pub(crate) fn sample_row_fold_chals<T: WordChannel>(tr: &mut T, m_rows: usize, tier: SecurityTier) -> Vec<Ring71Ntt> {
    (0..m_rows)
        .map(|i| sample_chal71_for_tier(tr, b"outerlab71/row-fold", &(i as u32).to_le_bytes(), tier).to_ntt())
        .collect()
}

/// Open the committed column at `point`: proves `f(point) = v` for the returned `v`.
pub fn prove_open<T: WordChannel + Clone>(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    point: &[Ext5],
    tr: &mut T,
) -> Result<(Ext5, OuterLab71Proof), ProveError> {
    let m = params.shape.num_vars;
    assert_eq!(point.len(), m);
    assert!(params.shape.supports(state.kind));
    assert_eq!(params.shape.mask_counts, 0);
    absorb_open_header(tr, params, state.kind, &state.root, point);

    // Compute `v_claim` and factored weights in a single packed-word pass (0 `N`-sized `eq_table`!).
    let (v_claim, weights) = match (state.kind, &state.packed) {
        (ColumnKind::Bit, PackedWitness::Bits(words)) => {
            let fb_params = FastBoolParams::for_num_vars(m).expect("OuterLab71Shape num_vars in 12..=28");
            let k = fastbool_point_eq_k(m, fb_params.upper_vars());
            prepare_point_eq_bits(words, point, k)
        }
        (ColumnKind::Ternary, PackedWitness::Ternary { pos, neg }) => {
            prepare_point_eq_ternary(pos, neg, point)
        }
        _ => (mle_eval_base(&state.evals, point), OpeningWeights::PointEq(point)),
    };
    Ok((v_claim, prove_open_after_header(params, state, weights, v_claim, None, tr)?))
}

/// `sum_x w[x] f(x)` over the committed column `f`, read off its packed words where it has them.
fn dot_column(state: &OuterLab71ProverState, w: &[Ext5]) -> Ext5 {
    let signed = |words: &[u64]| {
        assert_eq!(64 * words.len(), w.len());
        par::fold_range(
            words.len(),
            64,
            || Ext5::ZERO,
            |mut acc, i| {
                let mut bits = words[i];
                while bits != 0 {
                    acc += w[64 * i + bits.trailing_zeros() as usize];
                    bits &= bits - 1;
                }
                acc
            },
            |a, b| a + b,
        )
    };
    match &state.packed {
        PackedWitness::Bits(words) => signed(words),
        PackedWitness::Ternary { pos, neg } => signed(pos) - signed(neg),
        PackedWitness::None => {
            assert_eq!(state.evals.len(), w.len());
            par::fold_range(
                w.len(),
                4096,
                || Ext5::ZERO,
                |acc, x| if state.evals[x] == Fp::ZERO { acc } else { acc + w[x].mul_base(state.evals[x]) },
                |a, b| a + b,
            )
        }
    }
}

/// Open a public linear form of the committed column: proves `sum_x weights[x] f(x) = v`.
pub fn prove_open_linear<T: WordChannel + Clone>(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    form: &(impl LinearForm + ?Sized),
    tr: &mut T,
) -> Result<(Ext5, OuterLab71Proof), ProveError> {
    assert_eq!(params.shape.mask_counts, 0);
    prove_open_linear_with_mask_ref(params, state, form, None, tr)
}

/// Open a public linear form together with a blinded bridge mask evaluation claim
/// (`sum_idx eta_powers[idx] * mask[idx] == mask_eval`, with `mask` committed inside `root`).
///
/// Consumes `state` by value so the commitment's one-time parity mask cannot be reused across two
/// openings.
pub fn prove_open_linear_with_mask<T: WordChannel + Clone>(
    params: &OuterLab71Params,
    state: OuterLab71MaskedProverState,
    form: &(impl LinearForm + ?Sized),
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<(Ext5, OuterLab71Proof), ProveError> {
    prove_open_linear_with_mask_ref(params, &state.state, form, mask_claim, tr)
}

impl OuterLab71MaskedProverState {
    /// Atomically consume this commitment state to build the blinded bridge linear form from its
    /// private one-time `mask_raw` and immediately produce its single `Ring71` opening proof.
    pub fn open_once<Ctx, T: WordChannel + Clone, F, X, E>(
        self,
        params: &OuterLab71Params,
        ctx: &mut Ctx,
        build: impl FnOnce(&[i64], &mut Ctx) -> Result<(F, Vec<Ext5>, Ext5, X), E>,
        transcript: impl FnOnce(&mut Ctx) -> &mut T,
    ) -> Result<(OuterLab71Commitment, Ext5, OuterLab71Proof, X), Result<E, ProveError>>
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
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    form: &(impl LinearForm + ?Sized),
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<(Ext5, OuterLab71Proof), ProveError> {
    assert_eq!(form.num_weights(), params.shape.num_scalars());
    assert!(params.shape.supports(state.kind));
    assert_eq!(mask_claim.is_some(), params.shape.mask_counts > 0);
    assert!(mask_claim.is_none_or(|m| m.eta_powers.len() == params.shape.mask_counts));
    absorb_linear_header(tr, params, state.kind, &state.root, form, mask_claim);

    let blocks = match &state.packed {
        PackedWitness::Bits(words) => form.weight_blocks().map(|fill| (words, fill)),
        _ => None,
    };
    let (v_claim, weights) = if let Some((words, fill)) = blocks {
        let fb_params = FastBoolParams::for_num_vars(params.shape.num_vars).expect("OuterLab71Shape num_vars in 12..=28");
        prepare_block_bits(words, fb_params.upper_vars(), fill)
    } else if let Some(terms) = form.factored_weights() {
        assert!(!terms.is_empty() && terms.iter().all(|(lo, hi)| lo.len() * hi.len() == form.num_weights()));
        // Packed slices are whole words: `|lo|` a multiple of 64.
        let word_slices = terms[0].0.len().is_multiple_of(64);
        match &state.packed {
            PackedWitness::Bits(words) if word_slices => prepare_factored_bits(words, terms),
            PackedWitness::Ternary { pos, neg } if word_slices => prepare_factored_ternary(pos, neg, terms),
            _ => {
                let full = expand_factored(terms.iter().map(|(lo, hi)| (&lo[..], &hi[..])));
                (dot_column(state, &full), OpeningWeights::Dense(full))
            }
        }
    } else {
        let w = form.weights();
        (dot_column(state, &w), OpeningWeights::Dense(w))
    };
    Ok((v_claim, prove_open_after_header(params, state, weights, v_claim, mask_claim, tr)?))
}

fn prove_open_after_header<T: WordChannel + Clone>(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    weights: OpeningWeights<'_>,
    v_claim: Ext5,
    mask_claim: Option<BridgeMaskClaim<'_>>,
    tr: &mut T,
) -> Result<OuterLab71Proof, ProveError> {
    let s = &params.shape;
    let kind = state.kind;
    let (m_rows, n_col) = (s.m_rows, s.n_col);
    let gw = kind.limb_count();
    let row_rings = gw * n_col;

    tr.absorb_field(b"outerlab71/v_claim", &[v_claim]);
    let weight = kind.has_weight_claim().then(|| match &state.packed {
        PackedWitness::Bits(words) => words.iter().map(|w| w.count_ones() as u128).sum(),
        PackedWitness::Ternary { pos, neg } => pos
            .iter()
            .zip(neg)
            .map(|(p, n)| (p.count_ones() + n.count_ones()) as u128)
            .sum(),
        PackedWitness::None => state.evals.iter().filter(|&&v| v != Fp::ZERO).count() as u128,
    });
    if let Some(wt) = weight {
        tr.absorb_words(b"outerlab71/weight", &[wt as u64, (wt >> 64) as u64]);
    }

    // Phase 1: `FastBool` 5-layer ternary projection (for `Bit`) + MSB-first opening sumcheck.
    let (fastbool_fwd, fastbool_lambda) = if kind == ColumnKind::Bit {
        let fb_params = FastBoolParams::for_num_vars(s.num_vars).expect("OuterLab71Shape num_vars in 12..=28");
        let fwd = match &state.packed {
            PackedWitness::Bits(words) => forward_packed_bits(fb_params, words, tr),
            _ => forward_fp_exact(fb_params, &state.evals, tr),
        };
        let lambda = sample_fastbool_lambda(tr);
        (Some(fwd), Some(lambda))
    } else {
        (None, None)
    };

    let (terms, tau) = sample_opening_terms(tr, kind, s.num_vars);
    let fb_ref = fastbool_fwd.as_ref().zip(fastbool_lambda.as_ref());
    // A column kept as bit planes: a ternary one's are disjoint, a bit
    // table's has no negative plane. Everything below reads the planes, so
    // no word becomes a ring element of 70 coefficients.
    let compact: Option<(&[u64], Option<&[u64]>)> = match &state.packed {
        PackedWitness::Bits(words) if state.evals.is_empty() => {
            assert_eq!(kind, ColumnKind::Bit);
            assert_eq!(words.len(), s.num_rings());
            Some((words, None))
        }
        PackedWitness::Ternary { pos, neg } if state.evals.is_empty() => {
            assert_eq!(kind, ColumnKind::Ternary);
            assert_eq!(tau.len(), s.num_vars);
            assert_eq!(pos.len(), s.num_rings());
            assert_eq!(neg.len(), s.num_rings());
            Some((pos, Some(neg)))
        }
        _ => None,
    };
    let (sumcheck_msgs, z_star, sumcheck_final) = if let Some((pos, Some(neg))) = compact {
        crate::sumcheck::prove_ternary_packed(tr, pos, neg, weights, &terms, &tau)
    } else {
        prove_opening_sumcheck(tr, &state.evals, &state.packed, weights, &terms, fb_ref, &tau)
    };
    let fastbool_proj = fastbool_fwd.map(|f| f.proof);
    tr.absorb_field(b"outerlab71/sc_final", &[sumcheck_final]);

    // Phase 2: 2-tier `Ring71` row evaluation reduction at `z*`.
    let e_lo: [Ext5; LEAF_SCALARS_PER_RING] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_col = eq_table(&z_star[6..6 + s.l_col]);
    let limb_w = limb_weights(kind);

    // For a row of bit planes, transpose the column contraction. A[k] =
    // sum_j e_col[j] * entry[j,k] is enough for both the scalar evaluation
    // and all three dual products below. At most 2^28 canonical terms per
    // coordinate fit in 89 bits. Zero padding never contributes.
    let collapsed = compact.map(|(pos, neg)| {
        par::map_range(m_rows, 1, |row| {
            let mut sums = [[0u128; 5]; LEAF_SCALARS_PER_RING];
            for (col, &weight) in e_col.iter().enumerate() {
                let idx = row * n_col + col;
                for (mut bits, value) in [(pos[idx], weight), (neg.map_or(0, |n| n[idx]), -weight)] {
                    let coordinates = value.to_raw_u64s();
                    while bits != 0 {
                        let dst = &mut sums[bits.trailing_zeros() as usize];
                        bits &= bits - 1;
                        for c in 0..5 {
                            dst[c] = dst[c].wrapping_add(coordinates[c] as u128);
                        }
                    }
                }
            }
            sums.map(|v| Ext5(v.map(Fp::from_u128)))
        })
    });
    let row_evals: Vec<Ext5> = par::map_range(m_rows, 1, |row| {
        if let Some(rows) = &collapsed {
            return rows[row].iter().zip(&e_lo).map(|(&a, &e)| a * e).sum();
        }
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
    tr.absorb_field(b"outerlab71/row_evals", &row_evals);

    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge::<Fp>()));
    let h_duals = build_eval_duals(&e_lo, &e_col, &limb_w, &thetas);

    // The compact path never allocates a CRT image of the leaf matrix.
    // H_s is base-field linear in the column weight. Expand it on the
    // five coordinate vectors, padding to eight for build_eval_duals.
    // Then sum_j H_s(e_j) * W_j = sum_c H_s(b_c) * A_c as Ring71
    // elements (not just equal traces). Keep the original h_duals above
    // for the verifier-facing aggregated lane.
    let leaf_ntt: Vec<Vec<Ring71Ntt>> = if compact.is_some() {
        Vec::new()
    } else {
        par::map_range(m_rows, 1, |row| {
            state.leaf_limbs[row][..row_rings].iter().map(Ring71Coeff::to_ntt).collect()
        })
    };
    let basis_duals = collapsed.as_ref().map(|_| {
        let mut basis = [Ext5::ZERO; 8];
        for (c, unit) in basis[..5].iter_mut().enumerate() {
            unit.0[c] = Fp::ONE;
        }
        build_eval_duals(&e_lo, &basis, &[Ext5::ONE], &thetas)
    });
    let v_rings: Vec<Ring71Coeff> = par::map_range(m_rows, 1, |row| {
        if let (Some(rows), Some(duals)) = (&collapsed, &basis_duals) {
            let images: [Ring71Ntt; 5] = core::array::from_fn(|c| {
                let mut ring = Ring71Coeff::ZERO;
                for (coefficient, value) in ring.0.iter_mut().zip(&rows[row]) {
                    *coefficient = value.0[c];
                }
                ring.to_ntt()
            });
            return core::array::from_fn::<_, 3, _>(|i| dot71(&duals[i][..5], &images));
        }
        core::array::from_fn(|i| dot71(&h_duals[i], &leaf_ntt[row]))
    })
    .into_iter()
    .flatten()
    .collect();
    drop(collapsed);

    let mut g_v = vec![Ring71Coeff::ZERO; s.len_gv()];
    for (idx, v) in v_rings.iter().enumerate() {
        decompose_balanced71_into(v, s.b_v, &mut g_v[idx * s.d_v..(idx + 1) * s.d_v]);
    }
    let g_v_ntt: Vec<Ring71Ntt> = par::map_range(g_v.len(), 32, |i| g_v[i].to_ntt());
    let u_v: Vec<Ring71Coeff> = par::map_range(s.kappa_v, 1, |r| dot71(&params.bv_ntt[r], &g_v_ntt));
    for e in &u_v {
        tr.absorb_bytes(b"outerlab71/u_v", &e.to_wire_bytes());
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
        cand_tr.absorb_bytes(b"outerlab71/row-fold-nonce", &[cand_nonce]);
        let cand_c_rows = sample_row_fold_chals(&mut cand_tr, m_rows, s.tier);
        let cand_z: Vec<Ring71Coeff> = if let Some((pos, neg)) = compact {
            packed_z::fold(&cand_c_rows, pos, neg, n_col)
        } else {
            par::map_range(row_rings, 32, |j| {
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
            })
        };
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

    let alpha0 = sample_uniform71(tr, b"outerlab71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; 3] = core::array::from_fn(|t| sample_deg2_71(tr, b"outerlab71/jl_gamma", &[t as u8]));
    let fold_pub = OuterLab71FoldPublic {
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

    Ok(OuterLab71Proof {
        kind,
        weight,
        fastbool_proj,
        sumcheck_msgs,
        sumcheck_final,
        row_evals,
        u_v,
        row_fold_nonce,
        outer_lab,
    })
}
