//! Multi-tier `Akita` + `LaBRADOR` PCS opening proof and prover (`prover.rs`).
//!
//! `Akita` and `LaBRADOR` are binding, not hiding: openings reveal information about the committed
//! vector beyond the claimed evaluation unless the caller pairs them with an MLWE-style mask.

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval_base};
use dsig_field::transcript::Transcript;

use crate::challenge::sample_uniform_ring;
use crate::commit::{AkitaCommitment, AkitaProverState};
use crate::fold_rel::{AkitaFoldPublic, build_superneo_shared_poly, limb_weights};
use crate::labrador::{LIN_LANES, LabradorProof, labrador_commit, prove_labrador};
use crate::params::{AkitaParams, COMMIT_WIRE_BYTES, ColumnKind, DECOMP_BITS, SIS_RANK};
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt, decompose_balanced_into, dot_ring_ntt};
use crate::sumcheck::{
    Deg3RoundMsg, FOLD_LANES, OpeningTerms, Subring4Chal, ZeroCheck, eval_e4_ring, prove_opening_sumcheck,
};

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
    pub tier0_e4: Vec<[Ext5; 4]>,
    pub t2_folded: [AkitaCommitment; FOLD_LANES],
    pub tier1_e4: [Vec<[Ext5; 4]>; FOLD_LANES],
    pub t1_folded: [AkitaCommitment; FOLD_LANES],
    pub eval_rings: [[Ring64Ntt; 3]; FOLD_LANES],
    pub labrador: LabradorProof,
}

impl AkitaProof {
    /// Serialized size in bytes.
    pub fn wire_bytes(&self) -> usize {
        let sc_bytes = (self.sumcheck_msgs.len() * 3 + self.sumcheck_p4.len() + 1) * EXT_BYTES;
        let weight_bytes = if self.weight.is_some() { 16 } else { 0 };
        let t0_bytes = self.tier0_e4.len() * 4 * EXT_BYTES;
        let t1_bytes: usize = self.tier1_e4.iter().map(|v| v.len() * 4 * EXT_BYTES).sum();
        let commits_bytes = 2 * FOLD_LANES * COMMIT_WIRE_BYTES;
        let eval_ring_bytes = 3 * FOLD_LANES * RING_WIRE_BYTES;
        1 + weight_bytes + sc_bytes + t0_bytes + t1_bytes + commits_bytes + eval_ring_bytes + self.labrador.wire_bytes()
    }
}

/// Binds the public parameters, the column kind, the commitment and the point (shared by prover and verifier).
pub(crate) fn absorb_open_header(
    tr: &mut Transcript,
    params: &AkitaParams,
    kind: ColumnKind,
    root: &AkitaCommitment,
    point: &[Ext5],
) {
    tr.absorb(b"akita/params", &params.transcript_descriptor());
    tr.absorb(b"akita/kind", &[kind.tag()]);
    tr.absorb(b"akita/root", &root.to_wire_bytes());
    tr.absorb_ext(b"akita/point", point);
}

/// Opening-sumcheck coefficients, drawn after the evaluation and weight claims are absorbed.
pub(crate) fn sample_opening_terms(
    tr: &mut Transcript,
    kind: ColumnKind,
    num_vars: usize,
) -> (OpeningTerms, Vec<Ext5>) {
    match kind {
        ColumnKind::GeneralFp => (
            OpeningTerms { c_sq: Ext5::ZERO, c_eval: Ext5::ONE, c_zero: Ext5::ZERO, zero: ZeroCheck::None },
            Vec::new(),
        ),
        ColumnKind::Bit | ColumnKind::Ternary => {
            let c_sq = tr.challenge_ext();
            let c_eval = tr.challenge_ext();
            let c_zero = tr.challenge_ext();
            let tau = tr.challenge_exts(num_vars);
            let zero = if kind == ColumnKind::Bit { ZeroCheck::Bool } else { ZeroCheck::Trit };
            (OpeningTerms { c_sq, c_eval, c_zero, zero }, tau)
        }
    }
}

pub(crate) fn sub4_label(ln: usize, idx: usize, tier: u8) -> [u8; 9] {
    let mut out = [0u8; 9];
    out[0] = tier;
    out[1..5].copy_from_slice(&(ln as u32).to_le_bytes());
    out[5..].copy_from_slice(&(idx as u32).to_le_bytes());
    out
}

pub(crate) fn sample_fold_chals(tr: &mut Transcript, dim: usize, tier: u8) -> [Vec<Subring4Chal>; FOLD_LANES] {
    core::array::from_fn(|ln| (0..dim).map(|i| Subring4Chal::sample(tr, &sub4_label(ln, i, tier))).collect())
}

pub(crate) fn agg_label(k: usize) -> [u8; 4] {
    (k as u32).to_le_bytes()
}

/// Binds the public parameters, the column kind and the commitment for a linear-form opening.
/// The form itself is not absorbed: the caller's transcript must already determine it.
pub(crate) fn absorb_linear_header(tr: &mut Transcript, params: &AkitaParams, kind: ColumnKind, root: &AkitaCommitment) {
    tr.absorb(b"akita/params", &params.transcript_descriptor());
    tr.absorb(b"akita/kind", &[kind.tag()]);
    tr.absorb(b"akita/root", &root.to_wire_bytes());
    tr.absorb(b"akita/linear-form", &[]);
}

/// Open the committed column at `point`: proves `f(point) = v` for the returned `v`.
pub fn prove_open(
    params: &AkitaParams,
    state: &AkitaProverState,
    point: &[Ext5],
    tr: &mut Transcript,
) -> (Ext5, AkitaProof) {
    assert_eq!(point.len(), params.shape.num_vars);
    assert!(params.shape.supports(state.kind));
    absorb_open_header(tr, params, state.kind, &state.root, point);
    let v_claim = mle_eval_base(&state.evals, point);
    (v_claim, prove_open_after_header(params, state, eq_table(point), v_claim, tr))
}

/// Open a public linear form of the committed column: proves `sum_x weights[x] f(x) = v` for the
/// returned `v` (`weights.len() == N`, hypercube order). [`prove_open`] is the case
/// `weights = eq(point, .)`.
///
/// `weights` is not absorbed. The transcript `tr` must already bind everything `weights` is
/// computed from, and the verifier must evaluate the multilinear extension of the same table at
/// the sumcheck point ([`crate::verifier::verify_open_linear`]).
pub fn prove_open_linear(
    params: &AkitaParams,
    state: &AkitaProverState,
    weights: Vec<Ext5>,
    tr: &mut Transcript,
) -> (Ext5, AkitaProof) {
    assert_eq!(weights.len(), params.shape.num_scalars());
    assert!(params.shape.supports(state.kind));
    absorb_linear_header(tr, params, state.kind, &state.root);
    let v_claim = par::fold_range(
        weights.len(),
        4096,
        || Ext5::ZERO,
        |acc, x| if state.evals[x] == Fp::ZERO { acc } else { acc + weights[x].mul_base(state.evals[x]) },
        |a, b| a + b,
    );
    (v_claim, prove_open_after_header(params, state, weights, v_claim, tr))
}

fn prove_open_after_header(
    params: &AkitaParams,
    state: &AkitaProverState,
    weights: Vec<Ext5>,
    v_claim: Ext5,
    tr: &mut Transcript,
) -> AkitaProof {
    let shape = params.shape;
    let kind = state.kind;
    let (d0, d1, d2) = (shape.d0, shape.d1, shape.d2);
    debug_assert!(d1 == 1 << shape.l1 && d2 == 1 << shape.l2);
    let gw = kind.limb_count();

    tr.absorb_ext(b"akita/v_claim", &[v_claim]);
    let weight = kind.has_weight_claim().then(|| {
        state.evals.iter().filter(|&&v| v != Fp::ZERO).count() as u128
    });
    if let Some(wt) = weight {
        tr.absorb(b"akita/weight", &wt.to_le_bytes());
    }

    // Phase 1: reduce `f(point)` (and the weight / range claims) to `f(z*)`.
    let (terms, tau) = sample_opening_terms(tr, kind, shape.num_vars);
    let eq_tau = if tau.is_empty() { Vec::new() } else { eq_table(&tau) };
    let (sumcheck_msgs, sumcheck_p4, z_star, sumcheck_final) =
        prove_opening_sumcheck(tr, &state.evals, weights, eq_tau, &terms);
    tr.absorb_ext(b"akita/sc_final", &[sumcheck_final]);

    // Phase 2: 3-tier `Akita` Subring4 folding at `z*`.
    let e_lo: [Ext5; RING_DIM] = eq_table(&z_star[..6]).try_into().unwrap();
    let e_2 = eq_table(&z_star[6..6 + shape.l2]);
    let e_1 = eq_table(&z_star[6 + shape.l2..6 + shape.l2 + shape.l1]);
    let limb_w = limb_weights(kind);

    let slice_e4: Vec<[Ext5; 4]> = par::map_range(d0 * d1, 1, |s| {
        let mut acc = [Ext5::ZERO; 4];
        for l in 0..gw {
            for i2 in 0..d2 {
                let r_e4 = eval_e4_ring(&e_lo, &state.leaf_limbs[s][l * d2 + i2]);
                let scale = limb_w[l] * e_2[i2];
                for a in 0..4 {
                    acc[a] += scale * r_e4[a];
                }
            }
        }
        acc
    });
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
    let c0 = sample_fold_chals(tr, d0, 0);
    let c0_ntt: Vec<Vec<Ring64Ntt>> =
        c0.iter().map(|v| v.iter().map(|c| c.to_ring_coeff().to_ntt()).collect()).collect();

    let t2_folded: [AkitaCommitment; FOLD_LANES] = core::array::from_fn(|ln| {
        let mut acc = [Ring64Ntt::ZERO; SIS_RANK];
        for i0 in 0..d0 {
            for r in 0..SIS_RANK {
                acc[r] = acc[r].add(&state.tier2[i0][r].mul(&c0_ntt[ln][i0]));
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
    for lane in &tier1_e4 {
        for e4 in lane {
            tr.absorb_ext(b"akita/t1_e4", e4);
        }
    }
    let c1 = sample_fold_chals(tr, d1, 1);
    let c1_ntt: Vec<Vec<Ring64Ntt>> =
        c1.iter().map(|v| v.iter().map(|c| c.to_ring_coeff().to_ntt()).collect()).collect();

    // Folded tier-1 vectors `z1_ln` and leaf vectors `w_ln`.
    let raw_u1_len = shape.raw_u1_len();
    let raw_leaf = gw * d2;
    let k1 = shape.z1_limbs();
    let kw = shape.leaf_fold_limbs(kind);
    let tier1_decomp_ntt: Vec<Vec<Ring64Ntt>> =
        state.tier1_decomp.iter().map(|v| v.iter().map(Ring64Coeff::to_ntt).collect()).collect();
    let leaf_ntt: Vec<Vec<Ring64Ntt>> = par::map_range(d0 * d1, 1, |s| {
        state.leaf_limbs[s][..raw_leaf].iter().map(Ring64Coeff::to_ntt).collect()
    });

    let mut witness: Vec<Ring64Coeff> = state.tier2_decomp.clone();
    witness.reserve(shape.labrador_witness_len(kind) - witness.len());
    for ln in 0..FOLD_LANES {
        let z1: Vec<Ring64Coeff> = par::map_range(raw_u1_len, 64, |j| {
            let mut acc = Ring64Ntt::ZERO;
            for i0 in 0..d0 {
                acc = acc.add(&tier1_decomp_ntt[i0][j].mul(&c0_ntt[ln][i0]));
            }
            acc.to_coeff()
        });
        debug_assert!(z1.iter().all(|r| r.norm_inf() as u128 <= shape.z1_inf_bound()));
        for r in &z1 {
            let start = witness.len();
            witness.resize(start + k1, Ring64Coeff::ZERO);
            decompose_balanced_into(r, DECOMP_BITS, &mut witness[start..]);
        }
    }
    let mut t1_folded = [AkitaCommitment::ZERO; FOLD_LANES];
    let mut w_raw_ntt: Vec<Vec<Ring64Ntt>> = Vec::with_capacity(FOLD_LANES);
    for ln in 0..FOLD_LANES {
        let weights: Vec<Ring64Ntt> = (0..d0 * d1)
            .map(|s| c0_ntt[ln][s >> shape.l1].mul(&c1_ntt[ln][s & (d1 - 1)]))
            .collect();
        let mut acc_t1 = [Ring64Ntt::ZERO; SIS_RANK];
        for (s, wt) in weights.iter().enumerate() {
            for r in 0..SIS_RANK {
                acc_t1[r] = acc_t1[r].add(&state.tier1[s][r].mul(wt));
            }
        }
        t1_folded[ln] = AkitaCommitment(acc_t1);
        let w_ntt: Vec<Ring64Ntt> = par::map_range(raw_leaf, 64, |j| {
            let mut acc = [0u128; RING_DIM];
            for (s, wt) in weights.iter().enumerate() {
                let leaf = &leaf_ntt[s][j];
                for slot in 0..RING_DIM {
                    acc[slot] += wt.0[slot].value() as u128 * leaf.0[slot].value() as u128;
                }
                // Each product is `< p^2 < 2^122`; reduce before 64 of them can overflow `u128`.
                if s % 32 == 31 {
                    for v in acc.iter_mut() {
                        *v = Fp::from_u128(*v).value() as u128;
                    }
                }
            }
            Ring64Ntt(acc.map(Fp::from_u128))
        });
        w_raw_ntt.push(w_ntt);
    }
    for c in &t1_folded {
        tr.absorb(b"akita/t1_fold", &c.to_wire_bytes());
    }
    let thetas: [[Fp; 5]; 3] = core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge_fp()));
    let h_polys: [Vec<Ring64Ntt>; 3] =
        core::array::from_fn(|s| build_superneo_shared_poly(&e_lo, &e_2, &limb_w, &thetas[s]));
    let eval_rings: [[Ring64Ntt; 3]; FOLD_LANES] =
        core::array::from_fn(|ln| core::array::from_fn(|s| dot_ring_ntt(&h_polys[s], &w_raw_ntt[ln])));
    for lane in &eval_rings {
        for er in lane {
            tr.absorb(b"akita/eval_ring", &er.to_wire_bytes());
        }
    }
    for w_ntt in &w_raw_ntt {
        let start = witness.len();
        witness.resize(start + raw_leaf * kw, Ring64Coeff::ZERO);
        let mut per_ring: Vec<&mut [Ring64Coeff]> = witness[start..].chunks_exact_mut(kw).collect();
        par::for_each_chunk_mut(&mut per_ring, 64, |off, part| {
            for (q, digits) in part.iter_mut().enumerate() {
                let c = w_ntt[off + q].to_coeff();
                debug_assert!(c.norm_inf() as u128 <= shape.leaf_fold_inf_bound(kind));
                decompose_balanced_into(&c, DECOMP_BITS, digits);
            }
        });
    }
    debug_assert_eq!(witness.len(), shape.labrador_witness_len(kind));

    // Phase 3: commit the whole `LaBRADOR` witness before the aggregation challenges.
    let committed = labrador_commit(&params.labrador_crs, tr, &witness);
    let fold_pub = AkitaFoldPublic {
        params,
        kind,
        root: &state.root,
        t2_folded: &t2_folded,
        t1_folded: &t1_folded,
        c0: &c0,
        c1: &c1,
        e_lo: &e_lo,
        e_2: &e_2,
        thetas: &thetas,
        eval_rings: &eval_rings,
    };
    let alphas: [Ring64Ntt; LIN_LANES] = core::array::from_fn(|k| sample_uniform_ring(tr, &agg_label(k)));
    let mut lanes_rhs: Vec<(Vec<Ring64Ntt>, Ring64Ntt)> =
        par::map_range(LIN_LANES, 1, |k| fold_pub.aggregated_lane(&alphas[k]));
    let (l2, r2) = lanes_rhs.pop().unwrap();
    let (l1, r1) = lanes_rhs.pop().unwrap();
    let (l0, r0) = lanes_rhs.pop().unwrap();
    let labrador = prove_labrador(&params.labrador_crs, tr, committed, [l0, l1, l2], [r0, r1, r2]);

    AkitaProof {
        kind,
        weight,
        sumcheck_msgs,
        sumcheck_p4,
        sumcheck_final,
        tier0_e4,
        t2_folded,
        tier1_e4,
        t1_folded,
        eval_rings,
        labrador,
    }
}
