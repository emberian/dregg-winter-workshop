//! Exact setup replay for ordinary MLE openings. No responses from the prover
//! are taken on trust. Only the verifier can construct a pending decision.
use alloc::vec::Vec;
use core::mem::size_of;

use super::{OuterLab71Params, OuterLab71VerifyError, ColumnKind, TailError};
use crate::outer_lab::{commit_mat, decode_final, fold_lane_only};
use crate::ring71::{Ring71Acc, Ring71Coeff, Ring71Ntt, dot71};
use dsig_field::par;

type Weights = [Vec<Ring71Ntt>; 3];

pub(crate) struct Trace {
    pub(crate) initial: Weights,
    pub(crate) weights: Vec<Weights>,
    pub(crate) folds: Vec<Vec<Ring71Ntt>>,
    pub(crate) residual: Ring71Coeff,
    pub(crate) expected_t: Vec<Ring71Coeff>,
}

/// An incomplete verification tied to the original verifier's parameters.
/// This is local state. It has no trusted wire representation.
#[must_use = "verification is incomplete until decide succeeds"]
pub struct PendingSetup<'p> {
    params: &'p OuterLab71Params,
    packed: &'p [u8],
    kind: ColumnKind,
    pub(super) trace: Trace,
}

fn project(mat: &[Vec<Ring71Ntt>], weights: &[Ring71Ntt], cols: usize) -> Vec<Ring71Ntt> {
    assert_eq!(mat.len(), weights.len());
    par::map_range(cols, 8, |j| {
        let mut acc = Ring71Acc::ZERO;
        for (row, w) in mat.iter().zip(weights) {
            acc.add_assign(&row[j].mul(w));
        }
        acc.reduce().to_ntt()
    })
}

impl<'p> PendingSetup<'p> {
    pub(super) fn new(params: &'p OuterLab71Params, kind: ColumnKind, packed: &'p [u8]) -> Self {
        Self {
            params,
            packed,
            kind,
            trace: Trace {
                initial: Default::default(),
                weights: Vec::new(),
                folds: Vec::new(),
                residual: Ring71Coeff::ZERO,
                expected_t: Vec::new(),
            },
        }
    }

    /// Number of setup ring entries evaluated by the decision, including final A.
    pub fn matrix_terms(&self) -> usize {
        let s = &self.params.shape;
        let (plan, _) = self.params.lab_for(self.kind);
        s.kappa_1 * self.kind.limb_count() * s.n_col
            + s.kappa_0 * s.len_root_witness()
            + s.kappa_v * s.len_gv()
            + plan
                .rounds
                .iter()
                .map(|r| r.rank_a * r.bw + r.rank_o * (r.len_t_digits() + r.len_h_digits()))
                .sum::<usize>()
    }

    /// Inline state and owned vector capacities, excluding borrowed setup, proof and allocator overhead.
    pub fn state_bytes(&self) -> usize {
        fn heap<T>(v: &Vec<T>) -> usize {
            v.capacity() * size_of::<T>()
        }
        let t = &self.trace;
        size_of::<Self>()
            + heap(&t.weights)
            + heap(&t.folds)
            + heap(&t.expected_t)
            + t.initial
                .iter()
                .chain(t.weights.iter().flatten())
                .chain(&t.folds)
                .map(heap)
                .sum::<usize>()
    }

    /// Reconstruct the omitted linear lane and check both terminal equations.
    pub fn decide(self) -> Result<(), OuterLab71VerifyError> {
        let p = self.params;
        let s = &p.shape;
        let (plan, crs) = p.lab_for(self.kind);
        let t = self.trace;
        let [a, b, bv] = t.initial;
        let mut lane = project(&p.a_ntt, &a, self.kind.limb_count() * s.n_col);
        lane.extend(project(&p.b_ntt, &b, s.len_root_witness()));
        lane.extend(project(&p.bv_ntt, &bv, s.len_gv()));
        for (i, rp) in plan.rounds.iter().enumerate() {
            let matrices = &crs.rounds[i];
            lane.resize(rp.arity * rp.bw, Ring71Ntt::ZERO);
            lane = fold_lane_only(&lane, rp.bw, &t.folds[i]);
            if i + 1 == plan.rounds.len() {
                // Reuse the exact proof bytes already checked by the inner verifier.
                let z = decode_final(rp, self.packed).map_err(OuterLab71VerifyError::Tail)?;
                if dot71(&lane, &z) != t.residual {
                    return Err(OuterLab71VerifyError::Tail(TailError::LinearLane));
                }
                if commit_mat(&matrices.a_mat, &z) != t.expected_t {
                    return Err(OuterLab71VerifyError::Tail(TailError::AjtaiCommitment));
                }
                return Ok(());
            }
            // The previous folded lane has weight one. New A terms overlay
            // its prefix, while the two digit blocks occupy disjoint suffixes.
            let [wa, wt, wh] = &t.weights[i];
            for (x, y) in lane.iter_mut().zip(project(&matrices.a_mat, wa, rp.bw)) {
                *x = x.add(&y);
            }
            if rp.commit_t {
                lane.extend(project(&matrices.b_t_mat, wt, rp.len_t_digits()));
            }
            if rp.commit_h {
                lane.extend(project(&matrices.b_h_mat, wh, rp.len_h_digits()));
            }
        }
        Err(OuterLab71VerifyError::Shape)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commit::{commit_bits_packed, commit_fp};
    use crate::prover::prove_open;
    use crate::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};
    use crate::verifier::{verify_open, verify_open_deferred};
    use alloc::vec;
    use dsig_field::{rng::SplitMix64, transcript::Transcript};
    use crate::ring71::SecurityTier;

    #[test]
    fn agrees_across_column_kinds() {
        let nv = 14;
        let mut p = OuterLab71Params::setup_for_tier(nv, SecurityTier::Everyday80, [42; 32]).unwrap();
        let mut rng = SplitMix64::new(127);
        let point: Vec<_> = (0..nv).map(|_| rng.ext5()).collect();
        let n = p.shape.num_rings();
        for kind in [ColumnKind::Bit, ColumnKind::Ternary, ColumnKind::GeneralFp] {
            let st = match kind {
                ColumnKind::Bit => commit_bits_packed(&p, &vec![0x5555; n], [3; 32]),
                ColumnKind::GeneralFp => commit_fp(
                    &p,
                    &(0..1 << nv).map(|_| rng.fp()).collect::<Vec<_>>(),
                    [4; 32],
                ),
                ColumnKind::Ternary => {
                    commit_ternary_packed(
                        &p,
                        &PackedTernaryTile {
                            rows: 1,
                            cols: 1 << nv,
                            num_rings_padded: n,
                            pos_words: vec![1; n],
                            neg_words: vec![2; n],
                        },
                        [5; 32],
                    )
                    .0
                }
            };
            let fresh = || Transcript::new(b"split-setup");
            let (v, pf) = prove_open(&p, &st, &point, &mut fresh()).unwrap();
            let root = st.root;
            let mut direct = fresh();
            verify_open(&p, &root, &point, v, kind, None, &pf, &mut direct).unwrap();
            let mut inner = fresh();
            let pending =
                verify_open_deferred(&p, &root, &point, v, kind, None, &pf, &mut inner).unwrap();
            assert_eq!(direct.challenge_bytes32(), inner.challenge_bytes32());
            pending.decide().unwrap();
            assert!(matches!(
                verify_open_deferred(&p, &root, &point[1..], v, kind, None, &pf, &mut fresh()),
                Err(OuterLab71VerifyError::Shape)
            ));
            if kind == ColumnKind::Bit {
                let split = || {
                    verify_open_deferred(&p, &root, &point, v, kind, None, &pf, &mut fresh())
                        .unwrap()
                };
                let mut first = split();
                first.trace.residual = first.trace.residual.add(&Ring71Coeff::one());
                assert_eq!(
                    first.decide(),
                    Err(OuterLab71VerifyError::Tail(TailError::LinearLane))
                );
                let mut second = split();
                second.trace.expected_t[0] = second.trace.expected_t[0].add(&Ring71Coeff::one());
                assert_eq!(
                    second.decide(),
                    Err(OuterLab71VerifyError::Tail(TailError::AjtaiCommitment))
                );
            }
            if kind == ColumnKind::GeneralFp {
                // Force the transcript pass to run without any matrix entries.
                // This deliberately incomplete setup is never used to decide.
                p.a_ntt.clear();
                p.b_ntt.clear();
                p.bv_ntt.clear();
                for m in &mut p.lab_crs_fp.as_mut().unwrap().rounds {
                    m.a_mat.clear();
                    m.b_t_mat.clear();
                    m.b_h_mat.clear();
                }
                let _unfinished =
                    verify_open_deferred(&p, &root, &point, v, kind, None, &pf, &mut fresh())
                        .unwrap();
            }
        }
    }
}
