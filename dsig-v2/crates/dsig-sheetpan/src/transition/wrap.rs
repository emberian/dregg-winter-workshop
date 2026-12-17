//! SDW1 freezes the two-stage PCS input to a future recursive verifier.
//! The native verifier authenticates both canopies before returning the
//! public query replay. The folded circuit consumes SDW1 in full.
#[path = "wrap/successor.rs"]
pub mod successor;
#[path = "wrap/transcript.rs"]
pub mod transcript;

// Reserve 256 rows at the front of the shared tree for the opening transcript.
const TREE_BASE: usize = 256;
const PREFIX_TREE_BASE: usize = 2304;
pub(super) const COMPACT_TREE_BASE: usize = 3100;
fn depths(compact: bool) -> [usize; 3] {
    if compact { [6, 3, 3] } else { DEPTHS }
}
pub(in crate::transition::join) fn compact_params() -> Result<BinPcsParams, String> {
    BinPcsParams::new_with_schedule(27, 4, depths(true).to_vec(), 9, BinTarget::Classical128, 22)
        .map_err(reason)
}
fn tree_base(spec: &crate::unified::UnifiedStepSpec) -> usize {
    if spec.transcript.is_some() {
        if spec.fft_gkr.as_ref().is_some_and(|f| f.total_folds == 12) {
            COMPACT_TREE_BASE
        } else {
            PREFIX_TREE_BASE
        }
    } else {
        TREE_BASE
    }
}

// Static registration shared by routing, hashes, expansion and arithmetic.
// The compiler checks this whole shape against the selected PCS profile.
#[cfg(test)]
const DRAWS: usize = 87;
const DEPTHS: [usize; 3] = [6, 4, 4];
#[cfg(test)]
const HEIGHTS: [usize; 3] = [21, 17, 13];
const INSTANCES: usize = 8192;

#[path = "wrap/authenticated.rs"]
pub mod authenticated;
#[path = "wrap/branch.rs"]
mod branch;
#[path = "wrap/fold_arith.rs"]
mod fold_arith;
#[path = "wrap/leaves.rs"]
mod leaves;
#[path = "wrap/pathdata.rs"]
mod pathdata;
#[path = "wrap/selector.rs"]
mod selector;
#[path = "wrap/twiddle.rs"]
mod twiddle;
#[path = "wrap/weight_cost.rs"]
pub(super) mod weight_cost;

use super::*;
use crate::circuit_layout::CANOPY_LEAVES;
use dsig_binfield::{BinDigest, merkle::bin_canopy_root, pcs::BinPcsParams};

pub(super) const LABEL: &[u8] = b"dsig-sheetpan/wrap-input/v1";
pub(super) const MAGIC: &[u8; 4] = b"SDW1";
type Trees = [Vec<BinDigest>; 2];

#[path = "wrap/sumcheck.rs"]
pub mod sumcheck;

#[path = "wrap/opening.rs"]
pub mod opening;

pub fn params() -> Result<BinPcsParams, StepError> {
    BinPcsParams::new_with_schedule(29, 3, vec![7, 4], 12, BinTarget::Classical128, 20)
        .map_err(|_| StepError::Codec)
}

pub struct Replay {
    /// Public diagnostic input to the PCS arithmetic and transcript tests.
    pub aligned_state: [u64; 25],
    pub claim: Claim,
    pub opening: SlabOpening,
    pub canopies: Trees,
    pub folds: Vec<(BinExt, BinExt)>,
    pub raw_queries: Vec<u64>,
}

pub(super) fn read(r: &mut Reader<'_>, op: &SlabOpening) -> Result<Trees, StepError> {
    let mut next = || r.digests(CANOPY_LEAVES).ok_or(StepError::Codec);
    let trees = [next()?, next()?];
    let [inner] = op.pcs.inner_roots.as_slice() else {
        return Err(StepError::Codec);
    };
    if op.batch.is_some()
        || bin_canopy_root(0, 19, &trees[0]) != Some(op.commitment.root)
        || bin_canopy_root(1, 15, &trees[1]) != Some(*inner)
    {
        return Err(StepError::Verifier("invalid wrap opening or canopy".into()));
    }
    Ok(trees)
}

pub(super) fn replay(
    mut t: BinTranscript,
    mut end: BinTranscript,
    opening: SlabOpening,
    canopies: Trees,
    claim: Claim,
) -> Result<Replay, StepError> {
    let p = &opening.pcs;
    t.align();
    let aligned_state = *t.state();
    t.absorb_ext(b"binpcs/lanes", &p.lane_evals[0]);
    t.challenge_ext();
    t.challenge_ext();
    let mut folds = Vec::new();
    for (i, m) in p.sumcheck.iter().enumerate() {
        if i == 11 {
            t.absorb_ext(b"binpcs/final", &p.final_coeffs);
        }
        t.absorb_ext(b"binpcs/sumcheck", m);
        if i < 11 {
            t.absorb_ext(b"binpcs/fold_terms", &p.fold_terms[i]);
            folds.push((t.challenge_ext(), t.challenge_ext()));
            if i == 6 {
                t.absorb_digest(b"binpcs/inner_root", &p.inner_roots[0]);
            }
        } else {
            t.challenge_ext();
        }
    }
    t.absorb_word(b"binpcs/pow", p.pow_nonce);
    t.draw_word();
    let raw_queries = (0..params()?.queries).map(|_| t.draw_word()).collect();
    if t.challenge_ext() != end.challenge_ext() {
        return Err(StepError::Verifier("wrap replay mismatch".into()));
    }
    Ok(Replay {
        aligned_state,
        claim,
        opening,
        canopies,
        folds,
        raw_queries,
    })
}
