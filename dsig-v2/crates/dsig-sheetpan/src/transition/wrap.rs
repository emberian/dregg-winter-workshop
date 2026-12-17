//! SDW1 freezes the two-stage PCS input to a future recursive verifier.
//! The native verifier authenticates both canopies. The folded circuit
//! consumes SDW1 in full.
#[path = "wrap/successor.rs"]
pub mod successor;
#[path = "wrap/transcript.rs"]
pub mod transcript;

// Reserve 256 rows at the front of the shared tree for the opening transcript.
#[cfg(test)]
const TREE_BASE: usize = 256;
const PREFIX_TREE_BASE: usize = 2304;
pub(super) const COMPACT_TREE_BASE: usize = 3100;
#[cfg(test)]
fn depths(compact: bool) -> [usize; 3] {
    if compact { [6, 3, 3] } else { DEPTHS }
}

/// The opening parameters of a key whose table has `bit_vars` variables:
/// 27 for a registration whose keys verify one child, 28 for one whose
/// keys verify up to two. Both keep the ThreeStage rate and work budget
/// and end in the same 13-bit final codeword, so the transform and the
/// lookup that read it have one shape. The wider table folds once more
/// in its second stage.
pub(in crate::transition::join) fn compact_params(bit_vars: usize) -> Result<BinPcsParams, String> {
    let folds = match bit_vars {
        27 => vec![6, 3, 3],
        28 => vec![6, 4, 3],
        _ => return Err("unsupported compact table width".into()),
    };
    BinPcsParams::new_with_schedule(bit_vars, 4, folds, 9, BinTarget::Classical128, 22)
        .map_err(reason)
}

/// Where a key keeps the Keccak rows of the openings it verifies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::transition::join) struct Rows {
    /// Instances of the key's one KeccakCo.
    pub instances: usize,
    /// First row of the leaf and path hashes. The transcripts and the
    /// program's own hashes lie below it.
    pub base: usize,
}

/// The rows of a key with Keccak segment `tree` that verifies openings
/// under `p`. An 8,192-row segment holds one opening above a fixed base.
/// A 16,384-row segment holds one opening per child slot of the layout at
/// its top, each of `PathLayout::rows` rows.
pub(in crate::transition::join) fn rows(
    layout: &dsig_slab::Layout,
    tree: dsig_slab::SegId,
    p: &BinPcsParams,
) -> Result<Rows, String> {
    let instances = layout
        .segments()
        .get(tree.0)
        .map(|_| layout.word_range(tree).len() / 64)
        .ok_or("missing Keccak segment")?;
    let base = match (p.bit_vars, instances) {
        (29, 8192) => PREFIX_TREE_BASE,
        // The same rows for the one 29-variable opening, at the top.
        (29, 16384) => instances - (8192 - PREFIX_TREE_BASE),
        (27, 8192) => COMPACT_TREE_BASE,
        (28, 16384) => {
            let slots = 1 + usize::from(layout.id(successor::SECOND).is_some());
            let each = authenticated::PathLayout::rows(p)?;
            instances
                .checked_sub(slots * each)
                .ok_or("opening rows exceed the Keccak segment")?
        }
        _ => return Err("unsupported Keccak rows".into()),
    };
    Ok(Rows { instances, base })
}

// Static registration shared by routing, hashes, expansion and arithmetic.
// The compiler checks this whole shape against the selected PCS profile.
#[cfg(test)]
const DRAWS: usize = 87;
#[cfg(test)]
const DEPTHS: [usize; 3] = [6, 4, 4];
#[cfg(test)]
const HEIGHTS: [usize; 3] = [21, 17, 13];
#[cfg(test)]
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

use super::*;
use crate::circuit_layout::CANOPY_LEAVES;
use dsig_binfield::{merkle::bin_canopy_root, pcs::BinPcsParams};

pub(super) const LABEL: &[u8] = b"dsig-sheetpan/wrap-input/v1";
pub(super) const MAGIC: &[u8; 4] = b"SDW1";

#[path = "wrap/sumcheck.rs"]
pub mod sumcheck;

#[path = "wrap/opening.rs"]
pub mod opening;

pub fn params() -> Result<BinPcsParams, StepError> {
    BinPcsParams::new_with_schedule(29, 3, vec![7, 4], 12, BinTarget::Classical128, 20)
        .map_err(|_| StepError::Codec)
}

pub(super) fn read(r: &mut Reader<'_>, op: &SlabOpening) -> Result<(), StepError> {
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
    Ok(())
}
