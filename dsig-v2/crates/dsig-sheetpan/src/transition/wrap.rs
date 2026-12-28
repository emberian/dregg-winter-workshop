//! The in-circuit verification of a child's opening by a cycle key: its
//! registered parameters ([`compact_params`]), the opening's transcript,
//! sumchecks and authenticated paths, and the key ([`opening::Key`]) that
//! proves and verifies a node.
#[path = "wrap/successor.rs"]
pub(crate) mod successor;
#[path = "wrap/transcript.rs"]
pub(crate) mod transcript;

// Reserve 256 rows at the front of the shared tree for the opening transcript.
#[cfg(test)]
const TREE_BASE: usize = 256;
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
pub(in crate::transition) fn compact_params(bit_vars: usize) -> Result<BinPcsParams, String> {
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
pub(in crate::transition) struct Rows {
    /// Instances of the key's one KeccakCo.
    pub instances: usize,
    /// First row of the leaf and path hashes. The transcripts and the
    /// program's own hashes lie below it.
    pub base: usize,
}

/// The rows of a key with Keccak segment `tree` that verifies openings
/// under `p`. An 8,192-row segment holds one opening above a fixed base.
/// A 16,384-row segment holds, at its top, the openings of the key of the
/// layout that takes the most rows: an opening per child slot whose
/// segments hold a whole one, or one opening of every slot's table, which
/// is a whole opening's rows and one tree's for each further slot.
pub(in crate::transition) fn rows(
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
        (27, 8192) => COMPACT_TREE_BASE,
        (28, 16384) => {
            let whole = authenticated::PathLayout::rows(p, 3)?;
            let single = authenticated::PathLayout::rows(p, 1)?;
            // A slot holds a whole opening when its fiber segment has
            // the lanes of all three trees.
            let (mut slots, mut closed) = (0, 0);
            for names in &successor::SLOTS {
                if let Some(fibers) = layout.id(names.affine) {
                    slots += 1;
                    closed += usize::from(layout.segment(fibers).vars == 24);
                }
            }
            let pooled = if slots > 1 { whole + (slots - 1) * single } else { 0 };
            instances
                .checked_sub((closed * whole).max(pooled))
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
pub(crate) mod authenticated;
#[path = "wrap/branch.rs"]
mod branch;
#[path = "wrap/fold_arith.rs"]
mod fold_arith;
#[path = "wrap/leaves.rs"]
mod leaves;
#[path = "wrap/pathdata.rs"]
mod pathdata;
#[path = "wrap/pieces.rs"]
mod pieces;
#[path = "wrap/selector.rs"]
mod selector;
#[path = "wrap/twiddle.rs"]
mod twiddle;

use super::*;
use dsig_binfield::{BinTarget, pcs::BinPcsParams};

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

#[path = "wrap/sumcheck.rs"]
pub(crate) mod sumcheck;

#[path = "wrap/opening.rs"]
pub(crate) mod opening;

/// The `[7, 4]` schedule of the opening that
/// [`crate::gadgets::wrap_fiber`] authenticates.
pub fn params() -> Result<BinPcsParams, StepError> {
    BinPcsParams::new_with_schedule(29, 3, vec![7, 4], 12, BinTarget::Classical128, 20)
        .map_err(|_| StepError::Codec)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEAN: &str = include_str!("../../../../lean/Dsig/Spine/SheetpanIvcBridge.lean");

    fn line(p: &BinPcsParams) -> String {
        assert_eq!(p.target, BinTarget::Classical128);
        let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
        format!(
            "binpcs n={} target=c rate={} folds={} final={} pow={} theta={} m={} D={} q={} k={}",
            p.bit_vars,
            p.log_inv_rate,
            folds.join(","),
            p.final_vars,
            p.pow_bits,
            p.agreement,
            p.mca_m,
            p.mca_d,
            p.queries,
            p.challenge_rounds(),
        )
    }

    /// The openings the recursion's keys verify children at are the rows Lean pins and proves
    /// (`Dsig.Spine.recursionRows`, `recursionRows_check`): the same shape, witness, query count
    /// and challenge rounds, in the order of `recursionRows`.
    #[test]
    fn params_are_the_lean_recursion_rows() {
        let lean: Vec<&str> = LEAN.lines().map(str::trim).map(|l| l.trim_start_matches("info: ")).filter(|l| l.starts_with("binpcs ")).collect();
        let rust = [compact_params(27).unwrap(), compact_params(28).unwrap(), params().unwrap()].map(|p| line(&p));
        assert_eq!(lean, rust);
    }
}
