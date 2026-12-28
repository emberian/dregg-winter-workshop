//! Rows that authenticate the ThreeStage PCS opening inside a verifier
//! circuit: per child slot the paths of the trees it authenticates and the
//! folds of their fibers. The prefix supplies the aligned state, commitment
//! root and evaluation claim. In one opening of several tables every slot
//! authenticates its own table's stage-0 tree at the one set of draws, and
//! the first slot the later trees of the combined word.
use super::pieces::{Rows as Pieces, schedule};
use super::{
    branch, fold_arith, leaves, pathdata, selector, sumcheck, transcript::Ports, twiddle,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{
    BinPcsParams, BinPcsProof,
    pcs::{OpenedFibers, TreeOpening},
};
use dsig_slab::{Layout, SegId};

pub(super) const SEGMENTS: [(&str, usize); 4] = [
    ("route", 18),
    ("branches", 20),
    ("affine", 24),
    ("twiddles", 18),
];
use super::Rows;
use super::successor::{Names, SLOTS};
#[cfg(test)]
use super::{DRAWS, HEIGHTS, INSTANCES, TREE_BASE};

/// Registered parameters fix every row before assigning a witness.
/// Hash the packed base payload or all five limbs of each extension.
/// Each payload is followed by the address and sponge padding.
#[derive(Clone, Copy)]
pub(super) struct PathLayout {
    pub heights: [usize; 3],
    pub depths: [usize; 3],
    pub widths: [usize; 3],
    pub last: [usize; 3],
    pub draws: usize,
    pub compact: bool,
    /// Instances of the shared Keccak segment.
    pub instances: usize,
    /// First row of this opening's leaf hashes. Its path hashes follow.
    pub base: usize,
    /// First row of any opening: the transcripts end below it.
    pub limit: usize,
    /// The segments of this opening's child slot.
    pub names: &'static Names,
    /// First of this opening's 128 rows in the shared reads segment.
    pub reads: usize,
    /// How many of the opening's trees, from stage 0, this slot
    /// authenticates: all three, or the first alone when the later stages
    /// belong to another slot of the same opening.
    pub trees: usize,
    /// Slot variables of a draw's lane in the slot's fiber segment: eight
    /// in a 24-variable segment, and seven in the 23-variable one of a
    /// slot that authenticates the first tree alone.
    pub slot_vars: usize,
}

impl PathLayout {
    #[cfg(test)]
    pub fn new(compact: bool) -> Self {
        let heights = if compact { [19, 16, 13] } else { HEIGHTS };
        let depths = super::depths(compact);
        let rows = Rows {
            instances: INSTANCES,
            base: TREE_BASE,
        };
        Self::build(heights, depths, DRAWS, compact, rows, 0, 3)
    }

    /// The first slot's whole opening of a table of `bit_vars` variables.
    #[cfg(test)]
    pub fn registered(bit_vars: usize) -> Self {
        let rows = Rows {
            instances: INSTANCES,
            base: TREE_BASE,
        };
        Self::for_params(&super::compact_params(bit_vars).unwrap(), rows, 0, 3).unwrap()
    }

    /// Word variables of a draw's lane in the slot's fiber segment.
    pub fn stride(self) -> usize {
        self.slot_vars + 3
    }

    /// The rows of the first `trees` trees of the opening in child slot
    /// `slot`, from row `rows.base` on.
    pub fn for_params(
        p: &BinPcsParams,
        rows: Rows,
        slot: usize,
        trees: usize,
    ) -> Result<Self, String> {
        let depths: [usize; 3] = p
            .fold_schedule
            .as_slice()
            .try_into()
            .map_err(|_| "expected three PCS folds")?;
        let heights = p
            .stage_leaf_bits()
            .try_into()
            .map_err(|_| "expected three PCS heights")?;
        if slot >= SLOTS.len() || !(1..=3).contains(&trees) {
            return Err("no such child slot".into());
        }
        Ok(Self::build(heights, depths, p.queries, p.bit_vars != 29, rows, slot, trees))
    }

    /// Keccak rows of the first `trees` trees of one opening under `p`:
    /// the leaf blocks and the path nodes of every draw.
    pub fn rows(p: &BinPcsParams, trees: usize) -> Result<usize, String> {
        let rows = Rows {
            instances: 0,
            base: 0,
        };
        Ok(Self::for_params(p, rows, 0, trees)?.extent())
    }

    // The leaf blocks and path nodes of the trees this slot authenticates.
    fn extent(self) -> usize {
        let heights: usize = self.heights[..self.trees].iter().sum();
        self.draws * (self.last[self.trees - 1] + 1 + heights)
    }

    fn build(
        heights: [usize; 3],
        depths: [usize; 3],
        draws: usize,
        compact: bool,
        rows: Rows,
        slot: usize,
        trees: usize,
    ) -> Self {
        let widths = [1 << depths[0], 5 << depths[1], 5 << depths[2]];
        let mut blocks = 0;
        let last = widths.map(|width| {
            blocks += (width + 1) / leaves::RATE + 1;
            blocks - 1
        });
        Self {
            heights,
            depths,
            widths,
            last,
            draws,
            compact,
            instances: rows.instances,
            base: rows.base,
            limit: rows.base,
            names: &SLOTS[slot],
            reads: 128 * slot,
            trees,
            slot_vars: fold_arith::SLOT_VARS,
        }
    }

    /// The transcripts end below the opening rows, and this opening's
    /// rows end inside the segment.
    fn fits(self, calls: usize) -> bool {
        calls <= self.limit && self.extent() <= self.instances.saturating_sub(self.base)
    }
}

/// What a slot's payloads and paths are assigned from.
pub(super) enum Source<'a> {
    /// A registration compile: no witness.
    Blank,
    /// The slot's own opening.
    Own(&'a BinPcsProof),
    /// One table of an opening of several: the opening of its stage-0
    /// tree and, for the slot that authenticates the later trees, their
    /// fibers with the folded symbols put back and their openings.
    Shared(
        &'a TreeOpening,
        Option<(&'a OpenedFibers, &'a [TreeOpening])>,
    ),
}

/// One slot's part of an opening.
pub(super) struct Slot {
    pub index: usize,
    /// The trees it authenticates, from stage 0.
    pub trees: usize,
    /// Rows between the first opening row of the key (`Rows::base`) and
    /// this slot's first.
    pub offset: usize,
    /// The segment and word of its table's root.
    pub root: (SegId, usize),
    /// The segment holding the draws' fold coordinates. A slot that
    /// authenticates every tree computes them in its own.
    pub twiddles: SegId,
    /// In one opening of several tables, the slot of this slot's fiber
    /// segment that holds the combination of every table's stage-0 fold.
    pub combined: Option<usize>,
    /// Whether `spec.dynamic_positions` holds this opening's pins: the
    /// state, the roots and the claim of an opening of one table.
    pub pinned: bool,
}

/// The authenticated paths and fiber folds of `slot`, for the opening
/// whose stream is `t`: the draws, the fold coins and the inner roots are
/// read from the stream's data segment by `Dsig.Sheetpan.Route.route`
/// (`Dsig.Sheetpan.RouteSound.route_sound`).
pub(super) fn wire(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    p: &BinPcsParams,
    source: Source<'_>,
    t: &Ports,
    slot: &Slot,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let mut shape =
        PathLayout::for_params(p, super::rows(layout, tree, p)?, slot.index, slot.trees)?;
    shape.base += slot.offset;
    let heights = shape.heights;
    if !shape.compact {
        return Err("expected a compact opening".into());
    }
    let expected = super::compact_params(p.bit_vars)?;
    if *p != expected
        || p.queries != shape.draws
        || p.fold_schedule != shape.depths
        || p.stage_leaf_bits() != heights
    {
        return Err("unregistered directed opening shape".into());
    }
    let calls = spec.transcript.as_ref().map_or(t.calls, |rec| rec.t_calls);
    if !shape.fits(calls) || t.folds.len() != p.total_folds() || t.raw_queries.len() != shape.draws
    {
        return Err("invalid ThreeStage ports".into());
    }
    let whole = slot.trees == heights.len();
    let id = |s: &str| layout.id(s).unwrap();
    let route = id(shape.names.route);
    let affine = id(shape.names.affine);
    // A draw's lane has 256 slots in a 24-variable fiber segment and 128
    // in a 23-variable one, which holds the first tree's fibers alone.
    shape.slot_vars = match (layout.segment(affine).vars, whole) {
        (24, _) => fold_arith::SLOT_VARS,
        (23, false) if slot.trees == 1 => fold_arith::SLOT_VARS - 1,
        _ => return Err("fiber segment width".into()),
    };
    let stride = shape.stride();
    let data = layout.word_range(t.seg).start;
    if slot.pinned {
        // Drop only the inner roots. Each is absorbed in the transcript
        // and constrained against the corresponding tree at all draws.
        let inner = (0..2).flat_map(|i| {
            let off = data + t.inner_root_word + 8 * i;
            off..off + 6
        });
        let prefix = (data + t.state_word..data + t.state_word + 25)
            .chain(data + t.root_word..data + t.root_word + 6);
        let claim = (0..p.bit_vars)
            .flat_map(|i| {
                let start = data + sumcheck::POINT_WORD + 8 * i;
                start..start + 5
            })
            .chain(data + sumcheck::VALUE_WORD..data + sumcheck::VALUE_WORD + 5);
        if spec.dynamic_positions.len() != 43 + (p.bit_vars + 1) * 5
            || !spec.dynamic_positions[..31].iter().copied().eq(prefix)
            || !spec.dynamic_positions[43..].iter().copied().eq(claim)
            || !spec.dynamic_positions[31..43].iter().copied().eq(inner)
        {
            return Err("unexpected root pin layout".into());
        }
        spec.dynamic_positions.drain(31..43);
    }
    // The last stage's folds go to the read ports from the slot that has them.
    let reads = if whole { id("reads") } else { t.seg };
    let ps = [
        shape.draws,
        t.query_word,
        t.alpha_word,
        t.beta_word,
        t.inner_root_word,
        slot.root.1,
        stride,
        slot.trees,
        8 * shape.reads,
        schedule(&shape)?,
    ];
    Pieces::Route.install(&ps, layout, &[t.seg, route, affine, reads, slot.root.0], words, spec)?;
    let paths = match source {
        Source::Blank => pathdata::dummy(shape),
        Source::Own(proof) => {
            pathdata::build(layout, words, p, proof, &t.raw_queries, &t.folds, shape)?
        }
        Source::Shared(base, later) => {
            pathdata::fill(layout, words, p, base, later, &t.raw_queries, shape)?
        }
    };
    leaves::build(layout, words, spec, shape)?;
    branch::build(layout, words, spec, &paths, shape)?;
    if whole {
        twiddle::build_for(layout, words, spec, shape)?;
    }
    fold_arith::build_for(layout, words, spec, &t.folds, slot.twiddles, shape)?;
    if whole {
        selector::build_for(layout, words, spec, shape, slot.combined)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_reservation_matches_both_registered_profiles() {
        for (compact, heights, last, room) in [
            (false, [21, 17, 13], [3, 8, 13], 2537),
            (true, [19, 16, 13], [3, 6, 9], 3146),
        ] {
            let shape = PathLayout::new(compact);
            assert_eq!(shape.heights, heights);
            assert_eq!(shape.last, last);
            let at = |base| PathLayout {
                base,
                limit: base,
                ..shape
            };
            assert!(at(room).fits(room));
            assert!(!at(room + 1).fits(room));
            assert!(!at(room).fits(room + 1));
        }
    }

}
