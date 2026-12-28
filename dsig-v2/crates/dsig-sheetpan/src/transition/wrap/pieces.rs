//! The Lean-authored rows of a child's opening (`lake exe sheetpan-opening`),
//! laid out over a child slot's segments.
use super::authenticated::PathLayout;
use crate::lean_piece::{Template, install_with};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

/// A template of `dsig-v2/lean/SheetpanOpening.lean`.
#[derive(Clone, Copy)]
pub(super) enum Rows {
    /// `Dsig.Sheetpan.Fibers.points`: segments route, coordinates.
    Points,
    /// `Dsig.Sheetpan.Fibers.folds`: segments coordinates, fibers.
    Folds,
    /// `Dsig.Sheetpan.Fibers.select`: segments route, fibers.
    Select,
    /// `Dsig.Sheetpan.Route.route`: segments data, route, fibers, reads, root.
    Route,
    /// `Dsig.Sheetpan.Paths.paths` of the first tree and of all three:
    /// segments route, branches, tree.
    PathsOne,
    PathsAll,
    /// `Dsig.Sheetpan.Leaves.leaves` of the first tree and of all three:
    /// segments route, fibers, tree.
    LeavesOne,
    LeavesAll,
    /// `Dsig.Sheetpan.FinalValue.value`: segment data.
    FinalValue,
    /// `Dsig.Sheetpan.Weight.weight`: segments weight, coins, point.
    Weight,
    /// `Dsig.Sheetpan.Sigma.sigma`: segments data, tape, alpha.
    Sigma,
    /// `Dsig.Sheetpan.RingCoeffs.coefficients`: segment data.
    RingCoeffs,
    /// `Dsig.Sheetpan.Pool.head`: segments the data of every table.
    PoolHead,
    /// `Dsig.Sheetpan.Pool.last`: segment data.
    PoolLast,
    /// `Dsig.Sheetpan.Pool.weightIn`: segments weight, data.
    PoolWeight,
    /// `Dsig.Sheetpan.Pool.fibers`: segments the fibers of every table, then
    /// the index weights'.
    PoolFibers,
}

impl Rows {
    /// Register the rows at parameters `ps` over `segs` and assign the
    /// cells they define.
    pub(super) fn install(
        self,
        ps: &[usize],
        layout: &Layout,
        segs: &[SegId],
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> Result<(), String> {
        static CACHE: [OnceLock<Result<Template, String>>; 16] = [const { OnceLock::new() }; 16];
        let bytes: &[u8] = match self {
            Self::Points => include_bytes!("../../../descriptors/fiber_points.spg"),
            Self::Folds => include_bytes!("../../../descriptors/fiber_folds.spg"),
            Self::Select => include_bytes!("../../../descriptors/fiber_select.spg"),
            Self::Route => include_bytes!("../../../descriptors/opening_route.spg"),
            Self::PathsOne => include_bytes!("../../../descriptors/opening_paths_one.spg"),
            Self::PathsAll => include_bytes!("../../../descriptors/opening_paths_all.spg"),
            Self::LeavesOne => include_bytes!("../../../descriptors/opening_leaves_one.spg"),
            Self::LeavesAll => include_bytes!("../../../descriptors/opening_leaves_all.spg"),
            Self::FinalValue => include_bytes!("../../../descriptors/opening_final_value.spg"),
            Self::Weight => include_bytes!("../../../descriptors/opening_weight.spg"),
            Self::Sigma => include_bytes!("../../../descriptors/opening_sigma.spg"),
            Self::RingCoeffs => include_bytes!("../../../descriptors/opening_ring_coeffs.spg"),
            Self::PoolHead => include_bytes!("../../../descriptors/pool_head.spg"),
            Self::PoolLast => include_bytes!("../../../descriptors/pool_last.spg"),
            Self::PoolWeight => include_bytes!("../../../descriptors/pool_weight.spg"),
            Self::PoolFibers => include_bytes!("../../../descriptors/pool_fibers.spg"),
        };
        let ps: Vec<u64> = ps.iter().map(|&p| p as u64).collect();
        install_with(&CACHE[self as usize], bytes, &ps, layout, segs, words, spec)
    }
}

/// The number by which the templates name a registered fold schedule
/// (`Dsig.Sheetpan.Fibers.Sched.of`).
pub(super) fn schedule(shape: &PathLayout) -> Result<usize, String> {
    match shape.depths {
        [6, 3, 3] => Ok(0),
        [6, 4, 3] => Ok(1),
        _ => Err("unregistered fold schedule".into()),
    }
}
