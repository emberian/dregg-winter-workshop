//! The counted crank meter of the Solana slab verifier.
//!
//! A counted crank ([`crate::slab::Crank::Counted`]) carries a compute budget. The verifier charges
//! each unit of work it does a price from [`METER`] (an equality-table parent, a weight row by its
//! term count, a run of `SLIR` template rows by their work, a whole fixed sub-step) and starts a
//! unit, or the next sub-step, only while the counted total plus that unit's price stays within
//! the budget. The first unit of a crank always runs, so every crank advances the stage. Nothing
//! reads the transaction's compute meter: the count is a function of the key, the proof and the
//! stage, so a crank does the same work on every validator.
//!
//! The prices are Lean's (`Dsig.Cost.Solana.meter` and `meterS128` in `dsig-v2/lean/Dsig/Cost/Solana.lean`, which prints each in a
//! `solmeter` line); `tests/lean_sol_meter.rs` holds these tables equal to them. A program built with the `meter-log` feature logs
//! what each sub-step was charged beside the validator's own meter, and the LiteSVM tests print it under `SVM_LOGS`; that comparison
//! is what a price is set from.

/// Compute-unit prices of the counted meter. Field order is the Lean structure's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeterPrices {
    /// What a counted crank passes as its budget when it is alone in its transaction.
    pub budget: u64,
    /// Every crank: instruction entry, the key's view, the stage's checks.
    pub crank: u64,
    /// Start of an equality-table sub-step; each parent the table expands; the tile factors a
    /// tiled table's first sub-step builds.
    pub eq_setup: u64,
    pub eq_parent: u64,
    pub eq_tile: u64,
    /// Start of a constant-row sub-step; each chunk of [`CONST_UNIT`] constant work units.
    pub const_setup: u64,
    pub const_chunk: u64,
    /// Start of a flat weight sub-step; each AND row, and each wiring term of the row; each
    /// five-row Keccak chi cycle, and the start of a run of them (with its closing output dot).
    pub weight_setup: u64,
    pub weight_row: u64,
    pub weight_term: u64,
    /// Each wiring term of a factored word table (a banked key with fewer flat terms than words,
    /// any layout), on top of `weight_term`.
    pub weight_sparse_term: u64,
    pub chi_cycle: u64,
    pub chi_run: u64,
    /// Start of the weight fold; each field product of the shift buckets it folds.
    pub fold_setup: u64,
    pub fold_product: u64,
    /// Start of an `SLIR` sub-step; each `SLIR` work unit ([`crate::slbc::BlockView::row_work`])
    /// of a template-row run; each constant work unit of a static block (`SLIR_ROW_WORK` a row).
    pub slir_setup: u64,
    pub slir_unit: u64,
    pub slir_static: u64,
    /// Each later static block whose constants the first one's sum covers (its scale).
    pub slir_member: u64,
    /// One closing `SLIR` sub-step: an index-bit sum, an unstrided gather or a carry-automaton cluster.
    pub slir_tail: u64,
    /// Rotation classes (blocks with one template the rotation kernel contracts together): the
    /// sub-step's start; per class each template term and each reference once; per block of the
    /// class its start and each instance of each 16-word strip it computes (an instance table
    /// costs its entries at the same price); each later block the class scan reads; the template
    /// table when it changes; the kernel when the sub-step finds it stale.
    pub rot_setup: u64,
    pub rot_term: u64,
    pub rot_ref: u64,
    pub rot_strip: u64,
    pub rot_member: u64,
    pub rot_scan: u64,
    pub rot_fill: u64,
    pub rot_kernel: u64,
    /// Whole fixed sub-steps. The `ShoutRead` steps are not measured: priced at the
    /// budget, they run only as a crank's first unit.
    pub outer: u64,
    pub shout: u64,
    pub pub_inner: u64,
    pub inner_final: u64,
    pub ring_switch: u64,
    pub bf_sumcheck: u64,
    pub bf_wfinal: u64,
    pub tree0_leaves: u64,
    pub tree0_merkle: u64,
    pub final_check: u64,
    /// An inner-tree sub-step: its start, then per entry it opens a fiber's fold and a hash
    /// for each level of the tree's height.
    pub tree_setup: u64,
    pub tree_fiber: u64,
    pub tree_level: u64,
}

/// Constant work units (`const_sum_rows`' count) per metered constant chunk.
pub const CONST_UNIT: usize = 400;
/// Equality-table parents per metered unit.
pub const EQ_UNIT: usize = 32;

/// The prices on the `Ext3` layout (Lean `Dsig.Cost.Solana.meter`).
pub const METER: MeterPrices = MeterPrices {
    budget: 1_250_000,
    crank: 6_000,
    eq_setup: 8_000,
    eq_parent: 1_030,
    eq_tile: 120_000,
    const_setup: 16_000,
    const_chunk: 30_000,
    weight_setup: 20_000,
    weight_row: 2_700,
    weight_term: 230,
    weight_sparse_term: 830,
    chi_cycle: 24_700,
    chi_run: 45_000,
    fold_setup: 85_000,
    fold_product: 1_400,
    slir_setup: 20_000,
    slir_unit: 350,
    slir_static: 125,
    slir_member: 12_000,
    slir_tail: 336_000,
    rot_setup: 86_000,
    rot_term: 172,
    rot_ref: 2_150,
    rot_strip: 1_080,
    rot_member: 32_500,
    rot_scan: 1_500,
    rot_fill: 86_000,
    rot_kernel: 300_000,
    outer: 235_000,
    shout: 1_250_000,
    pub_inner: 290_000,
    inner_final: 165_000,
    ring_switch: 530_000,
    bf_sumcheck: 775_000,
    bf_wfinal: 1_215_000,
    tree0_leaves: 890_000,
    tree0_merkle: 600_000,
    final_check: 330_000,
    tree_setup: 16_500,
    tree_fiber: 2_700,
    tree_level: 330,
};

/// The prices of [`crate::pcs::TIER_STANDARD128`], whose field is `GF(2^320)` and whose digests are two Keccaks (Lean `meterS128`).
pub const METER_S128: MeterPrices = MeterPrices {
    budget: 1_250_000,
    crank: 6_000,
    eq_setup: 18_000,
    eq_parent: 2_100,
    eq_tile: 260_000,
    const_setup: 31_000,
    const_chunk: 56_000,
    weight_setup: 40_000,
    weight_row: 5_150,
    weight_term: 435,
    weight_sparse_term: 1_580,
    chi_cycle: 50_000,
    chi_run: 92_000,
    fold_setup: 133_000,
    fold_product: 2_800,
    slir_setup: 30_000,
    slir_unit: 750,
    slir_static: 170,
    slir_member: 16_000,
    slir_tail: 690_000,
    rot_setup: 110_000,
    rot_term: 330,
    rot_ref: 4_150,
    rot_strip: 2_080,
    rot_member: 62_500,
    rot_scan: 3_000,
    rot_fill: 100_000,
    rot_kernel: 260_000,
    outer: 470_000,
    shout: 1_250_000,
    pub_inner: 570_000,
    inner_final: 340_000,
    ring_switch: 980_000,
    bf_sumcheck: 900_000,
    bf_wfinal: 990_000,
    tree0_leaves: 1_235_000,
    tree0_merkle: 1_010_000,
    final_check: 700_000,
    tree_setup: 33_000,
    tree_fiber: 3_250,
    tree_level: 400,
};

/// The meter of one crank. A fixed crank (`budget = None`) answers yes to every unit and stops
/// each phase at its fixed chunk; a counted crank charges each unit before running it.
pub(crate) struct Units {
    budget: Option<u64>,
    spent: u64,
    started: bool,
    out: bool,
}

impl Units {
    pub(crate) fn new(budget: Option<u64>) -> Self {
        Self { budget, spent: METER.crank, started: false, out: false }
    }

    #[inline(always)]
    pub(crate) fn counted(&self) -> bool {
        self.budget.is_some()
    }

    /// Charge `price` for the unit about to run, if it fits: the counted total plus `price` stays
    /// within the budget, or it is the crank's first unit. A unit that does not fit ends the crank.
    #[inline(always)]
    pub(crate) fn more(&mut self, price: u64) -> bool {
        if self.fits(price) {
            self.charge(price);
            true
        } else {
            self.out = true;
            false
        }
    }

    /// Whether `price` fits, without charging it.
    #[inline(always)]
    pub(crate) fn fits(&self, price: u64) -> bool {
        match self.budget {
            None => true,
            Some(budget) => !self.started || self.spent.saturating_add(price) <= budget,
        }
    }

    /// Whether `price` fits, without charging it; a price that does not fit ends the crank.
    #[inline(always)]
    pub(crate) fn affords(&mut self, price: u64) -> bool {
        let fits = self.fits(price);
        self.out |= !fits;
        fits
    }

    /// Charge work that has run or must run (a phase's closing step).
    #[inline(always)]
    pub(crate) fn charge(&mut self, price: u64) {
        self.started = true;
        self.spent = self.spent.saturating_add(price);
    }

    /// Budget left, unbounded for a fixed crank.
    #[inline(always)]
    pub(crate) fn room(&self) -> u64 {
        self.budget.map_or(u64::MAX, |b| b.saturating_sub(self.spent))
    }

    /// A unit did not fit: the crank stops after the current sub-step.
    #[inline(always)]
    pub(crate) fn out(&self) -> bool {
        self.out
    }

    #[cfg(any(test, feature = "meter-log"))]
    pub(crate) fn spent(&self) -> u64 {
        self.spent
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_unit_runs_and_the_rest_stay_within_the_budget() {
        let mut u = Units::new(Some(100_000));
        assert!(u.more(500_000));
        assert!(!u.fits(1));
        assert!(!u.more(1) && u.out());
        let mut u = Units::new(Some(METER.crank + 10));
        assert!(u.more(4) && u.more(6) && !u.more(1));
        assert_eq!(u.spent(), METER.crank + 10);
        let mut fixed = Units::new(None);
        assert!(fixed.more(u64::MAX) && fixed.more(u64::MAX) && !fixed.out());
        assert_eq!(fixed.room(), u64::MAX);
    }
}
