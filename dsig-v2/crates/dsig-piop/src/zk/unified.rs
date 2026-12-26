//! Schema-general unified Libra-masked sumcheck, adaptive column blinding (`1`-bit on
//! `log_rows >= 3`, `16`-cell on `log_rows < 3`), `(4+1)` Kronecker `psi` opening, nested
//! `EvalCollapse` over wide first-phase tables, and canonical 61-bit bitstream codec for any
//! descriptor satisfying [`PiopDescriptor::supports_unified_linked`].

use std::sync::OnceLock;

use dsig_field::libra::{self, LIMB_SLOT_VARS, LibraRounds};
use dsig_field::pack::{BitReader, BitWriter, EXT5_BITS};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{
    encode_round_evals, line_round_evals_by, prove_multivariate_with, prove_product,
    quadratic_message, quadratic_step, verify_rounds,
};
use dsig_field::{Ext5, Fp, Transcript, memstat, poly};
use dsig_whir::merkle::DIGEST_BYTES;
use dsig_whir::pair::PairProof;
use dsig_whir::proof::NONCE_BYTES;
use dsig_whir::{Commitment as WhirCommitment, WhirError, column_vars};

use super::ring71_tail::{self, Ring71TailPlan, Ring71TailProof};

use crate::ir::{ColumnKind, FlatLin, PiopDescriptor, Table};
use crate::oracle::KeccakObligation;
use crate::protocol::{self, Schedule};
use crate::witness::{PublicInputs, WitnessError};

use super::{
    BatchLayout, BatchPart, Blocks, Cells, ColClaims, Late, LinkedTailTarget, MaskedSumcheckProof,
    Phase2Opening, Phase2Values, PiopHalf, PsiGroups, SplitBatchLayout, SumTable, WhirOpenings,
    WhirPlan, ZkClaims, ZkCommitted, ZkVerifyError, batch_inverse, draw_phase2_challenge,
    eval_channel_weights, eval_line, group_fraction, libra_claim, record_libra,
    replay_masked_sumcheck, whir_plan_with, zk_degree_params,
};

/// Magic prefix identifying the 61-bit packed unified linked proof format with pure 400-bit QROM
/// WHIR staggered [`PairProof`] (`"ZKU1"` — default [`LinkedTailTarget::Qrom128`]).
pub(super) const UNIFIED_MAGIC: u32 = 0x5A4B_5531;

/// Magic prefix identifying the 61-bit packed unified linked proof format with opt-in classical /
/// heuristic-FS [`Ring71TailProof`] (`"ZKU2"` — [`LinkedTailTarget::ClassicalHeuristicFs`] only).
pub(super) const UNIFIED_RING71_MAGIC: u32 = 0x5A4B_5532;

/// Bus terms per committed blinded inverse on `desc.supports_unified_linked()`: `13` keeps
/// every unified sumcheck round degree `<= 15 = d_zk` (`ell = 4` Libra slots).
pub(crate) const LINKED_PSI_GROUP: usize = 13;

/// PoW grinding bits on large (`n_a >= 18`) default `Qrom128` staggered WHIR openings.
const LINKED_WHIR_GRIND_LARGE: usize = 24;

/// Default PoW grinding bits on smaller (`n_a < 18`) `Qrom128` staggered WHIR openings.
const LINKED_WHIR_GRIND_DEFAULT: usize = 16;

/// Minimum phase-1 committed columns on a phase-1-only table before nested `EvalCollapse` is
/// used instead of direct column evaluations.
const COLLAPSE_MIN_COLS: usize = 16;

/// Outer product sumcheck messages reducing a sum of `D`-factor affine products to `D` scalars.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProdCollapseProof {
    pub rounds: Vec<Vec<Ext5>>,
    pub factor_evals: Vec<Ext5>,
}

/// Quadratic inner-product sumcheck reducing `sum_y W[y] * f(y)` to one WHIR claim on `batch`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerProdProof {
    pub quad_rounds: Vec<[Ext5; 2]>,
    pub final_val: Ext5,
}

/// Schema-general nested evaluation collapse reducing all wide phase-1 tables' gate, eval-check,
/// and bus constraints to one WHIR claim per power-of-two column subcube.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollapseProof {
    /// Sum of degree-`<= 3` product terms when `outer_bus` is also present; `None` when only
    /// one of `outer_main` / `outer_bus` is present (in which case the verifier derives its sum).
    pub main_sum: Option<Ext5>,
    /// Outer degree-3 product collapse across all collapsed tables.
    pub outer_main: Option<ProdCollapseProof>,
    /// Outer high-degree (`> 3` terms) bus-group collapse across all collapsed tables.
    pub outer_bus: Option<ProdCollapseProof>,
    /// Partial inner-product sums for subcubes `0..M-1` (subcube `M-1` is derived from `rhs`).
    pub chunk_sums: Vec<Ext5>,
    /// One quadratic inner-product collapse per power-of-two column subcube.
    pub inner_chunks: Vec<InnerProdProof>,
}

/// Unified PIOP payload for any descriptor satisfying [`PiopDescriptor::supports_unified_linked`].
#[derive(Clone, Debug)]
pub struct UnifiedLinkedProof {
    pub sumcheck: MaskedSumcheckProof,
    /// `2` `Ext5`s (`[v_0..3, v_4]`) per `psi` group.
    pub psi_evals: Vec<Ext5>,
    /// Direct evaluations of committed columns on non-collapsed tables.
    pub small_col_evals: Vec<Ext5>,
    /// Nested evaluation collapse across wide phase-1 tables (`None` when all tables are direct).
    pub collapse: Option<CollapseProof>,
}

impl UnifiedLinkedProof {
    /// Total `Ext5` field scalars carried in the unified PIOP messages (for wire-size reporting).
    pub fn ext_count(&self) -> usize {
        let sc = 1
            + self.sumcheck.rounds.iter().map(Vec::len).sum::<usize>()
            + self.sumcheck.mask_evals.len();
        let p_cnt = |p: &ProdCollapseProof| {
            p.rounds.iter().map(Vec::len).sum::<usize>() + p.factor_evals.len()
        };
        let i_cnt = |p: &InnerProdProof| 2 * p.quad_rounds.len() + 1;
        let col = self.collapse.as_ref().map_or(0, |c| {
            usize::from(c.main_sum.is_some())
                + c.outer_main.as_ref().map_or(0, p_cnt)
                + c.outer_bus.as_ref().map_or(0, p_cnt)
                + c.chunk_sums.len()
                + c.inner_chunks.iter().map(i_cnt).sum::<usize>()
        });
        sc + self.psi_evals.len() + self.small_col_evals.len() + col
    }
}

/// Effective low-coordinate variables before the common top blinding face: `max(log_rows, 2)`
/// so small tables (`log_rows < 3`) carry `16` cells (`2^log_rows` witness + `>= 12` blinders).
#[inline]
fn eff_row_vars(table: &Table) -> usize {
    table.log_rows().max(2)
}

/// Top-face blinding variables of `table`: `1` (`z_0`) when `log_rows >= 3`, `2` (`z_0, z_1`)
/// when `log_rows < 3` (guaranteeing at least `8` independent blinding cells per table).
#[inline]
pub(super) fn blinding_vars(table: &Table) -> usize {
    if table.log_rows() >= 3 { 1 } else { 2 }
}

#[inline]
fn block_vars(table: &Table) -> usize {
    eff_row_vars(table) + blinding_vars(table)
}

/// Number of rounds in the unified Libra-masked sumcheck for `desc`:
/// `max_t eff_row_vars(t) + max_t blinding_vars(t)`.
pub(super) fn unified_rounds(desc: &PiopDescriptor) -> usize {
    let max_eff = desc.tables().iter().map(eff_row_vars).max().unwrap_or(2);
    let max_blind = desc.tables().iter().map(blinding_vars).max().unwrap_or(1);
    max_eff + max_blind
}

/// Split `total` columns into 1..=3 power-of-two subcube chunks `(len, ell)` so padding waste
/// stays modest while keeping the number of WHIR opening claims minimal.
fn split_subcube_chunks(total: usize) -> Vec<(usize, usize)> {
    assert!(total > 0);
    let mut out = Vec::new();
    let mut rem = total;
    for _ in 0..2 {
        let p = rem.next_power_of_two();
        if rem * 4 >= 3 * p || rem <= 1 {
            break;
        }
        let hi = p >> 1;
        out.push((hi, hi.trailing_zeros() as usize));
        rem -= hi;
    }
    let ell = rem.next_power_of_two().trailing_zeros() as usize;
    out.push((rem, ell));
    out
}

/// One power-of-two aligned column subcube inside `batch` shared by collapsed tables with the
/// same `(eff_row_vars, blinding_vars)` evaluation geometry.
#[derive(Clone, Debug)]
struct CollapsedChunk {
    eff_vars: usize,
    blind_vars: usize,
    block_w: usize,
    col_start: usize,
    col_len: usize,
    ell: usize,
    sub_width: usize,
    sub_off: usize,
}

/// Purely schema-derived execution plan for [`PiopDescriptor::supports_unified_linked`].
struct UnifiedSchema {
    max_eff_row_vars: usize,
    rounds: usize,
    raw_deg: usize,
    collapsed_tables: Vec<usize>,
    direct_tables: Vec<usize>,
    /// For each table `ti` and column `ci`, its global index in `0..total_collapsed_cols` if `ti`
    /// is collapsed and `ci` is a phase-1 committed column.
    col_global_idx: Vec<Vec<Option<usize>>>,
    total_collapsed_cols: usize,
    /// Power-of-two aligned subcubes covering `0..total_collapsed_cols` in order.
    chunks: Vec<CollapsedChunk>,
}

impl UnifiedSchema {
    fn build(desc: &PiopDescriptor, groups: &PsiGroups) -> Self {
        let tables = desc.tables();
        let max_eff_row_vars = tables.iter().map(eff_row_vars).max().unwrap_or(2);
        let max_blinding_vars = tables.iter().map(blinding_vars).max().unwrap_or(1);
        let rounds = max_eff_row_vars + max_blinding_vars;

        let max_group_len = groups.tables.iter().flatten().map(|r| r.len()).max().unwrap_or(0);
        let max_gate_deg = desc.poly_gates().iter().map(|g| g.expr().degree()).max().unwrap_or(0);
        let raw_deg = (max_group_len + 2).max(max_gate_deg + 2).max(4);

        let mut collapsed_tables = Vec::new();
        let mut direct_tables = Vec::new();
        for (ti, tb) in tables.iter().enumerate() {
            let p1 = tb.columns().iter().filter(|c| c.kind() == ColumnKind::Committed && !c.second_phase()).count();
            let p2 = tb.columns().iter().filter(|c| c.kind() == ColumnKind::Committed && c.second_phase()).count();
            if p2 == 0 && p1 >= COLLAPSE_MIN_COLS {
                collapsed_tables.push(ti);
            } else {
                direct_tables.push(ti);
            }
        }

        // Group collapsed tables by `(eff_row_vars, blinding_vars)` in first-seen order so tables
        // sharing the same evaluation point share a single contiguous subcube family.
        let mut geom_groups: Vec<((usize, usize), Vec<usize>)> = Vec::new();
        for &ti in &collapsed_tables {
            let tb = &tables[ti];
            let key = (eff_row_vars(tb), blinding_vars(tb));
            if let Some((_, ts)) = geom_groups.iter_mut().find(|(k, _)| *k == key) {
                ts.push(ti);
            } else {
                geom_groups.push((key, vec![ti]));
            }
        }

        let mut col_global_idx: Vec<Vec<Option<usize>>> =
            tables.iter().map(|t| vec![None; t.columns().len()]).collect();
        let mut chunks = Vec::new();
        let mut cursor = 0usize;

        for ((eff_vars, blind_vars), ts) in geom_groups {
            let group_start = cursor;
            for ti in ts {
                for (ci, col) in tables[ti].columns().iter().enumerate() {
                    if col.kind() == ColumnKind::Committed && !col.second_phase() {
                        col_global_idx[ti][ci] = Some(cursor);
                        cursor += 1;
                    }
                }
            }
            let group_len = cursor - group_start;
            let block_w = eff_vars + blind_vars;
            let mut local_start = group_start;
            for (len, ell) in split_subcube_chunks(group_len) {
                chunks.push(CollapsedChunk {
                    eff_vars,
                    blind_vars,
                    block_w,
                    col_start: local_start,
                    col_len: len,
                    ell,
                    sub_width: block_w + ell,
                    sub_off: 0,
                });
                local_start += len;
            }
            debug_assert_eq!(local_start, cursor);
        }

        Self {
            max_eff_row_vars,
            rounds,
            raw_deg,
            collapsed_tables,
            direct_tables,
            col_global_idx,
            total_collapsed_cols: cursor,
            chunks,
        }
    }

    fn build_batch_layout(
        &mut self,
        desc: &PiopDescriptor,
    ) -> (SplitBatchLayout, Vec<Vec<Option<usize>>>) {
        let tables = desc.tables();
        let mut top_widths = Vec::new();
        // 1. Collapsed subcube macro-blocks.
        for ch in &self.chunks {
            top_widths.push(ch.sub_width);
        }
        // 2. Direct P1 committed columns.
        let mut direct_top_idx: Vec<(usize, usize, usize)> = Vec::new();
        for &ti in &self.direct_tables {
            let w = block_vars(&tables[ti]);
            for (ci, col) in tables[ti].columns().iter().enumerate() {
                if col.kind() == ColumnKind::Committed && !col.second_phase() {
                    let top_i = top_widths.len();
                    top_widths.push(w);
                    direct_top_idx.push((ti, ci, top_i));
                }
            }
        }
        // 3. Libra mask block.
        let slot_vars = self.rounds.next_power_of_two().trailing_zeros() as usize;
        let libra_w = LIMB_SLOT_VARS + slot_vars + column_vars(5);
        let libra_top_i = top_widths.len();
        top_widths.push(libra_w);

        let top_lay = BatchLayout::new(&top_widths);
        for (i, ch) in self.chunks.iter_mut().enumerate() {
            let (w, off) = top_lay.blocks[i];
            debug_assert_eq!(w, ch.sub_width);
            debug_assert_eq!(off & ((1 << w) - 1), 0);
            ch.sub_off = off;
        }

        // Build per-column block descriptors (aligned inside subcubes for collapsed tables,
        // direct from `top_lay` for direct tables) with the Libra block last.
        let mut blocks = Vec::new();
        let mut col_block: Vec<Vec<Option<usize>>> =
            tables.iter().map(|t| vec![None; t.columns().len()]).collect();
        let mut direct_map = direct_top_idx.into_iter().peekable();

        for (ti, tb) in tables.iter().enumerate() {
            for (ci, col) in tb.columns().iter().enumerate() {
                if col.kind() != ColumnKind::Committed || col.second_phase() {
                    continue;
                }
                let (w, off) = if let Some(g_idx) = self.col_global_idx[ti][ci] {
                    let ch = self
                        .chunks
                        .iter()
                        .find(|c| g_idx >= c.col_start && g_idx < c.col_start + c.col_len)
                        .expect("collapsed column belongs to a subcube chunk");
                    let local = g_idx - ch.col_start;
                    (ch.block_w, ch.sub_off + (local << ch.block_w))
                } else {
                    let (dti, dci, top_i) = direct_map.next().expect("direct block entry");
                    debug_assert_eq!((dti, dci), (ti, ci));
                    top_lay.blocks[top_i]
                };
                debug_assert_eq!(off & ((1 << w) - 1), 0);
                let blk_id = blocks.len();
                blocks.push((w, off));
                col_block[ti][ci] = Some(blk_id);
            }
        }
        debug_assert!(direct_map.next().is_none());

        let libra_blk = top_lay.blocks[libra_top_i];
        blocks.push(libra_blk);

        let n = blocks.len();
        let hi = BatchLayout { vars: top_lay.vars, blocks };
        (
            SplitBatchLayout { hi, rem: None, place: (0..n).map(BatchPart::Hi).collect() },
            col_block,
        )
    }

    fn direct_committed_count(&self, desc: &PiopDescriptor) -> usize {
        self.direct_tables
            .iter()
            .map(|&ti| {
                desc.tables()[ti]
                    .columns()
                    .iter()
                    .filter(|c| c.kind() == ColumnKind::Committed)
                    .count()
            })
            .sum()
    }
}

/// 2-bit Kronecker point `z2 = [X/(1+X), X^2/(1+X^2)]` and scale `c2 = ((1+X)(1+X^2))^-1` such
/// that `eq(z2, l) = c2 * X^l` for `l in 0..4`.
fn limb_kronecker_point_2bit() -> &'static ([Ext5; 2], Ext5, Ext5) {
    static KRON2: OnceLock<([Ext5; 2], Ext5, Ext5)> = OnceLock::new();
    KRON2.get_or_init(|| {
        let x1 = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        let x2 = x1.square();
        let x4 = x2.square();
        let (d0, d1) = (Ext5::ONE + x1, Ext5::ONE + x2);
        let z = [x1 * d0.inverse(), x2 * d1.inverse()];
        (z, (d0 * d1).inverse(), x4)
    })
}

/// Batch-hypercube evaluation point for a power-of-two aligned subcube `(sub_width, sub_off)` at
/// `(pt_table, r_y)`.
fn subcube_point(
    batch_vars: usize,
    sub_width: usize,
    sub_off: usize,
    pt_table: &[Ext5],
    r_y: &[Ext5],
) -> Vec<Ext5> {
    debug_assert_eq!(pt_table.len() + r_y.len(), sub_width);
    debug_assert_eq!(sub_off & ((1 << sub_width) - 1), 0);
    let idx = sub_off >> sub_width;
    let mut out = Vec::with_capacity(batch_vars);
    out.extend_from_slice(pt_table);
    out.extend_from_slice(r_y);
    out.extend((0..batch_vars - sub_width).map(|i| Ext5::from_u64((idx >> i) as u64 & 1)));
    out
}

/// Adaptive-blinding second-phase layout for `desc.supports_unified_linked()`.
pub(super) fn linked_late_layout(desc: &PiopDescriptor) -> BatchLayout {
    let widths: Vec<usize> = super::late_columns(desc)
        .map(|(ti, _)| block_vars(&desc.tables()[ti]))
        .collect();
    BatchLayout::new(&widths)
}

/// `(4+1)` 2-bit Kronecker `psi` layout for `desc.supports_unified_linked()`.
pub(super) fn linked_psi_layout(desc: &PiopDescriptor, plan: &Schedule, groups: &PsiGroups) -> BatchLayout {
    let mut widths = Vec::new();
    for (g, gs) in plan.gkrs.iter().zip(&groups.tables) {
        let tb = &desc.tables()[g.table];
        let w = block_vars(tb);
        for _ in gs {
            widths.push(w + 2);
            widths.push(w);
        }
    }
    BatchLayout::new(&widths)
}

pub(super) fn linked_plan_bundle(
    desc: &PiopDescriptor,
    plan: &Schedule,
    target: LinkedTailTarget,
) -> Result<(PsiGroups, BatchLayout, SplitBatchLayout, Vec<Vec<Option<usize>>>, WhirPlan), usize> {
    let (groups, psi_lay, _late_lay, layout, col_block, wp, _schema) =
        build_linked_bundle(desc, plan, target)?;
    Ok((groups, psi_lay, layout, col_block, wp))
}

#[allow(clippy::type_complexity)]
fn build_linked_bundle(
    desc: &PiopDescriptor,
    plan: &Schedule,
    target: LinkedTailTarget,
) -> Result<(PsiGroups, BatchLayout, BatchLayout, SplitBatchLayout, Vec<Vec<Option<usize>>>, WhirPlan, UnifiedSchema), usize> {
    let tables: Vec<Vec<core::ops::Range<usize>>> = plan
        .gkrs
        .iter()
        .map(|g| {
            (0..g.terms.len())
                .step_by(LINKED_PSI_GROUP)
                .map(|s| s..(s + LINKED_PSI_GROUP).min(g.terms.len()))
                .collect()
        })
        .collect();
    let first = tables
        .iter()
        .scan(0usize, |acc, gs| {
            let f = *acc;
            *acc += gs.len();
            Some(f)
        })
        .collect();
    let groups = PsiGroups { tables, first };
    let mut schema = UnifiedSchema::build(desc, &groups);
    let psi_lay = linked_psi_layout(desc, plan, &groups);
    let late_lay = linked_late_layout(desc);
    let (layout, col_block) = schema.build_batch_layout(desc);
    let wp = match target {
        LinkedTailTarget::Qrom128 => {
            let grind = if layout.hi.vars.max(psi_lay.vars) >= 18 {
                LINKED_WHIR_GRIND_LARGE
            } else {
                LINKED_WHIR_GRIND_DEFAULT
            };
            whir_plan_with(
                layout.hi.vars,
                Some(late_lay.vars),
                Some(psi_lay.vars),
                |na, nb, rem| dsig_whir::pair::PairParams::staggered_with_grinding(na, nb, rem, grind),
            )?
        }
        LinkedTailTarget::ClassicalHeuristicFs => {
            WhirPlan::Ring71Tail(Ring71TailPlan::for_dims(layout.hi.vars, psi_lay.vars, late_lay.vars)?)
        }
    };
    Ok((groups, psi_lay, late_lay, layout, col_block, wp, schema))
}

fn has_fp_rank_5(vecs: &[Ext5]) -> bool {
    let mut basis: [Option<[Fp; 5]>; 5] = [None; 5];
    let mut rank = 0usize;
    for v in vecs {
        let mut row = v.0;
        for col in 0..5 {
            let c = row[col];
            if c == Fp::ZERO {
                continue;
            }
            if let Some(piv) = &basis[col] {
                for k in col..5 {
                    row[k] -= c * piv[k];
                }
            } else {
                let inv = c.inverse();
                for k in col..5 {
                    row[k] *= inv;
                }
                basis[col] = Some(row);
                rank += 1;
                if rank == 5 {
                    return true;
                }
                break;
            }
        }
    }
    false
}

/// Check non-degeneracy of the selector mask and full `Fp`-rank `5` of the blinding `eq` weights
/// on every table in `desc`.
fn check_blinding_rank(desc: &PiopDescriptor, r_x: &[Ext5], zeta: &[Ext5]) -> Option<usize> {
    if zeta[0] == Ext5::ZERO || zeta[0] == Ext5::ONE {
        return Some(0);
    }
    if zeta.len() >= 2 && zeta[1] == Ext5::ONE {
        return Some(0);
    }
    for (ti, tb) in desc.tables().iter().enumerate() {
        let lr = tb.log_rows();
        if lr < 3 {
            debug_assert!(zeta.len() >= 2);
            for j in lr..eff_row_vars(tb) {
                if r_x[j] == Ext5::ONE {
                    return Some(ti);
                }
            }
            let eq_blk = poly::eq_table(&[r_x[0], r_x[1], zeta[0], zeta[1]]);
            if !has_fp_rank_5(&eq_blk[tb.rows()..16]) {
                return Some(ti);
            }
        } else {
            let prefix_len = lr.min(4);
            let eq_prefix = poly::eq_table(&r_x[..prefix_len]);
            let rest_scale = poly::eq_table(&r_x[prefix_len..lr]);
            let nz = rest_scale.iter().copied().find(|&w| w != Ext5::ZERO).unwrap_or(Ext5::ZERO);
            if nz == Ext5::ZERO {
                return Some(ti);
            }
            let sample: Vec<Ext5> = eq_prefix.into_iter().map(|w| zeta[0] * nz * w).collect();
            if !has_fp_rank_5(&sample) {
                return Some(ti);
            }
        }
    }
    None
}

fn pow2_inv(exp: usize) -> Ext5 {
    Ext5::from_base(Fp::TWO.pow(exp as u64).inverse())
}

fn pow2_ext(exp: usize) -> Ext5 {
    Ext5::from_base(Fp::TWO.pow(exp as u64))
}

fn extra_x_selector(tb: &Table, r_x: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ONE;
    for &rx in &r_x[tb.log_rows()..eff_row_vars(tb)] {
        acc *= Ext5::ONE - rx;
    }
    acc
}

fn table_row_selector(tb: &Table, r_x: &[Ext5], zeta: &[Ext5]) -> Ext5 {
    let mut acc = extra_x_selector(tb, r_x);
    for &z in &zeta[..blinding_vars(tb)] {
        acc *= Ext5::ONE - z;
    }
    acc
}

/// The first four limbs of each group share a block. The last limb has
/// its own block, which packing by width can place anywhere in the stack.
fn linked_psi_starts(layout: &BatchLayout, group: usize, cells: usize) -> [usize; 5] {
    let lo = layout.range(2 * group);
    let hi = layout.range(2 * group + 1);
    assert_eq!(lo.len(), 4 * cells);
    assert_eq!(hi.len(), cells);
    [lo.start, lo.start + cells, lo.start + 2 * cells, lo.start + 3 * cells, hi.start]
}

#[test]
fn linked_limb_folds_match_owned_cells_across_block_widths() {
    let widths = [4, 8, 5, 4];
    let layout = BatchLayout::new(&widths.iter().flat_map(|&w| [w + 2, w]).collect::<Vec<_>>());
    let mut rng = XofRng::from_seed([0x41; 32]);
    let stack: Vec<Fp> = (0..1 << layout.vars).map(|_| rng.fp()).collect();
    for (j, width) in widths.into_iter().enumerate() {
        let len = 1 << width;
        let lo = &stack[layout.range(2 * j)];
        let hi = &stack[layout.range(2 * j + 1)];
        let ext: Vec<_> = (0..len).map(|i| Ext5([lo[i], lo[len + i], lo[2 * len + i], lo[3 * len + i], hi[i]])).collect();
        let starts = linked_psi_starts(&layout, j, len);
        let mut table = SumTable::plain(Cells::Limbs { stack: &stack, starts, len });
        let point: Vec<_> = (0..width).map(|_| rng.ext5()).collect();
        for &r in &point {
            table.fold(r);
        }
        assert_eq!(table.last(), poly::mle_eval(&ext, &point));
    }
}

/// Commit Round-2 blinded `psi` inverses into `linked_psi_layout`.
fn commit_linked_psi(
    desc: &PiopDescriptor,
    plan: &Schedule,
    groups: &PsiGroups,
    psi_lay: &BatchLayout,
    whir_plan: &WhirPlan,
    raw_cols: &[Vec<Vec<Fp>>],
    alpha: Ext5,
    bpows: &[Ext5],
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(Vec<Fp>, WhirCommitment, dsig_whir::ProverState), WitnessError> {
    let mut psi_stack = vec![Fp::ZERO; 1 << psi_lay.vars];
    for (gi, (g, gs)) in plan.gkrs.iter().zip(&groups.tables).enumerate() {
        let tb = &desc.tables()[g.table];
        let rows = tb.rows();
        let cells = 1usize << block_vars(tb);
        let tc = &raw_cols[g.table];
        for (j, r) in gs.iter().enumerate() {
            let mut psi = vec![Ext5::ONE; rows];
            for &(b, k) in &g.terms[r.clone()] {
                let term = &desc.buses()[b].terms()[k];
                for (x, d) in psi.iter_mut().enumerate() {
                    *d *= protocol::leaf_base(term, alpha, bpows, |c| tc[c][x]).1;
                }
            }
            if let Some(row) = psi.iter().position(|&d| d == Ext5::ZERO) {
                return Err(WitnessError::BusDenominatorZero { table: tb.name().into(), row });
            }
            batch_inverse(&mut psi);
            let starts = linked_psi_starts(psi_lay, groups.first[gi] + j, cells);
            // Draw one blinder per padded row, in the original row order.
            let blinders = (rows..cells).map(|_| rng.ext5());
            for (x, val) in psi.into_iter().chain(blinders).enumerate() {
                for (start, limb) in starts.into_iter().zip(val.0) {
                    psi_stack[start + x] = limb;
                }
            }
        }
    }
    let params = whir_plan.psi().expect("linked psi params");
    let (comm, state) = dsig_whir::commit(&params, &psi_stack, rng);
    t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
    Ok((psi_stack, comm, state))
}

struct TableFoldState<'a> {
    n_t: usize,
    b_t: usize,
    inv_rep: Ext5,
    zc: Option<(usize, &'a protocol::Zerocheck, Vec<Ext5>, SumTable<'a>)>,
    gkr: Option<(usize, &'a protocol::Gkr, Vec<Ext5>, SumTable<'a>, Vec<SumTable<'a>>)>,
    eval_et: Option<(&'a protocol::EvalTable, Vec<SumTable<'a>>)>,
    mask_z: SumTable<'a>,
    cols: Vec<SumTable<'a>>,
}

impl<'a> TableFoldState<'a> {
    #[allow(clippy::too_many_arguments)]
    fn eval_point(
        &self,
        desc: &PiopDescriptor,
        groups: &PsiGroups,
        alpha: Ext5,
        bpows: &[Ext5],
        lpows: &[Ext5],
        thetas: &[Ext5],
        n_zc: usize,
        n_inv: usize,
        scale: Ext5,
        v: &[Ext5],
    ) -> Ext5 {
        let ncols = self.cols.len();
        let mask_v = v[0];
        let col_at = |c: usize| v[1 + c];
        let mut cur = 1 + ncols;
        let mut total = Ext5::ZERO;

        if let Some((zc_pos, zc, gpows, _)) = &self.zc {
            let eq_v = v[cur];
            cur += 1;
            let g_sum = protocol::gate_combination(desc, &zc.gates, gpows, col_at);
            total += thetas[*zc_pos] * eq_v * g_sum;
        }

        if let Some((gi, g, ipows, _, psis)) = &self.gkr {
            let eq_inv_v = v[cur];
            cur += 1;
            let psi_base = cur;
            cur += psis.len();
            let gs = &groups.tables[*gi];
            let mut inv_sum = Ext5::ZERO;
            let mut ch_sum = Ext5::ZERO;
            let th_ch = thetas[n_zc + n_inv];
            for (j, r) in gs.iter().enumerate() {
                let psi_v = v[psi_base + j];
                let leaves = g.terms[r.clone()]
                    .iter()
                    .map(|&(b, k)| (lpows[b], protocol::leaf(&desc.buses()[b].terms()[k], alpha, bpows, col_at)));
                let (num_j, den_j) = group_fraction(leaves);
                inv_sum += ipows[j] * (den_j * psi_v - Ext5::ONE);
                ch_sum += num_j * psi_v;
            }
            total += thetas[n_zc + *gi] * eq_inv_v * inv_sum + th_ch * ch_sum;
        }

        if let Some((et, w_tabs)) = &self.eval_et {
            let th_ch = thetas[n_zc + n_inv];
            for (g_grp, _) in et.groups.iter().zip(w_tabs) {
                let w_v = v[cur];
                cur += 1;
                let val_v = protocol::eval_value(desc, g_grp[0]).eval(col_at);
                total += th_ch * val_v * w_v;
            }
        }

        scale * mask_v * total
    }

    #[allow(clippy::too_many_arguments)]
    fn accumulate_line(
        &self,
        desc: &PiopDescriptor,
        groups: &PsiGroups,
        alpha: Ext5,
        bpows: &[Ext5],
        lpows: &[Ext5],
        thetas: &[Ext5],
        n_zc: usize,
        n_inv: usize,
        scale: Ext5,
        lo: &[Ext5],
        step: &[Ext5],
        degree: usize,
        out: &mut [Ext5],
        work: &mut [Ext5],
    ) {
        // Every term for this table is multiplied by mask_z (input 0).
        if lo[0] == Ext5::ZERO && step[0] == Ext5::ZERO {
            return;
        }
        eval_line(
            lo,
            step,
            degree,
            |v| self.eval_point(desc, groups, alpha, bpows, lpows, thetas, n_zc, n_inv, scale, v),
            out,
            work,
        );
    }

    fn gather_pair(&self, j: usize, lo: &mut [Ext5], step: &mut [Ext5]) {
        let mut k = 0;
        (lo[k], step[k]) = self.mask_z.pair(j);
        k += 1;
        for c in &self.cols {
            (lo[k], step[k]) = c.pair(j);
            k += 1;
        }
        if let Some((_, _, _, eq_tab)) = &self.zc {
            (lo[k], step[k]) = eq_tab.pair(j);
            k += 1;
        }
        if let Some((_, _, _, eq_tab, psis)) = &self.gkr {
            (lo[k], step[k]) = eq_tab.pair(j);
            k += 1;
            for p in psis {
                (lo[k], step[k]) = p.pair(j);
                k += 1;
            }
        }
        if let Some((_, w_tabs)) = &self.eval_et {
            for w in w_tabs {
                (lo[k], step[k]) = w.pair(j);
                k += 1;
            }
        }
    }

    fn num_inputs(&self) -> usize {
        1 + self.cols.len()
            + usize::from(self.zc.is_some())
            + self.gkr.as_ref().map_or(0, |(_, _, _, _, psis)| 1 + psis.len())
            + self.eval_et.as_ref().map_or(0, |(_, ws)| ws.len())
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_at_zero_z(
        &self,
        desc: &PiopDescriptor,
        groups: &PsiGroups,
        alpha: Ext5,
        bpows: &[Ext5],
        lpows: &[Ext5],
        thetas: &[Ext5],
        n_zc: usize,
        n_inv: usize,
    ) -> Ext5 {
        let mut v = Vec::with_capacity(self.num_inputs());
        v.push(self.mask_z.cells.at(0));
        for c in &self.cols {
            v.push(c.cells.at(0));
        }
        if let Some((_, _, _, eq_tab)) = &self.zc {
            v.push(eq_tab.cells.at(0));
        }
        if let Some((_, _, _, eq_tab, psis)) = &self.gkr {
            v.push(eq_tab.cells.at(0));
            for p in psis {
                v.push(p.cells.at(0));
            }
        }
        if let Some((_, w_tabs)) = &self.eval_et {
            for w in w_tabs {
                v.push(w.cells.at(0));
            }
        }
        self.eval_point(desc, groups, alpha, bpows, lpows, thetas, n_zc, n_inv, Ext5::ONE, &v)
    }

    fn fold_all(&mut self, r: Ext5) {
        self.mask_z.fold(r);
        for c in &mut self.cols {
            c.fold(r);
        }
        if let Some((_, _, _, eq_tab)) = &mut self.zc {
            eq_tab.fold(r);
        }
        if let Some((_, _, _, eq_tab, psis)) = &mut self.gkr {
            eq_tab.fold(r);
            for p in psis {
                p.fold(r);
            }
        }
        if let Some((_, ws)) = &mut self.eval_et {
            for w in ws {
                w.fold(r);
            }
        }
    }
}

struct PsiGroupForms {
    s_inv: Ext5,
    s_ch: Ext5,
    /// `bus_k` pairs `(d_m, w_m * n_m)` over global collapsed column indices.
    pairs: Vec<(FlatLin, FlatLin)>,
}

fn eval_bus_group_point(bus_k: usize, vals: &[Ext5]) -> Ext5 {
    let mut it = vals.iter().copied();
    let s_inv = it.next().unwrap();
    let s_ch = it.next().unwrap();
    let mut num = Ext5::ZERO;
    let mut den = Ext5::ONE;
    for _ in 0..bus_k {
        let d_m = it.next().unwrap();
        let wn_m = it.next().unwrap();
        num = num * d_m + wn_m * den;
        den *= d_m;
    }
    s_inv * den + s_ch * num
}

/// Collect all flattened degree-3 products and high-degree (`> 3`-term) bus groups across all
/// collapsed tables of `schema`, indexed in the single global collapsed column space
/// `0..schema.total_collapsed_cols`.
#[allow(clippy::too_many_arguments)]
fn collect_collapsed_forms(
    desc: &PiopDescriptor,
    plan: &Schedule,
    groups: &PsiGroups,
    schema: &UnifiedSchema,
    known_cols: &[Vec<Vec<Fp>>],
    r_x: &[Ext5],
    zeta: &[Ext5],
    psi_vals_by_gkr: &[Vec<Ext5>],
    zc_challenges: &[(Vec<Ext5>, Vec<Ext5>)],
    inv_challenges: &[(Vec<Ext5>, Vec<Ext5>)],
    eval_weights_at_point: &[Vec<Ext5>],
    alpha: Ext5,
    bpows: &[Ext5],
    lpows: &[Ext5],
    thetas: &[Ext5],
) -> (Ext5, Vec<(Ext5, Vec<FlatLin>)>, Vec<PsiGroupForms>, usize) {
    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let mut const_acc = Ext5::ZERO;
    let mut joint_prods: Vec<(Ext5, Vec<FlatLin>)> = Vec::new();
    let mut high_deg_groups: Vec<PsiGroupForms> = Vec::new();

    for &ti in &schema.collapsed_tables {
        let tb = &desc.tables()[ti];
        let lr = tb.log_rows();
        let n_t = eff_row_vars(tb);
        let row_sel = table_row_selector(tb, r_x, zeta);
        let table_scale = extra_x_selector(tb, r_x) * pow2_inv(schema.max_eff_row_vars - n_t);

        let mut known_evals = vec![Ext5::ZERO; tb.columns().len()];
        for (ci, col) in tb.columns().iter().enumerate() {
            match col.kind() {
                ColumnKind::Committed => {
                    debug_assert!(schema.col_global_idx[ti][ci].is_some());
                }
                ColumnKind::Preprocessed => {
                    known_evals[ci] = row_sel * tb.preprocessed_eval(ci, &r_x[..lr]).unwrap();
                }
                ColumnKind::Public => {
                    known_evals[ci] = row_sel * poly::mle_eval_base(&known_cols[ti][ci], &r_x[..lr]);
                }
            }
        }
        let known = |c: usize| -> Option<Ext5> {
            (tb.columns()[c].kind() != ColumnKind::Committed).then_some(known_evals[c])
        };
        let remap_fl = |fl: &mut FlatLin| {
            for c in &mut fl.cols {
                *c = schema.col_global_idx[ti][*c].expect("collapsed committed col index");
            }
        };

        // Zerocheck gates (`deg <= 3`).
        if let Some((zi, zc)) = plan.zerocheck(ti) {
            let (ref gpows, ref zc_tau) = zc_challenges[zi];
            let zc_sc = thetas[zi] * poly::eq_eval(zc_tau, &r_x[..lr]) * table_scale;
            let start_len = joint_prods.len();
            for (&gate_idx, &gp) in zc.gates.iter().zip(gpows) {
                desc.poly_gates()[gate_idx]
                    .expr()
                    .append_flat_products(zc_sc * gp, &known, &mut const_acc, &mut joint_prods);
            }
            for (_, fs) in &mut joint_prods[start_len..] {
                for fl in fs.iter_mut() {
                    remap_fl(fl);
                }
            }
        }

        // Bus inverse & channel terms.
        let ch_sc = thetas[n_zc + n_inv] * table_scale;
        if let Some((gi, gkr)) = plan.gkr(ti) {
            let (ref ipows, ref inv_tau) = inv_challenges[gi];
            let inv_sc = thetas[n_zc + gi] * poly::eq_eval(inv_tau, &r_x[..lr]) * table_scale;
            for (j, r) in groups.tables[gi].iter().enumerate() {
                let psi_v = psi_vals_by_gkr[gi][j];
                let s_inv_raw = inv_sc * ipows[j];
                const_acc -= s_inv_raw;
                if r.len() <= 3 {
                    let leaves: Vec<(Ext5, FlatLin, FlatLin)> = gkr.terms[r.clone()]
                        .iter()
                        .map(|&(b, k)| {
                            let (mut nf, mut df) =
                                desc.buses()[b].terms()[k].flat_leaf(alpha, bpows, &known);
                            remap_fl(&mut nf);
                            remap_fl(&mut df);
                            (lpows[b], nf, df)
                        })
                        .collect();
                    joint_prods.push((
                        s_inv_raw * psi_v,
                        leaves.iter().map(|(_, _, df)| df.copy_lin()).collect(),
                    ));
                    for i in 0..leaves.len() {
                        let mut fs = vec![leaves[i].1.copy_lin()];
                        for (m, (_, _, df)) in leaves.iter().enumerate() {
                            if m != i {
                                fs.push(df.copy_lin());
                            }
                        }
                        joint_prods.push((ch_sc * leaves[i].0 * psi_v, fs));
                    }
                } else {
                    let mut pairs = Vec::with_capacity(r.len());
                    for &(b, k) in &gkr.terms[r.clone()] {
                        let (mut nf, mut df) =
                            desc.buses()[b].terms()[k].flat_leaf(alpha, bpows, &known);
                        remap_fl(&mut nf);
                        remap_fl(&mut df);
                        nf.scale(lpows[b]);
                        pairs.push((df, nf));
                    }
                    high_deg_groups.push(PsiGroupForms {
                        s_inv: s_inv_raw * psi_v,
                        s_ch: ch_sc * psi_v,
                        pairs,
                    });
                }
            }
        }

        // Eval-check linear forms.
        if let Some((ei, et)) = plan.eval(ti) {
            for (grp, &w_v) in et.groups.iter().zip(&eval_weights_at_point[ei]) {
                let start_len = joint_prods.len();
                protocol::eval_value(desc, grp[0]).append_flat_products(
                    ch_sc * w_v,
                    &known,
                    &mut const_acc,
                    &mut joint_prods,
                );
                for (_, fs) in &mut joint_prods[start_len..] {
                    for fl in fs.iter_mut() {
                        remap_fl(fl);
                    }
                }
            }
        }
    }

    for (_, fs) in &mut joint_prods {
        while fs.len() < 3 {
            fs.push(FlatLin::scalar(Ext5::ONE));
        }
        assert_eq!(fs.len(), 3);
    }

    let bus_k = high_deg_groups.iter().map(|g| g.pairs.len()).max().unwrap_or(0);
    for g in &mut high_deg_groups {
        while g.pairs.len() < bus_k {
            g.pairs.push((FlatLin::scalar(Ext5::ONE), FlatLin::scalar(Ext5::ZERO)));
        }
    }

    (const_acc, joint_prods, high_deg_groups, bus_k)
}

fn group_num_comm_mask(bus_groups: &[PsiGroupForms], bus_k: usize) -> Vec<bool> {
    (0..bus_k).map(|m| bus_groups.iter().any(|g| !g.pairs[m].1.cols.is_empty())).collect()
}

fn prove_bus_groups(
    bus_groups: &[PsiGroupForms],
    bus_k: usize,
    v_collapsed: &[Ext5],
    t: &mut Transcript,
) -> (ProdCollapseProof, Vec<Ext5>) {
    let group_vars = bus_groups.len().max(2).next_power_of_two().trailing_zeros() as usize;
    let len = 1usize << group_vars;
    let n_tabs = 2 + 2 * bus_k;
    let mut tables = vec![vec![Ext5::ZERO; len]; n_tabs];
    for (j, g) in bus_groups.iter().enumerate() {
        tables[0][j] = g.s_inv;
        tables[1][j] = g.s_ch;
        for (m, (df, wnf)) in g.pairs.iter().enumerate() {
            tables[2 + 2 * m][j] = df.eval_dense(v_collapsed);
            tables[2 + 2 * m + 1][j] = wnf.eval_dense(v_collapsed);
        }
    }
    let mut rounds = Vec::with_capacity(group_vars);
    let (u, finals) = prove_multivariate_with(
        tables,
        1 + bus_k,
        |vals| eval_bus_group_point(bus_k, vals),
        |msg| {
            t.absorb_ext(b"dsig-piop/zk/collapse-bus", msg);
            rounds.push(msg.to_vec());
            t.challenge_ext()
        },
    );
    let wn_mask = group_num_comm_mask(bus_groups, bus_k);
    let mut factor_evals = Vec::with_capacity(2 * bus_k);
    for m in 0..bus_k {
        factor_evals.push(finals[2 + 2 * m]);
        if wn_mask[m] {
            factor_evals.push(finals[2 + 2 * m + 1]);
        }
    }
    t.absorb_ext(b"dsig-piop/zk/collapse-bus-y", &factor_evals);
    (ProdCollapseProof { rounds, factor_evals }, u)
}

fn verify_bus_groups(
    bus_groups: &[PsiGroupForms],
    bus_k: usize,
    expected_sum: Ext5,
    proof: &ProdCollapseProof,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Vec<Ext5>), ZkVerifyError> {
    let group_vars = bus_groups.len().max(2).next_power_of_two().trailing_zeros() as usize;
    let wn_mask = group_num_comm_mask(bus_groups, bus_k);
    let expected_evals = bus_k + wn_mask.iter().filter(|&&b| b).count();
    if proof.factor_evals.len() != expected_evals {
        return Err(ZkVerifyError::Shape);
    }
    let (u, reduced) = verify_rounds(
        t,
        b"dsig-piop/zk/collapse-bus",
        expected_sum,
        &proof.rounds,
        group_vars,
        1 + bus_k,
    )
    .ok_or(ZkVerifyError::Shape)?;
    t.absorb_ext(b"dsig-piop/zk/collapse-bus-y", &proof.factor_evals);
    let eq_u = poly::eq_table(&u);
    let mut s_inv_u = Ext5::ZERO;
    let mut s_ch_u = Ext5::ZERO;
    for (g, &ew) in bus_groups.iter().zip(&eq_u) {
        s_inv_u += ew * g.s_inv;
        s_ch_u += ew * g.s_ch;
    }
    let mut full_pairs = Vec::with_capacity(2 * bus_k);
    let mut it = proof.factor_evals.iter().copied();
    for m in 0..bus_k {
        full_pairs.push(it.next().unwrap());
        let wn_val = if wn_mask[m] {
            it.next().unwrap()
        } else {
            bus_groups.iter().zip(&eq_u).map(|(g, &ew)| ew * g.pairs[m].1.constant).sum()
        };
        full_pairs.push(wn_val);
    }
    let mut vals = Vec::with_capacity(2 + 2 * bus_k);
    vals.push(s_inv_u);
    vals.push(s_ch_u);
    vals.extend_from_slice(&full_pairs);
    if reduced != eval_bus_group_point(bus_k, &vals) {
        return Err(ZkVerifyError::ChannelBalance);
    }
    Ok((u, full_pairs))
}

fn accumulate_bus_group_weights(
    bus_groups: &[PsiGroupForms],
    bus_k: usize,
    u: &[Ext5],
    wn_mask: &[bool],
    bp: &[Ext5],
    c0: &mut Ext5,
    w_out: &mut [Ext5],
) {
    let eq_u = poly::eq_table(u);
    let mut bp_idx = 0usize;
    for m in 0..bus_k {
        let bp_d = bp[bp_idx];
        bp_idx += 1;
        let bp_n = if wn_mask[m] {
            let b = bp[bp_idx];
            bp_idx += 1;
            Some(b)
        } else {
            None
        };
        for (g, &ew) in bus_groups.iter().zip(&eq_u) {
            let (ref df, ref wnf) = g.pairs[m];
            let sc_d = ew * bp_d;
            *c0 += sc_d * df.constant;
            for (&col, &coef) in df.cols.iter().zip(&df.coeffs) {
                w_out[col] += sc_d * coef;
            }
            if let Some(bn) = bp_n {
                let sc_n = ew * bn;
                *c0 += sc_n * wnf.constant;
                for (&col, &coef) in wnf.cols.iter().zip(&wnf.coeffs) {
                    w_out[col] += sc_n * coef;
                }
            }
        }
    }
}

fn prove_outer_products(
    prods: &[(Ext5, Vec<FlatLin>)],
    d: usize,
    v: &[Ext5],
    t: &mut Transcript,
) -> (ProdCollapseProof, Vec<Ext5>) {
    let mu = prods.len().max(2).next_power_of_two().trailing_zeros() as usize;
    let len = 1usize << mu;
    let mut factors = vec![vec![Ext5::ZERO; len]; d + 1];
    for (p, (c, fs)) in prods.iter().enumerate() {
        factors[0][p] = *c;
        for (f, fl) in fs.iter().enumerate() {
            factors[1 + f][p] = fl.eval_dense(v);
        }
    }
    let (rounds, u, finals) = prove_product(t, b"dsig-piop/zk/collapse-outer", factors, None);
    let factor_evals = finals[1..].to_vec();
    t.absorb_ext(b"dsig-piop/zk/collapse-outer-y", &factor_evals);
    (ProdCollapseProof { rounds, factor_evals }, u)
}

fn verify_outer_products(
    prods: &[(Ext5, Vec<FlatLin>)],
    d: usize,
    expected_sum: Ext5,
    proof: &ProdCollapseProof,
    t: &mut Transcript,
) -> Result<Vec<Ext5>, ZkVerifyError> {
    let mu = prods.len().max(2).next_power_of_two().trailing_zeros() as usize;
    if proof.factor_evals.len() != d {
        return Err(ZkVerifyError::Shape);
    }
    let (u, reduced) =
        verify_rounds(t, b"dsig-piop/zk/collapse-outer", expected_sum, &proof.rounds, mu, d + 1)
            .ok_or(ZkVerifyError::Shape)?;
    t.absorb_ext(b"dsig-piop/zk/collapse-outer-y", &proof.factor_evals);
    let eq_u = poly::eq_table(&u);
    let coeff_at_u: Ext5 = prods.iter().zip(&eq_u).map(|((c, _), &ew)| *c * ew).sum();
    let prod_y: Ext5 = proof.factor_evals.iter().copied().product();
    if reduced != coeff_at_u * prod_y {
        return Err(ZkVerifyError::ChannelBalance);
    }
    Ok(u)
}

fn accumulate_folded_weights(
    prods: &[(Ext5, Vec<FlatLin>)],
    u: &[Ext5],
    bp: &[Ext5],
    c0: &mut Ext5,
    w_out: &mut [Ext5],
) {
    let eq_u = poly::eq_table(u);
    for ((_, fs), &ew) in prods.iter().zip(&eq_u) {
        for (f, fl) in fs.iter().enumerate() {
            let sc = ew * bp[f];
            *c0 += sc * fl.constant;
            for (&col, &coef) in fl.cols.iter().zip(&fl.coeffs) {
                w_out[col] += sc * coef;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_inner_prod(
    w_in: &[Ext5],
    v_in: &[Ext5],
    ell: usize,
    claim_in: Ext5,
    batch_vars: usize,
    sub_width: usize,
    sub_off: usize,
    pt_table: &[Ext5],
    t: &mut Transcript,
) -> (InnerProdProof, (Vec<Ext5>, Ext5)) {
    let len = 1usize << ell;
    let mut a = w_in.to_vec();
    a.resize(len, Ext5::ZERO);
    let mut b = v_in.to_vec();
    b.resize(len, Ext5::ZERO);
    let mut claim = claim_in;
    let mut quad_rounds = Vec::with_capacity(ell);
    let mut r_y = Vec::with_capacity(ell);
    for _ in 0..ell {
        let msg = quadratic_message(&a, &b);
        t.absorb_ext(b"dsig-piop/zk/collapse-inner", &msg);
        let r = t.challenge_ext();
        claim = quadratic_step(claim, msg, r);
        quad_rounds.push(msg);
        r_y.push(r);
        a = poly::fold(&a, r);
        b = poly::fold(&b, r);
    }
    let final_val = b[0];
    t.absorb_ext(b"dsig-piop/zk/collapse-inner-v", &[final_val]);
    let full_pt = subcube_point(batch_vars, sub_width, sub_off, pt_table, &r_y);
    (InnerProdProof { quad_rounds, final_val }, (full_pt, final_val))
}

#[allow(clippy::too_many_arguments)]
fn verify_inner_prod(
    w_in: &[Ext5],
    ell: usize,
    claim_in: Ext5,
    proof: &InnerProdProof,
    batch_vars: usize,
    sub_width: usize,
    sub_off: usize,
    pt_table: &[Ext5],
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Ext5), ZkVerifyError> {
    if proof.quad_rounds.len() != ell {
        return Err(ZkVerifyError::Shape);
    }
    let mut claim = claim_in;
    let mut r_y = Vec::with_capacity(ell);
    for &msg in &proof.quad_rounds {
        t.absorb_ext(b"dsig-piop/zk/collapse-inner", &msg);
        let r = t.challenge_ext();
        claim = quadratic_step(claim, msg, r);
        r_y.push(r);
    }
    t.absorb_ext(b"dsig-piop/zk/collapse-inner-v", &[proof.final_val]);
    let mut w_pad = w_in.to_vec();
    w_pad.resize(1usize << ell, Ext5::ZERO);
    let w_at_ry = poly::mle_eval(&w_pad, &r_y);
    if claim != w_at_ry * proof.final_val {
        return Err(ZkVerifyError::ChannelBalance);
    }
    let full_pt = subcube_point(batch_vars, sub_width, sub_off, pt_table, &r_y);
    Ok((full_pt, proof.final_val))
}

/// Finish proving any descriptor satisfying [`PiopDescriptor::supports_unified_linked`].
pub(super) fn zk_finish_linked(
    committed: ZkCommitted<'_>,
    late: Late,
    raw_cols: &[Vec<Vec<Fp>>],
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(super::ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    let ZkCommitted {
        desc,
        plan,
        tier: _,
        layout,
        blocks,
        batch,
        batch_rem: _,
        mut pool,
        groups,
        psi_lay,
        whir_plan,
        batch_commit,
        batch_state,
        batch_rem_commit: _,
        batch_rem_state: _,
        public_digest: _,
    } = committed;
    let psi_lay = psi_lay.expect("linked descriptor has psi layout");
    let mut schema = UnifiedSchema::build(desc, &groups);
    let (expected_layout, _) = schema.build_batch_layout(desc);
    debug_assert_eq!(expected_layout, layout);

    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));
    let (psi_stack, psi_comm, psi_state) = commit_linked_psi(
        desc, &plan, &groups, &psi_lay, &whir_plan, raw_cols, alpha, &bpows, rng, t,
    )?;

    let zc_challenges: Vec<(Vec<Ext5>, Vec<Ext5>)> = plan
        .zerochecks
        .iter()
        .map(|zc| {
            let gp = protocol::powers(t.challenge_ext(), zc.gates.len());
            let tau = t.challenge_exts(desc.tables()[zc.table].log_rows());
            (gp, tau)
        })
        .collect();
    let inv_challenges: Vec<(Vec<Ext5>, Vec<Ext5>)> = plan
        .gkrs
        .iter()
        .enumerate()
        .map(|(gi, g)| {
            let ip = protocol::powers(t.challenge_ext(), groups.tables[gi].len());
            let tau = t.challenge_exts(desc.tables()[g.table].log_rows());
            (ip, tau)
        })
        .collect();
    let lpows = protocol::powers(t.challenge_ext(), desc.buses().len());
    let mut eval_w = eval_channel_weights(desc, raw_cols, &plan, t);
    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let thetas = protocol::powers(t.challenge_ext(), n_zc + n_inv + 1);

    let ones_by_t: Vec<Vec<Fp>> = desc.tables().iter().map(|tb| vec![Fp::ONE; tb.rows()]).collect();
    let mut states: Vec<TableFoldState<'_>> = Vec::with_capacity(desc.tables().len());
    for (ti, tb) in desc.tables().iter().enumerate() {
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let rows_t = tb.rows();
        let cells_t = 1usize << block_vars(tb);
        // Equality and channel weights repeat unchanged along the padded
        // row and blinding coordinates. Only their real rows need storage.
        let row_copies = cells_t / rows_t;
        let inv_rep = pow2_inv(schema.max_eff_row_vars - n_t);

        let cols: Vec<SumTable<'_>> = (0..tb.columns().len())
            .map(|ci| {
                let slice: &[Fp] = match blocks.of(ti, ci) {
                    Some(super::Block::Batch(b)) => layout.slice(&batch, None, b),
                    Some(super::Block::Late(b)) => &late.stack[late.layout.range(b)],
                    None => &raw_cols[ti][ci],
                };
                SumTable::plain(Cells::Base { vals: slice, len: cells_t })
            })
            .collect();

        let zc = plan.zerocheck(ti).map(|(zi, z)| {
            let (ref gp, ref tau) = zc_challenges[zi];
            let eq = SumTable::lifted(Cells::Owned(poly::eq_table(tau)), rows_t, row_copies);
            (zi, z, gp.clone(), eq)
        });

        let gkr = plan.gkr(ti).map(|(gi, g)| {
            let (ref ip, ref tau) = inv_challenges[gi];
            let eq = SumTable::lifted(Cells::Owned(poly::eq_table(tau)), rows_t, row_copies);
            // Borrow the committed limbs until the first fold owns half as many cells.
            let psis = (0..groups.tables[gi].len())
                .map(|j| {
                    let starts = linked_psi_starts(&psi_lay, groups.first[gi] + j, cells_t);
                    SumTable::plain(Cells::Limbs { stack: &psi_stack, starts, len: cells_t })
                })
                .collect();
            (gi, g, ip.clone(), eq, psis)
        });

        let eval_et = plan.eval(ti).map(|(ei, e)| {
            let ws = core::mem::take(&mut eval_w[ei])
                .into_iter()
                .map(|wg| SumTable::lifted(Cells::Owned(wg), rows_t, row_copies))
                .collect();
            (e, ws)
        });

        let mask_z = SumTable::plain(Cells::Base { vals: &ones_by_t[ti], len: cells_t });
        states.push(TableFoldState { n_t, b_t, inv_rep, zc, gkr, eval_et, mask_z, cols });
    }

    let (ell, d_zk) = zk_degree_params(schema.raw_deg);
    let start_slot = pool.cursor;
    pool.cursor += schema.rounds;
    let mask = pool.bank.view(start_slot, schema.rounds, ell);
    let mask_sum = libra::mask_sum(&mask);
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[mask_sum]);
    let rho_mask = t.challenge_ext();

    let mut libra = LibraRounds::new(&mask);
    let mut libra_whir_claims = Vec::with_capacity(schema.rounds);
    let mut point = Vec::with_capacity(schema.rounds);
    let mut round_msgs = Vec::with_capacity(schema.rounds);
    let mut mask_evals = Vec::with_capacity(schema.rounds);
    let mut f_claim = Ext5::ZERO;

    let max_eff = schema.max_eff_row_vars;
    for round_i in 0..schema.rounds {
        let mut f_evals = vec![Ext5::ZERO; d_zk + 1];
        for st in &states {
            if round_i < max_eff {
                if round_i < st.n_t {
                    let pairs = (1usize << (st.n_t - 1 - round_i)) << st.b_t;
                    let k_in = st.num_inputs();
                    let part = line_round_evals_by(
                        pairs,
                        k_in,
                        schema.raw_deg,
                        (schema.raw_deg + 1) * (k_in + 1),
                        &|j, lo, step| st.gather_pair(j, lo, step),
                        &|lo, step, out, work| {
                            st.accumulate_line(
                                desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, Ext5::ONE,
                                lo, step, schema.raw_deg, out, work,
                            )
                        },
                    );
                    for (dst, &src) in f_evals.iter_mut().zip(&part) {
                        *dst += src;
                    }
                } else {
                    let val0 = st.eval_at_zero_z(desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv);
                    let c_val = st.inv_rep * pow2_ext(max_eff - 1 - round_i) * val0;
                    for (x, dst) in f_evals.iter_mut().enumerate() {
                        if x != 1 {
                            *dst += c_val;
                        }
                    }
                }
            } else if round_i == max_eff {
                let pairs = 1usize << (st.b_t - 1);
                let k_in = st.num_inputs();
                let part = line_round_evals_by(
                    pairs,
                    k_in,
                    schema.raw_deg,
                    (schema.raw_deg + 1) * (k_in + 1),
                    &|j, lo, step| st.gather_pair(j, lo, step),
                    &|lo, step, out, work| {
                        st.accumulate_line(
                            desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, st.inv_rep,
                            lo, step, schema.raw_deg, out, work,
                        )
                    },
                );
                for (dst, &src) in f_evals.iter_mut().zip(&part) {
                    *dst += src;
                }
            } else if st.b_t == 1 {
                let val = st.inv_rep
                    * st.eval_at_zero_z(desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv);
                for (x, dst) in f_evals.iter_mut().enumerate() {
                    if x != 1 {
                        *dst += (Ext5::ONE - Ext5::from_u64(x as u64)) * val;
                    }
                }
            } else {
                let k_in = st.num_inputs();
                let part = line_round_evals_by(
                    1,
                    k_in,
                    schema.raw_deg,
                    (schema.raw_deg + 1) * (k_in + 1),
                    &|j, lo, step| st.gather_pair(j, lo, step),
                    &|lo, step, out, work| {
                        st.accumulate_line(
                            desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, st.inv_rep,
                            lo, step, schema.raw_deg, out, work,
                        )
                    },
                );
                for (dst, &src) in f_evals.iter_mut().zip(&part) {
                    *dst += src;
                }
            }
        }
        f_evals[1] = f_claim - f_evals[0];
        let mut msg = encode_round_evals(&f_evals);
        libra.mask_message(&mask, rho_mask, &mut msg);
        t.absorb_ext(b"dsig-piop/zk/sc-round", &msg);
        let r_i = t.challenge_ext();
        f_claim = poly::interpolate_at(&f_evals, r_i);

        for st in &mut states {
            if (round_i < max_eff && round_i < st.n_t)
                || round_i == max_eff
                || (round_i == max_eff + 1 && st.b_t == 2)
            {
                st.fold_all(r_i);
            }
        }

        let gi_ri = libra.bind(&mask, r_i);
        libra_whir_claims.push(libra_claim(
            start_slot + round_i,
            pool.bank.slot_vars,
            r_i,
            ell,
            gi_ri,
            libra_wvars,
        ));
        mask_evals.push(gi_ri);
        point.push(r_i);
        round_msgs.push(msg);
    }
    t.absorb_ext(b"dsig-piop/zk/libra-evals", &mask_evals);
    let sumcheck = MaskedSumcheckProof { mask_sum, rounds: round_msgs, mask_evals };

    let r_x = &point[..max_eff];
    let zeta = &point[max_eff..];
    if let Some(ti) = check_blinding_rank(desc, r_x, zeta) {
        return Err(WitnessError::DegenerateOpening { table: desc.tables()[ti].name().into() });
    }

    // Extract folded `psi` evaluations (`[v_0..3, v_4]` per group) and push `(4+1)` WHIR claims.
    let (z_kron2, c_kron2, x4) = limb_kronecker_point_2bit();
    let mut psi_evals = Vec::with_capacity(2 * groups.tables.iter().map(Vec::len).sum::<usize>());
    let mut psi_whir_claims = Vec::with_capacity(psi_evals.capacity());
    let mut psi_vals_by_gkr: Vec<Vec<Ext5>> = Vec::with_capacity(n_inv);
    for (gi, g) in plan.gkrs.iter().enumerate() {
        let tb = &desc.tables()[g.table];
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let mut sub_pt = r_x[..n_t].to_vec();
        sub_pt.extend_from_slice(&zeta[..b_t]);
        let mut sub_pt_kron = sub_pt.clone();
        sub_pt_kron.extend_from_slice(z_kron2);

        let psis_folded = &states[g.table].gkr.as_ref().expect("gkr").4;
        let mut g_vals = Vec::with_capacity(psis_folded.len());
        for (j, p_tab) in psis_folded.iter().enumerate() {
            let blk0 = 2 * (groups.first[gi] + j);
            let full_psi = p_tab.last();
            let v4 = poly::mle_eval_base(&psi_stack[psi_lay.range(blk0 + 1)], &sub_pt);
            let v03 = full_psi - *x4 * v4;
            psi_evals.push(v03);
            psi_evals.push(v4);
            psi_whir_claims.push((psi_lay.point(blk0, &sub_pt_kron), *c_kron2 * v03));
            psi_whir_claims.push((psi_lay.point(blk0 + 1, &sub_pt), v4));
            g_vals.push(full_psi);
        }
        psi_vals_by_gkr.push(g_vals);
    }
    t.absorb_ext(b"dsig-piop/zk/unified-psi", &psi_evals);

    // Direct evaluations for all non-collapsed tables.
    let mut col_claims = ColClaims::new(&layout, Some(&late.layout));
    let mut small_col_evals = Vec::with_capacity(schema.direct_committed_count(desc));
    for &ti in &schema.direct_tables {
        let tb = &desc.tables()[ti];
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let mut sub_pt = r_x[..n_t].to_vec();
        sub_pt.extend_from_slice(&zeta[..b_t]);
        for (ci, col) in tb.columns().iter().enumerate() {
            if col.kind() == ColumnKind::Committed {
                let val = states[ti].cols[ci].last();
                small_col_evals.push(val);
                col_claims.push(blocks.of(ti, ci).expect("committed"), sub_pt.clone(), val);
            }
        }
    }
    t.absorb_ext(b"dsig-piop/zk/unified-small-cols", &small_col_evals);

    // The lifted weights are constant above the real rows. Their final cells
    // are exactly the MLEs at r_x[..log_rows] that the verifier computes.
    let eval_weights_at_point: Vec<Vec<Ext5>> = plan.evals.iter().map(|et| {
        let (_, weights) = states[et.table].eval_et.as_ref().expect("eval table");
        weights.iter().map(SumTable::last).collect()
    }).collect();
    let mut v_collapsed = vec![Ext5::ZERO; schema.total_collapsed_cols];
    for &ti in &schema.collapsed_tables {
        for (ci, slot) in schema.col_global_idx[ti].iter().enumerate() {
            if let Some(g_idx) = *slot {
                v_collapsed[g_idx] = states[ti].cols[ci].last();
            }
        }
    }
    drop(states);
    drop(psi_stack);
    drop(ones_by_t);
    drop(batch);

    // Schema-general nested `EvalCollapse` over all wide phase-1 tables.
    let mut extra_batch_claims = Vec::with_capacity(schema.chunks.len());
    let collapse = if schema.total_collapsed_cols > 0 {
        let (_const_acc, joint_prods, high_deg_groups, bus_k) = collect_collapsed_forms(
            desc,
            &plan,
            &groups,
            &schema,
            raw_cols,
            r_x,
            zeta,
            &psi_vals_by_gkr,
            &zc_challenges,
            &inv_challenges,
            &eval_weights_at_point,
            alpha,
            &bpows,
            &lpows,
            &thetas,
        );
        let has_main = !joint_prods.is_empty();
        let has_bus = !high_deg_groups.is_empty();
        if has_main || has_bus {
            let main_sum = if has_main && has_bus {
                let ms: Ext5 = joint_prods
                    .iter()
                    .map(|(c, fs)| *c * fs.iter().map(|fl| fl.eval_dense(&v_collapsed)).product::<Ext5>())
                    .sum();
                t.absorb_ext(b"dsig-piop/zk/collapse-main-sum", &[ms]);
                Some(ms)
            } else {
                None
            };

            let outer_main_pair = has_main.then(|| prove_outer_products(&joint_prods, 3, &v_collapsed, t));
            let outer_bus_pair =
                has_bus.then(|| prove_bus_groups(&high_deg_groups, bus_k, &v_collapsed, t));

            let n_main_y = outer_main_pair.as_ref().map_or(0, |(p, _)| p.factor_evals.len());
            let n_bus_y = outer_bus_pair.as_ref().map_or(0, |(p, _)| p.factor_evals.len());
            let beta = t.challenge_ext();
            let bp = protocol::powers(beta, n_main_y + n_bus_y);

            let mut w_collapsed = vec![Ext5::ZERO; schema.total_collapsed_cols];
            let mut c0 = Ext5::ZERO;
            let mut rhs = Ext5::ZERO;
            if let Some((ref om, ref u_main)) = outer_main_pair {
                accumulate_folded_weights(&joint_prods, u_main, &bp[..n_main_y], &mut c0, &mut w_collapsed);
                for (q, &yv) in om.factor_evals.iter().enumerate() {
                    rhs += bp[q] * yv;
                }
            }
            if let Some((ref ob, ref u_bus)) = outer_bus_pair {
                let wn_mask = group_num_comm_mask(&high_deg_groups, bus_k);
                accumulate_bus_group_weights(
                    &high_deg_groups,
                    bus_k,
                    u_bus,
                    &wn_mask,
                    &bp[n_main_y..],
                    &mut c0,
                    &mut w_collapsed,
                );
                for (q, &yv) in ob.factor_evals.iter().enumerate() {
                    rhs += bp[n_main_y + q] * yv;
                }
            }
            rhs -= c0;

            let m = schema.chunks.len();
            let mut all_chunk_sums = Vec::with_capacity(m);
            for ch in &schema.chunks {
                let s: Ext5 = w_collapsed[ch.col_start..ch.col_start + ch.col_len]
                    .iter()
                    .zip(&v_collapsed[ch.col_start..ch.col_start + ch.col_len])
                    .map(|(a, b)| *a * *b)
                    .sum();
                all_chunk_sums.push(s);
            }
            let chunk_sums = all_chunk_sums[..m - 1].to_vec();
            t.absorb_ext(b"dsig-piop/zk/collapse-chunk-sums", &chunk_sums);
            debug_assert_eq!(all_chunk_sums.iter().copied().sum::<Ext5>(), rhs);

            let mut inner_chunks = Vec::with_capacity(m);
            for (ci, ch) in schema.chunks.iter().enumerate() {
                let mut pt_table = r_x[..ch.eff_vars].to_vec();
                pt_table.extend_from_slice(&zeta[..ch.blind_vars]);
                let (inner, claim) = prove_inner_prod(
                    &w_collapsed[ch.col_start..ch.col_start + ch.col_len],
                    &v_collapsed[ch.col_start..ch.col_start + ch.col_len],
                    ch.ell,
                    all_chunk_sums[ci],
                    layout.hi.vars,
                    ch.sub_width,
                    ch.sub_off,
                    &pt_table,
                    t,
                );
                inner_chunks.push(inner);
                extra_batch_claims.push(claim);
            }

            Some(CollapseProof {
                main_sum,
                outer_main: outer_main_pair.map(|(p, _)| p),
                outer_bus: outer_bus_pair.map(|(p, _)| p),
                chunk_sums,
                inner_chunks,
            })
        } else {
            None
        }
    } else {
        None
    };

    let (mut batch_claims, hi_anchor, _, _) =
        super::batched_claims(&layout, col_claims.batch, libra_whir_claims);
    assert!(hi_anchor.is_none());
    batch_claims.extend(extra_batch_claims);

    let (late_claims_vec, late_anchor) = super::late_claims(&late.layout, col_claims.late);
    assert!(late_anchor.is_none());

    let mut branch = t.clone();
    branch.absorb(super::LABEL_OPEN_PAIR_PHASE2, &[]);
    let whir = match &whir_plan {
        WhirPlan::Pair { params: pp, swapped } => {
            let pair_proof = if !swapped {
                dsig_whir::pair::open_pair_with_rem(
                    pp,
                    batch_state,
                    psi_state,
                    [&batch_claims, &psi_whir_claims],
                    Some((late.state, late_claims_vec.as_slice())),
                    &mut branch,
                )
            } else {
                dsig_whir::pair::open_pair_with_rem(
                    pp,
                    psi_state,
                    batch_state,
                    [&psi_whir_claims, &batch_claims],
                    Some((late.state, late_claims_vec.as_slice())),
                    &mut branch,
                )
            }
            .expect("WHIR pair open");
            WhirOpenings::Pair(pair_proof)
        }
        WhirPlan::Ring71Tail(tail_plan) => {
            let tail_proof = ring71_tail::open_ring71_tail(
                tail_plan,
                [batch_state, psi_state, late.state],
                [&batch_claims, &psi_whir_claims, late_claims_vec.as_slice()],
                rng,
                &mut branch,
            )
            .expect("Ring71Tail open");
            WhirOpenings::Ring71Tail(tail_proof)
        }
        WhirPlan::Separate { .. } => unreachable!("unified linked uses Pair or Ring71Tail"),
    };
    memstat::phase("zk/whir-open");

    let proof = super::ZkPiopProof {
        batch_commit,
        batch_rem_commit: None,
        psi_commit: Some(psi_comm),
        zerochecks: Vec::new(),
        inv_checks: Vec::new(),
        channel_check: None,
        anchor_eval: None,
        batch_rem_anchor: None,
        whir,
        phase2: Some(Phase2Opening { commit: late.commit, anchor_eval: None, proof: None }),
        unified: Some(UnifiedLinkedProof { sumcheck, psi_evals, small_col_evals, collapse }),
    };
    Ok((proof, crate::oracle::Claims::new(desc).keccak))
}

/// Replay and verify the PIOP half of any descriptor satisfying
/// [`PiopDescriptor::supports_unified_linked`].
pub(super) fn verify_zk_piop_linked<'d>(
    public: &PublicInputs<'d>,
    proof: &super::ZkPiopProof,
    target: LinkedTailTarget,
    phase2: (&[u8], Phase2Values<'_, 'd>),
    t: &mut Transcript,
) -> Result<PiopHalf, ZkVerifyError> {
    let desc = public.descriptor();
    if proof.batch_rem_commit.is_some()
        || proof.batch_rem_anchor.is_some()
        || proof.anchor_eval.is_some()
        || !proof.zerochecks.is_empty()
        || !proof.inv_checks.is_empty()
        || proof.channel_check.is_some()
    {
        return Err(ZkVerifyError::Shape);
    }
    let Some(u) = &proof.unified else { return Err(ZkVerifyError::Shape) };
    let Some(p2_open) = &proof.phase2 else { return Err(ZkVerifyError::Shape) };
    if p2_open.proof.is_some() || p2_open.anchor_eval.is_some() {
        return Err(ZkVerifyError::Shape);
    }
    let Some(psi_comm) = &proof.psi_commit else { return Err(ZkVerifyError::Shape) };

    let plan = Schedule::new(desc);
    let (groups, psi_lay, late_lay, layout, col_block, whir_plan, schema) =
        build_linked_bundle(desc, &plan, target).map_err(|_| ZkVerifyError::Shape)?;
    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);
    let slot_vars = schema.rounds.next_power_of_two().trailing_zeros() as usize;

    protocol::bind_statement(desc, public.columns(), &[], t);
    t.absorb(b"dsig-piop/zk/batch-commit", &proof.batch_commit.to_bytes());

    let (external, values) = phase2;
    let c_p2 = draw_phase2_challenge(external, t);
    let mut p2_pub = crate::witness::Phase2Public::new(desc);
    values(c_p2, &mut p2_pub).map_err(ZkVerifyError::PublicInputs)?;
    let pub_cols = public.with_second(p2_pub).map_err(ZkVerifyError::PublicInputs)?;
    protocol::absorb_second_public(desc, &pub_cols, t);
    t.absorb(super::LABEL_PHASE2_COMMIT, &p2_open.commit.to_bytes());

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));
    t.absorb(b"dsig-piop/zk/psi-commit", &psi_comm.to_bytes());

    let zc_challenges: Vec<(Vec<Ext5>, Vec<Ext5>)> = plan
        .zerochecks
        .iter()
        .map(|zc| {
            let gp = protocol::powers(t.challenge_ext(), zc.gates.len());
            let tau = t.challenge_exts(desc.tables()[zc.table].log_rows());
            (gp, tau)
        })
        .collect();
    let inv_challenges: Vec<(Vec<Ext5>, Vec<Ext5>)> = plan
        .gkrs
        .iter()
        .enumerate()
        .map(|(gi, g)| {
            let ip = protocol::powers(t.challenge_ext(), groups.tables[gi].len());
            let tau = t.challenge_exts(desc.tables()[g.table].log_rows());
            (ip, tau)
        })
        .collect();
    let lpows = protocol::powers(t.challenge_ext(), desc.buses().len());
    let eval_w = eval_channel_weights(desc, &pub_cols, &plan, t);
    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let thetas = protocol::powers(t.challenge_ext(), n_zc + n_inv + 1);

    let mut libra_whir_claims = Vec::with_capacity(schema.rounds);
    let mut slot_cursor = 0usize;
    let (point, reduced_f) = replay_masked_sumcheck(
        schema.rounds,
        schema.raw_deg,
        &u.sumcheck,
        &mut slot_cursor,
        slot_vars,
        libra_wvars,
        &mut libra_whir_claims,
        t,
    )?;
    let mut claims = ZkClaims { phase2_challenge: Some(c_p2), ..ZkClaims::default() };
    record_libra(&mut claims, 0, schema.raw_deg, &point, &u.sumcheck.mask_evals);

    let r_x = &point[..schema.max_eff_row_vars];
    let zeta = &point[schema.max_eff_row_vars..];
    if check_blinding_rank(desc, r_x, zeta).is_some() {
        return Err(ZkVerifyError::Shape);
    }

    let total_psi_groups: usize = groups.tables.iter().map(Vec::len).sum();
    let expected_small = schema.direct_committed_count(desc);
    if u.psi_evals.len() != 2 * total_psi_groups || u.small_col_evals.len() != expected_small {
        return Err(ZkVerifyError::Shape);
    }
    t.absorb_ext(b"dsig-piop/zk/unified-psi", &u.psi_evals);
    t.absorb_ext(b"dsig-piop/zk/unified-small-cols", &u.small_col_evals);

    let (z_kron2, c_kron2, x4) = limb_kronecker_point_2bit();
    let mut psi_whir_claims = Vec::with_capacity(2 * total_psi_groups);
    let mut psi_vals_by_gkr: Vec<Vec<Ext5>> = Vec::with_capacity(n_inv);
    let mut psi_iter = u.psi_evals.iter().copied();
    for (gi, g) in plan.gkrs.iter().enumerate() {
        let tb = &desc.tables()[g.table];
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let mut sub_pt = r_x[..n_t].to_vec();
        sub_pt.extend_from_slice(&zeta[..b_t]);
        let mut sub_pt_kron = sub_pt.clone();
        sub_pt_kron.extend_from_slice(z_kron2);

        let gs = &groups.tables[gi];
        let mut g_vals = Vec::with_capacity(gs.len());
        for j in 0..gs.len() {
            let v03 = psi_iter.next().unwrap();
            let v4 = psi_iter.next().unwrap();
            let blk0 = 2 * (groups.first[gi] + j);
            psi_whir_claims.push((blk0, psi_lay.point(blk0, &sub_pt_kron), *c_kron2 * v03));
            psi_whir_claims.push((blk0 + 1, psi_lay.point(blk0 + 1, &sub_pt), v4));
            g_vals.push(v03 + *x4 * v4);
        }
        psi_vals_by_gkr.push(g_vals);
    }

    let blocks = Blocks { batch: col_block, late: super::late_blocks(desc) };
    let mut col_claims = ColClaims::new(&layout, Some(&late_lay));
    let mut small_iter = u.small_col_evals.iter().copied();
    let mut small_sum = Ext5::ZERO;
    let eval_weights_at_point: Vec<Vec<Ext5>> = plan.evals.iter().zip(eval_w).map(|(et, weights)| {
        let lr = desc.tables()[et.table].log_rows();
        weights.into_iter().map(|wg| poly::mle_eval(&wg, &r_x[..lr])).collect()
    }).collect();

    for &ti in &schema.direct_tables {
        let tb = &desc.tables()[ti];
        let lr = tb.log_rows();
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let row_sel = table_row_selector(tb, r_x, zeta);
        let table_scale = extra_x_selector(tb, r_x) * pow2_inv(schema.max_eff_row_vars - n_t);
        let mut sub_pt = r_x[..n_t].to_vec();
        sub_pt.extend_from_slice(&zeta[..b_t]);

        let mut col_vals = Vec::with_capacity(tb.columns().len());
        for (ci, col) in tb.columns().iter().enumerate() {
            let v = match col.kind() {
                ColumnKind::Committed => {
                    let sv = small_iter.next().ok_or(ZkVerifyError::Shape)?;
                    col_claims.push(blocks.of(ti, ci).ok_or(ZkVerifyError::Shape)?, sub_pt.clone(), sv);
                    sv
                }
                ColumnKind::Public => row_sel * poly::mle_eval_base(&pub_cols[ti][ci], &r_x[..lr]),
                ColumnKind::Preprocessed => row_sel * tb.preprocessed_eval(ci, &r_x[..lr]).unwrap(),
            };
            col_vals.push(v);
        }

        if let Some((zi, zc)) = plan.zerocheck(ti) {
            let (ref gp, ref tau) = zc_challenges[zi];
            let g_val = protocol::gate_combination(desc, &zc.gates, gp, |c| col_vals[c]);
            small_sum += thetas[zi] * poly::eq_eval(tau, &r_x[..lr]) * table_scale * g_val;
        }
        if let Some((gi, g)) = plan.gkr(ti) {
            let (ref ip, ref tau) = inv_challenges[gi];
            let gs = &groups.tables[gi];
            let mut inv_part = Ext5::ZERO;
            let mut ch_part = Ext5::ZERO;
            for (j, r) in gs.iter().enumerate() {
                let psi_v = psi_vals_by_gkr[gi][j];
                let leaves = g.terms[r.clone()].iter().map(|&(b, k)| {
                    (lpows[b], protocol::leaf(&desc.buses()[b].terms()[k], alpha, &bpows, |c| col_vals[c]))
                });
                let (num_j, den_j) = group_fraction(leaves);
                inv_part += ip[j] * (den_j * psi_v - Ext5::ONE);
                ch_part += num_j * psi_v;
            }
            small_sum += thetas[n_zc + gi] * poly::eq_eval(tau, &r_x[..lr]) * table_scale * inv_part
                + thetas[n_zc + n_inv] * table_scale * ch_part;
        }
        if let Some((ei, et)) = plan.eval(ti) {
            for (grp, &w_v) in et.groups.iter().zip(&eval_weights_at_point[ei]) {
                let val_v = protocol::eval_value(desc, grp[0]).eval(|c| col_vals[c]);
                small_sum += thetas[n_zc + n_inv] * table_scale * val_v * w_v;
            }
        }
    }

    let mask_val = zeta.iter().copied().fold(Ext5::ONE, |acc, z| acc * (Ext5::ONE - z));
    let expected_collapsed = reduced_f * mask_val.inverse() - small_sum;

    let mut extra_batch_claims = Vec::with_capacity(schema.chunks.len());
    if schema.total_collapsed_cols > 0 {
        let (const_acc, joint_prods, high_deg_groups, bus_k) = collect_collapsed_forms(
            desc,
            &plan,
            &groups,
            &schema,
            &pub_cols,
            r_x,
            zeta,
            &psi_vals_by_gkr,
            &zc_challenges,
            &inv_challenges,
            &eval_weights_at_point,
            alpha,
            &bpows,
            &lpows,
            &thetas,
        );
        let residual = expected_collapsed - const_acc;
        let has_main = !joint_prods.is_empty();
        let has_bus = !high_deg_groups.is_empty();
        if has_main || has_bus {
            let Some(col_p) = &u.collapse else { return Err(ZkVerifyError::Shape) };
            if col_p.outer_main.is_some() != has_main || col_p.outer_bus.is_some() != has_bus {
                return Err(ZkVerifyError::Shape);
            }
            let (main_target, bus_target) = match (has_main, has_bus) {
                (true, true) => {
                    let Some(ms) = col_p.main_sum else { return Err(ZkVerifyError::Shape) };
                    t.absorb_ext(b"dsig-piop/zk/collapse-main-sum", &[ms]);
                    (ms, residual - ms)
                }
                (true, false) => {
                    if col_p.main_sum.is_some() {
                        return Err(ZkVerifyError::Shape);
                    }
                    (residual, Ext5::ZERO)
                }
                (false, true) => {
                    if col_p.main_sum.is_some() {
                        return Err(ZkVerifyError::Shape);
                    }
                    (Ext5::ZERO, residual)
                }
                (false, false) => unreachable!(),
            };

            let u_main_opt = match &col_p.outer_main {
                Some(om) => Some(verify_outer_products(&joint_prods, 3, main_target, om, t)?),
                None => None,
            };
            let u_bus_opt = match &col_p.outer_bus {
                Some(ob) => Some(verify_bus_groups(&high_deg_groups, bus_k, bus_target, ob, t)?.0),
                None => None,
            };

            let n_main_y = col_p.outer_main.as_ref().map_or(0, |p| p.factor_evals.len());
            let n_bus_y = col_p.outer_bus.as_ref().map_or(0, |p| p.factor_evals.len());
            let beta = t.challenge_ext();
            let bp = protocol::powers(beta, n_main_y + n_bus_y);

            let mut w_collapsed = vec![Ext5::ZERO; schema.total_collapsed_cols];
            let mut c0 = Ext5::ZERO;
            let mut rhs = Ext5::ZERO;
            if let (Some(om), Some(u_main)) = (&col_p.outer_main, &u_main_opt) {
                accumulate_folded_weights(&joint_prods, u_main, &bp[..n_main_y], &mut c0, &mut w_collapsed);
                for (q, &yv) in om.factor_evals.iter().enumerate() {
                    rhs += bp[q] * yv;
                }
            }
            if let (Some(ob), Some(u_bus)) = (&col_p.outer_bus, &u_bus_opt) {
                let wn_mask = group_num_comm_mask(&high_deg_groups, bus_k);
                accumulate_bus_group_weights(
                    &high_deg_groups,
                    bus_k,
                    u_bus,
                    &wn_mask,
                    &bp[n_main_y..],
                    &mut c0,
                    &mut w_collapsed,
                );
                for (q, &yv) in ob.factor_evals.iter().enumerate() {
                    rhs += bp[n_main_y + q] * yv;
                }
            }
            rhs -= c0;

            let m = schema.chunks.len();
            if col_p.chunk_sums.len() + 1 != m || col_p.inner_chunks.len() != m {
                return Err(ZkVerifyError::Shape);
            }
            t.absorb_ext(b"dsig-piop/zk/collapse-chunk-sums", &col_p.chunk_sums);
            let last_sum = rhs - col_p.chunk_sums.iter().copied().sum::<Ext5>();

            for (ci, ch) in schema.chunks.iter().enumerate() {
                let target_sum = if ci + 1 < m { col_p.chunk_sums[ci] } else { last_sum };
                let mut pt_table = r_x[..ch.eff_vars].to_vec();
                pt_table.extend_from_slice(&zeta[..ch.blind_vars]);
                let claim = verify_inner_prod(
                    &w_collapsed[ch.col_start..ch.col_start + ch.col_len],
                    ch.ell,
                    target_sum,
                    &col_p.inner_chunks[ci],
                    layout.hi.vars,
                    ch.sub_width,
                    ch.sub_off,
                    &pt_table,
                    t,
                )?;
                extra_batch_claims.push(claim);
            }
        } else {
            if u.collapse.is_some() {
                return Err(ZkVerifyError::Shape);
            }
            if residual != Ext5::ZERO {
                return Err(ZkVerifyError::ChannelBalance);
            }
        }
    } else {
        if u.collapse.is_some() {
            return Err(ZkVerifyError::Shape);
        }
        if expected_collapsed != Ext5::ZERO {
            return Err(ZkVerifyError::ChannelBalance);
        }
    }

    let psi_params = whir_plan.psi();
    Ok(PiopHalf {
        claims,
        layout,
        whir_plan,
        psi_params,
        col_claims,
        libra_whir_claims,
        extra_batch_claims,
        psi_whir_claims,
        late_layout: Some(late_lay),
    })
}

/// Serialize a unified linked [`super::ZkPiopProof`] using canonical 61-bit packing.
pub(super) fn to_unified_bytes(proof: &super::ZkPiopProof, u: &UnifiedLinkedProof) -> Vec<u8> {
    let (magic, whir_packed) = match &proof.whir {
        WhirOpenings::Pair(pp) => (UNIFIED_MAGIC, pp.to_packed_bytes()),
        WhirOpenings::Ring71Tail(tp) => (UNIFIED_RING71_MAGIC, tp.to_packed_bytes()),
        WhirOpenings::Separate { .. } => {
            panic!("unified linked proof uses WhirOpenings::Pair or WhirOpenings::Ring71Tail")
        }
    };
    let psi_comm = proof.psi_commit.as_ref().expect("psi_commit");
    let p2_comm = &proof.phase2.as_ref().expect("phase2").commit;

    let put_comm = |w: &mut BitWriter, c: &WhirCommitment| {
        w.put_aligned_bytes(&c.root);
        let nonce = c.tree_nonce.as_ref().expect("ZK commitment has tree_nonce");
        w.put_aligned_bytes(nonce);
    };
    let put_prod = |w: &mut BitWriter, p: &ProdCollapseProof| {
        w.put_u32(p.rounds.len());
        for r in &p.rounds {
            w.put_exts(r);
        }
        w.put_exts(&p.factor_evals);
    };
    let put_inner = |w: &mut BitWriter, p: &InnerProdProof| {
        w.put_u32(p.quad_rounds.len());
        for &[a, b] in &p.quad_rounds {
            w.put_ext(a);
            w.put_ext(b);
        }
        w.put_ext(p.final_val);
    };

    let mut w = BitWriter::new();
    w.put_aligned_bytes(&magic.to_le_bytes());
    put_comm(&mut w, &proof.batch_commit);
    put_comm(&mut w, psi_comm);
    put_comm(&mut w, p2_comm);

    w.put_ext(u.sumcheck.mask_sum);
    w.put_u32(u.sumcheck.rounds.len());
    for r in &u.sumcheck.rounds {
        w.put_exts(r);
    }
    w.put_exts(&u.sumcheck.mask_evals);

    w.put_exts(&u.psi_evals);
    w.put_exts(&u.small_col_evals);

    match &u.collapse {
        None => w.put_bits(0, 1),
        Some(c) => {
            w.put_bits(1, 1);
            match c.main_sum {
                None => w.put_bits(0, 1),
                Some(ms) => {
                    w.put_bits(1, 1);
                    w.put_ext(ms);
                }
            }
            match &c.outer_main {
                None => w.put_bits(0, 1),
                Some(om) => {
                    w.put_bits(1, 1);
                    put_prod(&mut w, om);
                }
            }
            match &c.outer_bus {
                None => w.put_bits(0, 1),
                Some(ob) => {
                    w.put_bits(1, 1);
                    put_prod(&mut w, ob);
                }
            }
            w.put_exts(&c.chunk_sums);
            w.put_u32(c.inner_chunks.len());
            for ic in &c.inner_chunks {
                put_inner(&mut w, ic);
            }
        }
    }

    w.put_u32(whir_packed.len());
    w.put_aligned_bytes(&whir_packed);
    w.finish()
}

/// Strict canonical decoder inverse to [`to_unified_bytes`].
pub(super) fn from_unified_bytes(
    bytes_after_magic: &[u8],
    is_ring71: bool,
) -> Result<super::ZkPiopProof, ZkVerifyError> {
    let enc_err = || ZkVerifyError::Whir(WhirError::Encoding);
    let mut r = BitReader::new(bytes_after_magic);
    let read_comm = |r: &mut BitReader<'_>| -> Option<WhirCommitment> {
        let root = r.take_aligned_array::<DIGEST_BYTES>()?;
        let nonce = r.take_aligned_array::<NONCE_BYTES>()?;
        Some(WhirCommitment { root, tree_nonce: Some(nonce) })
    };
    let read_prod = |r: &mut BitReader<'_>| -> Option<ProdCollapseProof> {
        let n = r.take_count(32)?;
        let mut rounds = Vec::with_capacity(n);
        for _ in 0..n {
            rounds.push(r.take_exts()?);
        }
        let factor_evals = r.take_exts()?;
        Some(ProdCollapseProof { rounds, factor_evals })
    };
    let read_inner = |r: &mut BitReader<'_>| -> Option<InnerProdProof> {
        let n = r.take_count(2 * u64::from(EXT5_BITS))?;
        let mut quad_rounds = Vec::with_capacity(n);
        for _ in 0..n {
            quad_rounds.push([r.take_ext()?, r.take_ext()?]);
        }
        let final_val = r.take_ext()?;
        Some(InnerProdProof { quad_rounds, final_val })
    };

    let batch_commit = read_comm(&mut r).ok_or_else(enc_err)?;
    let psi_commit = read_comm(&mut r).ok_or_else(enc_err)?;
    let p2_commit = read_comm(&mut r).ok_or_else(enc_err)?;

    let mask_sum = r.take_ext().ok_or_else(enc_err)?;
    let sc_n = r.take_count(32).ok_or_else(enc_err)?;
    let mut sc_rounds = Vec::with_capacity(sc_n);
    for _ in 0..sc_n {
        sc_rounds.push(r.take_exts().ok_or_else(enc_err)?);
    }
    let mask_evals = r.take_exts().ok_or_else(enc_err)?;
    let sumcheck = MaskedSumcheckProof { mask_sum, rounds: sc_rounds, mask_evals };

    let psi_evals = r.take_exts().ok_or_else(enc_err)?;
    let small_col_evals = r.take_exts().ok_or_else(enc_err)?;

    let collapse = if r.take_bits(1).ok_or_else(enc_err)? == 0 {
        None
    } else {
        let main_sum = if r.take_bits(1).ok_or_else(enc_err)? == 0 {
            None
        } else {
            Some(r.take_ext().ok_or_else(enc_err)?)
        };
        let outer_main = if r.take_bits(1).ok_or_else(enc_err)? == 0 {
            None
        } else {
            Some(read_prod(&mut r).ok_or_else(enc_err)?)
        };
        let outer_bus = if r.take_bits(1).ok_or_else(enc_err)? == 0 {
            None
        } else {
            Some(read_prod(&mut r).ok_or_else(enc_err)?)
        };
        let chunk_sums = r.take_exts().ok_or_else(enc_err)?;
        let n_chunks = r.take_count(32).ok_or_else(enc_err)?;
        let mut inner_chunks = Vec::with_capacity(n_chunks);
        for _ in 0..n_chunks {
            inner_chunks.push(read_inner(&mut r).ok_or_else(enc_err)?);
        }
        Some(CollapseProof { main_sum, outer_main, outer_bus, chunk_sums, inner_chunks })
    };

    let whir_len = r.take_count(8).ok_or_else(enc_err)?;
    let whir_slice = r.take_aligned_bytes(whir_len).ok_or_else(enc_err)?;
    r.finish().ok_or_else(enc_err)?;

    let whir = if is_ring71 {
        WhirOpenings::Ring71Tail(
            Ring71TailProof::from_packed_bytes(whir_slice).map_err(ZkVerifyError::Whir)?,
        )
    } else {
        WhirOpenings::Pair(PairProof::from_packed_bytes(whir_slice).map_err(ZkVerifyError::Whir)?)
    };
    Ok(super::ZkPiopProof {
        batch_commit,
        batch_rem_commit: None,
        psi_commit: Some(psi_commit),
        zerochecks: Vec::new(),
        inv_checks: Vec::new(),
        channel_check: None,
        anchor_eval: None,
        batch_rem_anchor: None,
        whir,
        phase2: Some(Phase2Opening { commit: p2_commit, anchor_eval: None, proof: None }),
        unified: Some(UnifiedLinkedProof { sumcheck, psi_evals, small_col_evals, collapse }),
    })
}
