//! Unified 12-round Libra-masked sumcheck, 1-bit column blinding on `log_rows >= 3` and `16`-cell
//! (`14`-blinder) blinding on `log_rows = 1`, `(4+1)` Kronecker `psi` opening (`n_b = 17`), nested
//! `EvalCollapse`, and 61-bit bitstream codec for `desc.supports_unified_linked()`.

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

use crate::ir::{ColumnKind, FlatLin, PiopDescriptor, Table};
use crate::oracle::KeccakObligation;
use crate::protocol::{self, Schedule};
use crate::witness::{PublicInputs, WitnessError};

use super::{
    BatchLayout, BatchPart, Blocks, Cells, ColClaims, Late, MaskedSumcheckProof,
    Phase2Opening, Phase2Values, PiopHalf, PsiGroups, SplitBatchLayout, SumTable, WhirOpenings,
    WhirPlan, ZkClaims, ZkCommitted, ZkVerifyError, batch_inverse, draw_phase2_challenge,
    eval_channel_weights, eval_line, group_fraction, libra_claim, record_libra, replay_masked_sumcheck,
    whir_plan_with,
};

/// Magic prefix identifying the 61-bit packed unified linked proof format (`"ZKU1"`).
pub(super) const UNIFIED_MAGIC: u32 = 0x5A4B_5531;

/// Bus terms per committed blinded inverse on `desc.supports_unified_linked()`: `13` keeps
/// every unified sumcheck round degree `<= 15 = d_zk` while fitting `(4+1)` `psi` limbs in `2^17`.
pub(crate) const LINKED_PSI_GROUP: usize = 13;

/// Total rounds of the unified sumcheck (`n_max = 10` row variables + `z_0, z_1`).
pub(super) const UNIFIED_ROUNDS: usize = 12;

/// PoW grinding bits on the linked staggered WHIR opening (`SIMD Keccak` across worker pool).
const LINKED_WHIR_GRIND: usize = 24;

/// Group-index variables for `ec`'s `22 <= 32 = 2^5` `psi` groups.
const EC_GROUP_VARS: usize = 5;

/// Raw round degree bound (`eq * D_13 * psi` in `x`, `(1 - z_0) * D_13 * psi` in `z_0`).
const UNIFIED_RAW_DEG: usize = 15;

const TABLE_EC: usize = 0;
const TABLE_FIN: usize = 1;
const TABLE_KEY: usize = 2;
const TABLE_RNG: usize = 3;
const TABLE_LINK: usize = 4;
const TABLE_LINK_RNG: usize = 5;

const EC_COLS: usize = 572;
const EC_LO_COLS: usize = 512;
const FIN_COLS: usize = 3641;
const KEY_COLS: usize = 2838;
const FK_COLS: usize = FIN_COLS + KEY_COLS;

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

/// Nested evaluation collapse for `ec` (`572` columns -> `2` WHIR claims).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EcCollapseProof {
    pub total_sum: Ext5,
    pub main_sum: Ext5,
    pub outer_main: ProdCollapseProof,
    pub outer_bus: ProdCollapseProof,
    pub lo_sum: Ext5,
    pub inner_lo: InnerProdProof,
    pub inner_hi: InnerProdProof,
}

/// Nested evaluation collapse for `fin + key` (`6,479` columns -> `1` WHIR claim).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FkCollapseProof {
    pub total_sum: Ext5,
    pub outer: ProdCollapseProof,
    pub inner: InnerProdProof,
}

/// Unified PIOP payload for `desc.supports_unified_linked()`.
#[derive(Clone, Debug)]
pub struct UnifiedLinkedProof {
    pub sumcheck: MaskedSumcheckProof,
    /// `2` `Ext5`s (`[v_0..3, v_4]`) per `psi` group (`27 * 2 = 54` `Ext5`s).
    pub psi_evals: Vec<Ext5>,
    /// Direct evaluations of the `7` committed columns on `rng` (1), `link` (5), `link_rng` (1).
    pub small_col_evals: Vec<Ext5>,
    pub ec_collapse: EcCollapseProof,
    pub fk_collapse: FkCollapseProof,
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
        let ec = 3
            + p_cnt(&self.ec_collapse.outer_main)
            + p_cnt(&self.ec_collapse.outer_bus)
            + i_cnt(&self.ec_collapse.inner_lo)
            + i_cnt(&self.ec_collapse.inner_hi);
        let fk = 1 + p_cnt(&self.fk_collapse.outer) + i_cnt(&self.fk_collapse.inner);
        sc + self.psi_evals.len() + self.small_col_evals.len() + ec + fk
    }
}

/// Effective low-coordinate variables before the common top `(z_0, z_1)` face: `max(log_rows, 2)`
/// so two-row tables (`fin`, `key`) carry `16` cells (`2` witness + `14` base-field blinders).
#[inline]
fn eff_row_vars(table: &Table) -> usize {
    table.log_rows().max(2)
}

/// Top-face blinding variables of `table`: `1` (`z_0`) when `log_rows >= 3`, `2` (`z_0, z_1`)
/// when `log_rows < 3` (combined with `eff_row_vars`, giving `4` variables = `16` cells on `fin`/`key`).
#[inline]
pub(super) fn blinding_vars(table: &Table) -> usize {
    if table.log_rows() >= 3 { 1 } else { 2 }
}

#[inline]
fn block_vars(table: &Table) -> usize {
    eff_row_vars(table) + blinding_vars(table)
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

/// Aligned `n_a = 20` (`2^20 = 1,048,576` cells) layout isolating `ec[0..512]`, `ec[512..572]`,
/// and `fin + key` into disjoint power-of-two subcubes for zero-leakage inner-product collapse.
pub(super) fn linked_batch_layout(
    desc: &PiopDescriptor,
    total_sc_rounds: usize,
) -> (SplitBatchLayout, Vec<Vec<Option<usize>>>) {
    assert_eq!(total_sc_rounds, UNIFIED_ROUNDS);
    let tables = desc.tables();
    assert_eq!(tables.len(), 6);
    assert_eq!(tables[TABLE_EC].log_rows(), 9);
    assert_eq!(tables[TABLE_FIN].log_rows(), 1);
    assert_eq!(tables[TABLE_KEY].log_rows(), 1);
    assert_eq!(tables[TABLE_RNG].log_rows(), 8);
    assert_eq!(tables[TABLE_LINK].log_rows(), 10);
    assert_eq!(tables[TABLE_LINK_RNG].log_rows(), 9);

    let mut blocks = Vec::new();
    let mut ec_seen = 0usize;
    let mut fk_seen = 0usize;
    let mut link_seen = 0usize;
    let mut rng_seen = 0usize;

    let col_block: Vec<Vec<Option<usize>>> = tables
        .iter()
        .enumerate()
        .map(|(ti, table)| {
            let w = block_vars(table);
            table
                .columns()
                .iter()
                .map(|c| {
                    (c.kind() == ColumnKind::Committed && !c.second_phase()).then(|| {
                        let off = match ti {
                            TABLE_EC => {
                                let idx = ec_seen;
                                ec_seen += 1;
                                if idx < EC_LO_COLS {
                                    idx << 10
                                } else {
                                    524_288 + ((idx - EC_LO_COLS) << 10)
                                }
                            }
                            TABLE_FIN | TABLE_KEY => {
                                let idx = fk_seen;
                                fk_seen += 1;
                                655_360 + (idx << 4)
                            }
                            TABLE_LINK => {
                                let idx = link_seen;
                                link_seen += 1;
                                589_824 + (idx << 11)
                            }
                            TABLE_RNG => {
                                let idx = rng_seen;
                                rng_seen += 1;
                                assert_eq!(idx, 0);
                                598_016
                            }
                            _ => unreachable!("unexpected P1 committed column in linked descriptor"),
                        };
                        debug_assert_eq!(off % (1 << w), 0);
                        blocks.push((w, off));
                        blocks.len() - 1
                    })
                })
                .collect()
        })
        .collect();

    assert_eq!(ec_seen, EC_COLS);
    assert_eq!(fk_seen, FK_COLS);
    assert_eq!(link_seen, 3);
    assert_eq!(rng_seen, 1);

    // Libra block (`slot_vars = 4`, width `4 + 4 + 3 = 11` = 2,048 cells) at aligned offset `595,968`.
    let slot_vars = total_sc_rounds.next_power_of_two().trailing_zeros() as usize;
    let libra_w = LIMB_SLOT_VARS + slot_vars + column_vars(5);
    assert_eq!(libra_w, 11);
    blocks.push((libra_w, 595_968));

    let n = blocks.len();
    let hi = BatchLayout { vars: 20, blocks };
    (
        SplitBatchLayout { hi, rem: None, place: (0..n).map(BatchPart::Hi).collect() },
        col_block,
    )
}

/// 1-bit blinded second-phase layout (`n_rem = 13`: `link.t`, `link.q` width 11; `link_rng.mult` width 10).
pub(super) fn linked_late_layout(desc: &PiopDescriptor) -> BatchLayout {
    let widths: Vec<usize> = super::late_columns(desc)
        .map(|(ti, _)| block_vars(&desc.tables()[ti]))
        .collect();
    let lay = BatchLayout::new(&widths);
    assert_eq!(lay.vars, 13);
    lay
}

/// `(4+1)` 2-bit Kronecker `psi` layout (`n_b = 17` at `k = 13`, `130,720 <= 131,072` cells).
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
    let lay = BatchLayout::new(&widths);
    assert_eq!(lay.vars, 17);
    lay
}

pub(super) fn linked_plan_bundle(
    desc: &PiopDescriptor,
    plan: &Schedule,
) -> Result<(PsiGroups, BatchLayout, SplitBatchLayout, Vec<Vec<Option<usize>>>, WhirPlan), usize> {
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
    let psi_lay = linked_psi_layout(desc, plan, &groups);
    let late_lay = linked_late_layout(desc);
    let (layout, col_block) = linked_batch_layout(desc, UNIFIED_ROUNDS);
    let wp = whir_plan_with(
        layout.hi.vars,
        Some(late_lay.vars),
        Some(psi_lay.vars),
        |na, nb, rem| dsig_whir::pair::PairParams::staggered_with_grinding(na, nb, rem, LINKED_WHIR_GRIND),
    )?;
    Ok((groups, psi_lay, layout, col_block, wp))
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

/// Check `zeta_0 != 0`, `(1 - r_x[1])(1 - zeta_0)(1 - zeta_1) != 0`, and full `Fp`-rank `5` of the
/// blinding `eq` weights on both `16`-cell (`14`-blinder, `log_rows = 1`) and `1`-bit blinded
/// (`log_rows in {8, 9, 10}`) tables.
fn check_blinding_rank(r_x: &[Ext5], zeta: [Ext5; 2]) -> Option<usize> {
    if zeta[0] == Ext5::ZERO || zeta[0] == Ext5::ONE || zeta[1] == Ext5::ONE || r_x[1] == Ext5::ONE {
        return Some(TABLE_FIN);
    }
    let eq_fk = poly::eq_table(&[r_x[0], r_x[1], zeta[0], zeta[1]]);
    if !has_fp_rank_5(&eq_fk[2..16]) {
        return Some(TABLE_FIN);
    }
    for (ti, n_t) in [(TABLE_RNG, 8usize), (TABLE_EC, 9), (TABLE_LINK, 10)] {
        let eq_prefix = poly::eq_table(&r_x[..4]);
        let rest_scale = poly::eq_table(&r_x[4..n_t]);
        let nz = rest_scale.iter().copied().find(|&w| w != Ext5::ZERO).unwrap_or(Ext5::ZERO);
        if nz == Ext5::ZERO {
            return Some(ti);
        }
        let sample: Vec<Ext5> = eq_prefix.into_iter().map(|w| zeta[0] * nz * w).collect();
        if !has_fp_rank_5(&sample) {
            return Some(ti);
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

/// Commit Round-2 blinded `psi` inverses into `linked_psi_layout`.
#[allow(clippy::type_complexity)]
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
) -> Result<(Vec<Fp>, Vec<Vec<Vec<Ext5>>>, WhirCommitment, dsig_whir::ProverState), WitnessError> {
    let mut psi_stack = vec![Fp::ZERO; 1 << psi_lay.vars];
    let mut psi_ext_tables: Vec<Vec<Vec<Ext5>>> = Vec::with_capacity(plan.gkrs.len());
    let mut blk = 0usize;
    for (g, gs) in plan.gkrs.iter().zip(&groups.tables) {
        let tb = &desc.tables()[g.table];
        let rows = tb.rows();
        let cells = 1usize << block_vars(tb);
        let tc = &raw_cols[g.table];
        let mut g_psis = Vec::with_capacity(gs.len());
        for r in gs {
            let mut psi = vec![Ext5::ONE; cells];
            for &(b, k) in &g.terms[r.clone()] {
                let term = &desc.buses()[b].terms()[k];
                for (x, d) in psi[..rows].iter_mut().enumerate() {
                    *d *= protocol::leaf_base(term, alpha, bpows, |c| tc[c][x]).1;
                }
            }
            if let Some(row) = psi[..rows].iter().position(|&d| d == Ext5::ZERO) {
                return Err(WitnessError::BusDenominatorZero { table: tb.name().into(), row });
            }
            batch_inverse(&mut psi[..rows]);
            for slot in &mut psi[rows..] {
                *slot = rng.ext5();
            }
            let r03 = psi_lay.range(blk);
            assert_eq!(r03.len(), 4 * cells);
            for limb in 0..4 {
                let dst = &mut psi_stack[r03.start + limb * cells..r03.start + (limb + 1) * cells];
                for (cell, val) in dst.iter_mut().zip(&psi) {
                    *cell = val.0[limb];
                }
            }
            let r4 = psi_lay.range(blk + 1);
            assert_eq!(r4.len(), cells);
            for (cell, val) in psi_stack[r4].iter_mut().zip(&psi) {
                *cell = val.0[4];
            }
            blk += 2;
            g_psis.push(psi);
        }
        psi_ext_tables.push(g_psis);
    }
    let params = whir_plan.psi().expect("linked psi params");
    let (comm, state) = dsig_whir::commit(&params, &psi_stack, rng);
    t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
    Ok((psi_stack, psi_ext_tables, comm, state))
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

    /// Evaluate `H_ti` along one adjacent-pair line.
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

    /// Evaluate at slice `0` (`(z_0, z_1) = (0, 0)` when `len >= 2`, or the single folded cell when `len == 1`).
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

struct EcGroupForms {
    s_inv: Ext5,
    s_ch: Ext5,
    /// `LINKED_PSI_GROUP` pairs `(d_m, w_m * n_m)`.
    pairs: Vec<(FlatLin, FlatLin)>,
}

fn eval_ec_group_point(vals: &[Ext5]) -> Ext5 {
    let mut it = vals.iter().copied();
    let s_inv = it.next().unwrap();
    let s_ch = it.next().unwrap();
    let mut num = Ext5::ZERO;
    let mut den = Ext5::ONE;
    for _ in 0..LINKED_PSI_GROUP {
        let d_m = it.next().unwrap();
        let wn_m = it.next().unwrap();
        num = num * d_m + wn_m * den;
        den *= d_m;
    }
    s_inv * den + s_ch * num
}

#[allow(clippy::too_many_arguments)]
fn collect_ec_forms(
    desc: &PiopDescriptor,
    plan: &Schedule,
    groups: &PsiGroups,
    r_x: &[Ext5],
    zeta0: Ext5,
    psi_ec: &[Ext5],
    zc_gpows: &[Ext5],
    zc_tau: &[Ext5],
    inv_ipows: &[Ext5],
    inv_tau: &[Ext5],
    alpha: Ext5,
    bpows: &[Ext5],
    lpows: &[Ext5],
    thetas: &[Ext5],
) -> (Ext5, Vec<(Ext5, Vec<FlatLin>)>, Vec<EcGroupForms>, Vec<usize>) {
    let tb = &desc.tables()[TABLE_EC];
    let z0_scale = Ext5::ONE - zeta0;
    let mut comm_pos = vec![usize::MAX; tb.columns().len()];
    let mut n_comm = 0usize;
    let mut pre_evals = vec![Ext5::ZERO; tb.columns().len()];
    for (ci, col) in tb.columns().iter().enumerate() {
        match col.kind() {
            ColumnKind::Committed => {
                comm_pos[ci] = n_comm;
                n_comm += 1;
            }
            ColumnKind::Preprocessed => {
                pre_evals[ci] = z0_scale * tb.preprocessed_eval(ci, &r_x[..9]).unwrap();
            }
            ColumnKind::Public => unreachable!("ec has no public columns"),
        }
    }
    assert_eq!(n_comm, EC_COLS);

    let known = |c: usize| -> Option<Ext5> {
        (tb.columns()[c].kind() != ColumnKind::Committed).then_some(pre_evals[c])
    };
    let remap_fl = |fl: &mut FlatLin| {
        for c in &mut fl.cols {
            *c = comm_pos[*c];
        }
    };

    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let zc = &plan.zerochecks[0];
    assert_eq!(zc.table, TABLE_EC);
    let gkr = &plan.gkrs[0];
    assert_eq!(gkr.table, TABLE_EC);

    let mut const_acc = Ext5::ZERO;
    let mut main_prods: Vec<(Ext5, Vec<FlatLin>)> = Vec::new();
    let zc_scale = thetas[0] * poly::eq_eval(zc_tau, &r_x[..9]) * pow2_inv(1);
    for (&gate_idx, &gp) in zc.gates.iter().zip(zc_gpows) {
        desc.poly_gates()[gate_idx]
            .expr()
            .append_flat_products(zc_scale * gp, &known, &mut const_acc, &mut main_prods);
    }
    for (_, fs) in &mut main_prods {
        for fl in fs.iter_mut() {
            remap_fl(fl);
        }
        while fs.len() < 3 {
            fs.push(FlatLin::scalar(Ext5::ONE));
        }
        assert_eq!(fs.len(), 3);
    }

    let inv_scale = thetas[n_zc] * poly::eq_eval(inv_tau, &r_x[..9]) * pow2_inv(1);
    let ch_scale = thetas[n_zc + n_inv] * pow2_inv(1);
    let gs = &groups.tables[0];
    assert!(gs.len() <= (1 << EC_GROUP_VARS));
    let mut ec_groups = Vec::with_capacity(gs.len());
    for (j, r) in gs.iter().enumerate() {
        let s_inv_raw = inv_scale * inv_ipows[j];
        const_acc -= s_inv_raw;
        let mut pairs = Vec::with_capacity(LINKED_PSI_GROUP);
        for &(b, k) in &gkr.terms[r.clone()] {
            let (mut nf, mut df) = desc.buses()[b].terms()[k].flat_leaf(alpha, bpows, &known);
            remap_fl(&mut nf);
            remap_fl(&mut df);
            nf.scale(lpows[b]);
            pairs.push((df, nf));
        }
        while pairs.len() < LINKED_PSI_GROUP {
            pairs.push((FlatLin::scalar(Ext5::ONE), FlatLin::scalar(Ext5::ZERO)));
        }
        ec_groups.push(EcGroupForms {
            s_inv: s_inv_raw * psi_ec[j],
            s_ch: ch_scale * psi_ec[j],
            pairs,
        });
    }
    (const_acc, main_prods, ec_groups, comm_pos)
}

fn group_num_comm_mask(ec_groups: &[EcGroupForms]) -> [bool; LINKED_PSI_GROUP] {
    core::array::from_fn(|m| ec_groups.iter().any(|g| !g.pairs[m].1.cols.is_empty()))
}

fn prove_ec_groups(
    ec_groups: &[EcGroupForms],
    v_ec: &[Ext5],
    t: &mut Transcript,
) -> (ProdCollapseProof, Vec<Ext5>) {
    let len = 1usize << EC_GROUP_VARS;
    let n_tabs = 2 + 2 * LINKED_PSI_GROUP;
    let mut tables = vec![vec![Ext5::ZERO; len]; n_tabs];
    for (j, g) in ec_groups.iter().enumerate() {
        tables[0][j] = g.s_inv;
        tables[1][j] = g.s_ch;
        for (m, (df, wnf)) in g.pairs.iter().enumerate() {
            tables[2 + 2 * m][j] = df.eval_dense(v_ec);
            tables[2 + 2 * m + 1][j] = wnf.eval_dense(v_ec);
        }
    }
    let mut rounds = Vec::with_capacity(EC_GROUP_VARS);
    let (u, finals) = prove_multivariate_with(
        tables,
        1 + LINKED_PSI_GROUP,
        eval_ec_group_point,
        |msg| {
            t.absorb_ext(b"dsig-piop/zk/collapse-bus", msg);
            rounds.push(msg.to_vec());
            t.challenge_ext()
        },
    );
    let wn_mask = group_num_comm_mask(ec_groups);
    let mut factor_evals = Vec::with_capacity(2 * LINKED_PSI_GROUP);
    for m in 0..LINKED_PSI_GROUP {
        factor_evals.push(finals[2 + 2 * m]);
        if wn_mask[m] {
            factor_evals.push(finals[2 + 2 * m + 1]);
        }
    }
    t.absorb_ext(b"dsig-piop/zk/collapse-bus-y", &factor_evals);
    (ProdCollapseProof { rounds, factor_evals }, u)
}

fn verify_ec_groups(
    ec_groups: &[EcGroupForms],
    expected_sum: Ext5,
    proof: &ProdCollapseProof,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Vec<Ext5>), ZkVerifyError> {
    let wn_mask = group_num_comm_mask(ec_groups);
    let expected_evals = LINKED_PSI_GROUP + wn_mask.iter().filter(|&&b| b).count();
    if proof.factor_evals.len() != expected_evals {
        return Err(ZkVerifyError::Shape);
    }
    let (u, reduced) = verify_rounds(
        t,
        b"dsig-piop/zk/collapse-bus",
        expected_sum,
        &proof.rounds,
        EC_GROUP_VARS,
        1 + LINKED_PSI_GROUP,
    )
    .ok_or(ZkVerifyError::Shape)?;
    t.absorb_ext(b"dsig-piop/zk/collapse-bus-y", &proof.factor_evals);
    let eq_u = poly::eq_table(&u);
    let mut s_inv_u = Ext5::ZERO;
    let mut s_ch_u = Ext5::ZERO;
    for (g, &ew) in ec_groups.iter().zip(&eq_u) {
        s_inv_u += ew * g.s_inv;
        s_ch_u += ew * g.s_ch;
    }
    let mut full_pairs = Vec::with_capacity(2 * LINKED_PSI_GROUP);
    let mut it = proof.factor_evals.iter().copied();
    for m in 0..LINKED_PSI_GROUP {
        full_pairs.push(it.next().unwrap());
        let wn_val = if wn_mask[m] {
            it.next().unwrap()
        } else {
            ec_groups.iter().zip(&eq_u).map(|(g, &ew)| ew * g.pairs[m].1.constant).sum()
        };
        full_pairs.push(wn_val);
    }
    let mut vals = Vec::with_capacity(2 + 2 * LINKED_PSI_GROUP);
    vals.push(s_inv_u);
    vals.push(s_ch_u);
    vals.extend_from_slice(&full_pairs);
    if reduced != eval_ec_group_point(&vals) {
        return Err(ZkVerifyError::ChannelBalance);
    }
    Ok((u, full_pairs))
}

fn accumulate_ec_group_weights(
    ec_groups: &[EcGroupForms],
    u: &[Ext5],
    wn_mask: &[bool; LINKED_PSI_GROUP],
    bp: &[Ext5],
    c0: &mut Ext5,
    w_ec: &mut [Ext5],
) {
    let eq_u = poly::eq_table(u);
    let mut bp_idx = 0usize;
    for m in 0..LINKED_PSI_GROUP {
        let bp_d = bp[bp_idx];
        bp_idx += 1;
        let bp_n = if wn_mask[m] {
            let b = bp[bp_idx];
            bp_idx += 1;
            Some(b)
        } else {
            None
        };
        for (g, &ew) in ec_groups.iter().zip(&eq_u) {
            let (ref df, ref wnf) = g.pairs[m];
            let sc_d = ew * bp_d;
            *c0 += sc_d * df.constant;
            for (&col, &coef) in df.cols.iter().zip(&df.coeffs) {
                w_ec[col] += sc_d * coef;
            }
            if let Some(bn) = bp_n {
                let sc_n = ew * bn;
                *c0 += sc_n * wnf.constant;
                for (&col, &coef) in wnf.cols.iter().zip(&wnf.coeffs) {
                    w_ec[col] += sc_n * coef;
                }
            }
        }
    }
}

/// Build the flattened degree-3 product list for `fin + key` (`6,479` columns).
#[allow(clippy::too_many_arguments)]
fn build_fk_products(
    desc: &PiopDescriptor,
    plan: &Schedule,
    groups: &PsiGroups,
    r_x0: Ext5,
    r_x1: Ext5,
    zeta: [Ext5; 2],
    psi_fin: Ext5,
    psi_key: Ext5,
    zc_fin_gpows: &[Ext5],
    zc_fin_tau: &[Ext5],
    zc_key_gpows: &[Ext5],
    zc_key_tau: &[Ext5],
    inv_fin_ipows: &[Ext5],
    inv_fin_tau: &[Ext5],
    inv_key_ipows: &[Ext5],
    inv_key_tau: &[Ext5],
    eval_w: &[Vec<Vec<Ext5>>],
    alpha: Ext5,
    bpows: &[Ext5],
    lpows: &[Ext5],
    thetas: &[Ext5],
) -> (Ext5, Vec<(Ext5, Vec<FlatLin>)>, [Vec<usize>; 2]) {
    let rx1_scale = Ext5::ONE - r_x1;
    let row_sel = rx1_scale * (Ext5::ONE - zeta[0]) * (Ext5::ONE - zeta[1]);
    let mut const_acc = Ext5::ZERO;
    let mut prods: Vec<(Ext5, Vec<FlatLin>)> = Vec::new();
    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let inv_rep = rx1_scale * pow2_inv(8); // `10 - eff_row_vars(fin/key) = 8`, times `(1 - r_x[1])`

    let mut maps: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
    let mut global_comm = 0usize;

    let specs = [
        (TABLE_FIN, 1usize, 1usize, psi_fin, zc_fin_gpows, zc_fin_tau, inv_fin_ipows, inv_fin_tau),
        (TABLE_KEY, 2usize, 2usize, psi_key, zc_key_gpows, zc_key_tau, inv_key_ipows, inv_key_tau),
    ];

    for (local_idx, (ti, zc_i, gkr_i, psi_v, gpows, zc_tau, ipows, inv_tau)) in specs.into_iter().enumerate() {
        let tb = &desc.tables()[ti];
        let mut comm_pos = vec![usize::MAX; tb.columns().len()];
        let mut pre_evals = vec![Ext5::ZERO; tb.columns().len()];
        for (ci, col) in tb.columns().iter().enumerate() {
            match col.kind() {
                ColumnKind::Committed => {
                    comm_pos[ci] = global_comm;
                    global_comm += 1;
                }
                ColumnKind::Preprocessed => {
                    pre_evals[ci] = row_sel * tb.preprocessed_eval(ci, &[r_x0]).unwrap();
                }
                ColumnKind::Public => unreachable!("fin/key have no public columns"),
            }
        }
        let known = |c: usize| -> Option<Ext5> {
            (tb.columns()[c].kind() != ColumnKind::Committed).then_some(pre_evals[c])
        };
        let remap_fl = |fl: &mut FlatLin| {
            for c in &mut fl.cols {
                *c = comm_pos[*c];
            }
        };

        let start_len = prods.len();
        let zc = &plan.zerochecks[zc_i];
        assert_eq!(zc.table, ti);
        let zc_sc = thetas[zc_i] * poly::eq_eval(zc_tau, &[r_x0]) * inv_rep;
        for (&gate_idx, &gp) in zc.gates.iter().zip(gpows) {
            desc.poly_gates()[gate_idx]
                .expr()
                .append_flat_products(zc_sc * gp, &known, &mut const_acc, &mut prods);
        }
        for (_, fs) in &mut prods[start_len..] {
            for fl in fs.iter_mut() {
                remap_fl(fl);
            }
        }

        // Inverse & channel terms (`1` group of `2` terms each on `fin` and `key`).
        let gkr = &plan.gkrs[gkr_i];
        assert_eq!(gkr.table, ti);
        let gs = &groups.tables[gkr_i];
        assert_eq!(gs.len(), 1);
        let leaves: Vec<(Ext5, FlatLin, FlatLin)> = gkr.terms[gs[0].clone()]
            .iter()
            .map(|&(b, k)| {
                let (mut nf, mut df) = desc.buses()[b].terms()[k].flat_leaf(alpha, bpows, &known);
                remap_fl(&mut nf);
                remap_fl(&mut df);
                (lpows[b], nf, df)
            })
            .collect();
        let s_inv = thetas[n_zc + gkr_i] * poly::eq_eval(inv_tau, &[r_x0]) * inv_rep * ipows[0];
        const_acc -= s_inv;
        prods.push((s_inv * psi_v, leaves.iter().map(|(_, _, df)| df.copy_lin()).collect()));
        let ch_sc = thetas[n_zc + n_inv] * inv_rep;
        for i in 0..leaves.len() {
            let mut fs = vec![leaves[i].1.copy_lin()];
            for (m, (_, _, df)) in leaves.iter().enumerate() {
                if m != i {
                    fs.push(df.copy_lin());
                }
            }
            prods.push((ch_sc * leaves[i].0 * psi_v, fs));
        }

        // Eval-check terms (`iface`) on `fin` / `key`.
        if let Some((et_pos, et)) = plan.evals.iter().enumerate().find(|(_, e)| e.table == ti) {
            for (grp, wg) in et.groups.iter().zip(&eval_w[et_pos]) {
                let w_v = poly::mle_eval(wg, &[r_x0]);
                let sc = ch_sc * w_v;
                let prev = prods.len();
                protocol::eval_value(desc, grp[0]).append_flat_products(sc, &known, &mut const_acc, &mut prods);
                for (_, fs) in &mut prods[prev..] {
                    for fl in fs.iter_mut() {
                        remap_fl(fl);
                    }
                }
            }
        }
        maps[local_idx] = comm_pos;
    }

    assert_eq!(global_comm, FK_COLS);
    for (_, fs) in &mut prods {
        while fs.len() < 3 {
            fs.push(FlatLin::scalar(Ext5::ONE));
        }
        assert_eq!(fs.len(), 3);
    }
    (const_acc, prods, maps)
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
    let (u, reduced) = verify_rounds(t, b"dsig-piop/zk/collapse-outer", expected_sum, &proof.rounds, mu, d + 1)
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

fn prove_inner_prod(
    w_in: &[Ext5],
    v_in: &[Ext5],
    ell: usize,
    claim_in: Ext5,
    pt_table: &[Ext5],
    prefix_bits: &[Ext5],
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
    let mut full_pt = pt_table.to_vec();
    full_pt.extend_from_slice(&r_y);
    full_pt.extend_from_slice(prefix_bits);
    (InnerProdProof { quad_rounds, final_val }, (full_pt, final_val))
}

fn verify_inner_prod(
    w_in: &[Ext5],
    ell: usize,
    claim_in: Ext5,
    proof: &InnerProdProof,
    pt_table: &[Ext5],
    prefix_bits: &[Ext5],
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
    let mut full_pt = pt_table.to_vec();
    full_pt.extend_from_slice(&r_y);
    full_pt.extend_from_slice(prefix_bits);
    Ok((full_pt, proof.final_val))
}

/// Finish proving `desc.supports_unified_linked()`.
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
    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));
    let (psi_stack, psi_ext_tables, psi_comm, psi_state) = commit_linked_psi(
        desc, &plan, &groups, &psi_lay, &whir_plan, raw_cols, alpha, &bpows, rng, t,
    )?;

    // Squeeze all unified sumcheck challenges in deterministic order.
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
    let eval_w = eval_channel_weights(desc, raw_cols, &plan, t);
    let n_zc = plan.zerochecks.len();
    let n_inv = plan.gkrs.len();
    let thetas = protocol::powers(t.challenge_ext(), n_zc + n_inv + 1);

    // Build per-table fold states.
    let ones_by_t: Vec<Vec<Fp>> = desc.tables().iter().map(|tb| vec![Fp::ONE; tb.rows()]).collect();
    let mut states: Vec<TableFoldState<'_>> = Vec::with_capacity(desc.tables().len());
    for (ti, tb) in desc.tables().iter().enumerate() {
        let n_t = eff_row_vars(tb);
        let b_t = blinding_vars(tb);
        let rows_t = tb.rows();
        let cells_t = 1usize << block_vars(tb);
        let row_copies = cells_t / rows_t;
        let inv_rep = pow2_inv(10 - n_t);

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

        let zc = plan.zerochecks.iter().enumerate().find(|(_, z)| z.table == ti).map(|(zi, z)| {
            let (ref gp, ref tau) = zc_challenges[zi];
            let mut eq_full = Vec::with_capacity(cells_t);
            let eq_row = poly::eq_table(tau);
            for _ in 0..row_copies {
                eq_full.extend_from_slice(&eq_row);
            }
            (zi, z, gp.clone(), SumTable::plain(Cells::Owned(eq_full)))
        });

        let gkr = plan.gkrs.iter().enumerate().find(|(_, g)| g.table == ti).map(|(gi, g)| {
            let (ref ip, ref tau) = inv_challenges[gi];
            let mut eq_full = Vec::with_capacity(cells_t);
            let eq_row = poly::eq_table(tau);
            for _ in 0..row_copies {
                eq_full.extend_from_slice(&eq_row);
            }
            let psis = psi_ext_tables[gi]
                .iter()
                .map(|p| SumTable::plain(Cells::Owned(p.clone())))
                .collect();
            (gi, g, ip.clone(), SumTable::plain(Cells::Owned(eq_full)), psis)
        });

        let eval_et = plan.evals.iter().enumerate().find(|(_, e)| e.table == ti).map(|(ei, e)| {
            let ws = eval_w[ei]
                .iter()
                .map(|wg| {
                    let mut w_full = Vec::with_capacity(cells_t);
                    for _ in 0..row_copies {
                        w_full.extend_from_slice(wg);
                    }
                    SumTable::plain(Cells::Owned(w_full))
                })
                .collect();
            (e, ws)
        });

        let mask_z = SumTable::plain(Cells::Base { vals: &ones_by_t[ti], len: cells_t });
        states.push(TableFoldState { n_t, b_t, inv_rep, zc, gkr, eval_et, mask_z, cols });
    }

    // Run the 12-round Libra-masked unified sumcheck (`ell = 4`, `d_zk = 15`).
    let ell = 4usize;
    let d_zk = 15usize;
    let start_slot = pool.cursor;
    pool.cursor += UNIFIED_ROUNDS;
    let mask = pool.bank.view(start_slot, UNIFIED_ROUNDS, ell);
    let mask_sum = libra::mask_sum(&mask);
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[mask_sum]);
    let rho_mask = t.challenge_ext();

    let mut libra = LibraRounds::new(&mask);
    let mut libra_whir_claims = Vec::with_capacity(UNIFIED_ROUNDS);
    let mut point = Vec::with_capacity(UNIFIED_ROUNDS);
    let mut round_msgs = Vec::with_capacity(UNIFIED_ROUNDS);
    let mut mask_evals = Vec::with_capacity(UNIFIED_ROUNDS);
    let mut f_claim = Ext5::ZERO;

    for round_i in 0..UNIFIED_ROUNDS {
        let mut f_evals = vec![Ext5::ZERO; d_zk + 1];
        for st in &states {
            if round_i < 10 {
                if round_i < st.n_t {
                    let pairs = (1usize << (st.n_t - 1 - round_i)) << st.b_t;
                    let k_in = st.num_inputs();
                    let part = line_round_evals_by(
                        pairs,
                        k_in,
                        UNIFIED_RAW_DEG,
                        (UNIFIED_RAW_DEG + 1) * (k_in + 1),
                        &|j, lo, step| st.gather_pair(j, lo, step),
                        &|lo, step, out, work| {
                            st.accumulate_line(
                                desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, Ext5::ONE,
                                lo, step, UNIFIED_RAW_DEG, out, work,
                            )
                        },
                    );
                    for (dst, &src) in f_evals.iter_mut().zip(&part) {
                        *dst += src;
                    }
                } else {
                    let val0 = st.eval_at_zero_z(desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv);
                    let c_val = st.inv_rep * pow2_ext(9 - round_i) * val0;
                    for (x, dst) in f_evals.iter_mut().enumerate() {
                        if x != 1 {
                            *dst += c_val;
                        }
                    }
                }
            } else if round_i == 10 {
                let pairs = 1usize << (st.b_t - 1);
                let k_in = st.num_inputs();
                let part = line_round_evals_by(
                    pairs,
                    k_in,
                    UNIFIED_RAW_DEG,
                    (UNIFIED_RAW_DEG + 1) * (k_in + 1),
                    &|j, lo, step| st.gather_pair(j, lo, step),
                    &|lo, step, out, work| {
                        st.accumulate_line(
                            desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, st.inv_rep,
                            lo, step, UNIFIED_RAW_DEG, out, work,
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
                    UNIFIED_RAW_DEG,
                    (UNIFIED_RAW_DEG + 1) * (k_in + 1),
                    &|j, lo, step| st.gather_pair(j, lo, step),
                    &|lo, step, out, work| {
                        st.accumulate_line(
                            desc, &groups, alpha, &bpows, &lpows, &thetas, n_zc, n_inv, st.inv_rep,
                            lo, step, UNIFIED_RAW_DEG, out, work,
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
            if (round_i < 10 && round_i < st.n_t)
                || round_i == 10
                || (round_i == 11 && st.b_t == 2)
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

    let r_x = &point[..10];
    let zeta = [point[10], point[11]];
    if let Some(ti) = check_blinding_rank(r_x, zeta) {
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
    drop(psi_stack);
    t.absorb_ext(b"dsig-piop/zk/unified-psi", &psi_evals);

    // Direct evaluations for `rng`, `link`, `link_rng` (`7` committed columns total).
    let mut col_claims = ColClaims::new(&layout, Some(&late.layout));
    let mut small_col_evals = Vec::with_capacity(7);
    for &ti in &[TABLE_RNG, TABLE_LINK, TABLE_LINK_RNG] {
        let tb = &desc.tables()[ti];
        let mut sub_pt = r_x[..tb.log_rows()].to_vec();
        sub_pt.push(zeta[0]);
        for (ci, col) in tb.columns().iter().enumerate() {
            if col.kind() == ColumnKind::Committed {
                let val = states[ti].cols[ci].last();
                small_col_evals.push(val);
                col_claims.push(blocks.of(ti, ci).expect("committed"), sub_pt.clone(), val);
            }
        }
    }
    t.absorb_ext(b"dsig-piop/zk/unified-small-cols", &small_col_evals);

    // Nested `EvalCollapse` on `ec` (`572` cols -> 2 claims) and `fin + key` (`6,479` cols -> 1 claim).
    let (ec_const, mut joint_prods, ec_groups, ec_comm_pos) = collect_ec_forms(
        desc,
        &plan,
        &groups,
        r_x,
        zeta[0],
        &psi_vals_by_gkr[0],
        &zc_challenges[0].0,
        &zc_challenges[0].1,
        &inv_challenges[0].0,
        &inv_challenges[0].1,
        alpha,
        &bpows,
        &lpows,
        &thetas,
    );
    let (fk_const, fk_prods, fk_maps) = build_fk_products(
        desc,
        &plan,
        &groups,
        r_x[0],
        r_x[1],
        zeta,
        psi_vals_by_gkr[1][0],
        psi_vals_by_gkr[2][0],
        &zc_challenges[1].0,
        &zc_challenges[1].1,
        &zc_challenges[2].0,
        &zc_challenges[2].1,
        &inv_challenges[1].0,
        &inv_challenges[1].1,
        &inv_challenges[2].0,
        &inv_challenges[2].1,
        &eval_w,
        alpha,
        &bpows,
        &lpows,
        &thetas,
    );

    let mut v_joint = vec![Ext5::ZERO; EC_COLS + FK_COLS];
    for (ci, &pos) in ec_comm_pos.iter().enumerate() {
        if pos != usize::MAX {
            v_joint[pos] = states[TABLE_EC].cols[ci].last();
        }
    }
    for (local_idx, ti) in [TABLE_FIN, TABLE_KEY].into_iter().enumerate() {
        for (ci, &pos) in fk_maps[local_idx].iter().enumerate() {
            if pos != usize::MAX {
                v_joint[EC_COLS + pos] = states[ti].cols[ci].last();
            }
        }
    }
    let v_ec = &v_joint[..EC_COLS];
    let v_fk = &v_joint[EC_COLS..];

    let ec_main_sum: Ext5 = joint_prods
        .iter()
        .map(|(c, fs)| *c * fs.iter().map(|fl| fl.eval_dense(v_ec)).product::<Ext5>())
        .sum();
    let ec_bus_sum: Ext5 = ec_groups
        .iter()
        .map(|g| {
            let mut vals = Vec::with_capacity(2 + 2 * LINKED_PSI_GROUP);
            vals.push(g.s_inv);
            vals.push(g.s_ch);
            for (df, wnf) in &g.pairs {
                vals.push(df.eval_dense(v_ec));
                vals.push(wnf.eval_dense(v_ec));
            }
            eval_ec_group_point(&vals)
        })
        .sum();
    let ec_total_sum = ec_const + ec_main_sum + ec_bus_sum;

    let fk_prod_sum: Ext5 = fk_prods
        .iter()
        .map(|(c, fs)| *c * fs.iter().map(|fl| fl.eval_dense(v_fk)).product::<Ext5>())
        .sum();
    let fk_total_sum = fk_const + fk_prod_sum;

    t.absorb_ext(b"dsig-piop/zk/collapse-sums", &[ec_total_sum, ec_main_sum, fk_total_sum]);
    let gamma_fk = t.challenge_ext();
    for (c, mut fs) in fk_prods {
        for fl in &mut fs {
            for col in &mut fl.cols {
                *col += EC_COLS;
            }
        }
        joint_prods.push((gamma_fk * c, fs));
    }

    let (outer_main, u_joint) = prove_outer_products(&joint_prods, 3, &v_joint, t);
    let (outer_bus, u_bus) = prove_ec_groups(&ec_groups, v_ec, t);

    let wn_mask = group_num_comm_mask(&ec_groups);
    let beta = t.challenge_ext();
    let bp = protocol::powers(beta, 3 + outer_bus.factor_evals.len());
    let mut w_joint = vec![Ext5::ZERO; EC_COLS + FK_COLS];
    let mut c0_joint = Ext5::ZERO;
    accumulate_folded_weights(&joint_prods, &u_joint, &bp[..3], &mut c0_joint, &mut w_joint);
    accumulate_ec_group_weights(&ec_groups, &u_bus, &wn_mask, &bp[3..], &mut c0_joint, &mut w_joint[..EC_COLS]);

    let mut rhs_joint = -c0_joint;
    for (q, &yv) in outer_main.factor_evals.iter().chain(&outer_bus.factor_evals).enumerate() {
        rhs_joint += bp[q] * yv;
    }

    let w_ec = &w_joint[..EC_COLS];
    let w_fk = &w_joint[EC_COLS..];
    let lo_sum: Ext5 = w_ec[..EC_LO_COLS].iter().zip(&v_ec[..EC_LO_COLS]).map(|(a, b)| *a * *b).sum();
    let fk_inner_sum: Ext5 = w_fk.iter().zip(v_fk).map(|(a, b)| *a * *b).sum();
    t.absorb_ext(b"dsig-piop/zk/collapse-inner-sums", &[lo_sum, fk_inner_sum]);
    let hi_sum = rhs_joint - fk_inner_sum - lo_sum;

    let mut pt_ec = r_x[..9].to_vec();
    pt_ec.push(zeta[0]);
    let (z0, z1) = (Ext5::ZERO, Ext5::ONE);
    let (inner_lo, claim_lo) =
        prove_inner_prod(&w_ec[..EC_LO_COLS], &v_ec[..EC_LO_COLS], 9, lo_sum, &pt_ec, &[z0], t);
    let (inner_hi, claim_hi) =
        prove_inner_prod(&w_ec[EC_LO_COLS..], &v_ec[EC_LO_COLS..], 6, hi_sum, &pt_ec, &[z0, z0, z0, z1], t);
    let pt_fk = [r_x[0], r_x[1], zeta[0], zeta[1]];
    let (fk_inner, fk_claim) =
        prove_inner_prod(w_fk, v_fk, 13, fk_inner_sum, &pt_fk, &[z1, z0, z1], t);

    let ec_collapse = EcCollapseProof {
        total_sum: ec_total_sum,
        main_sum: ec_main_sum,
        outer_main,
        outer_bus,
        lo_sum,
        inner_lo,
        inner_hi,
    };
    let fk_collapse = FkCollapseProof {
        total_sum: fk_total_sum,
        outer: ProdCollapseProof { rounds: Vec::new(), factor_evals: vec![fk_inner_sum] },
        inner: fk_inner,
    };
    let ec_claims = vec![claim_lo, claim_hi];

    drop(states);
    drop(batch);

    let (mut batch_claims, hi_anchor, _, _) = super::batched_claims(&layout, col_claims.batch, libra_whir_claims);
    assert!(hi_anchor.is_none());
    batch_claims.extend(ec_claims);
    batch_claims.push(fk_claim);

    let (late_claims_vec, late_anchor) = super::late_claims(&late.layout, col_claims.late);
    assert!(late_anchor.is_none());

    let WhirPlan::Pair { params: pp, swapped } = &whir_plan else { unreachable!("linked uses Pair") };
    assert!(!swapped);
    let mut branch = t.clone();
    branch.absorb(super::LABEL_OPEN_PAIR_PHASE2, &[]);
    let pair_proof = dsig_whir::pair::open_pair_with_rem(
        pp,
        batch_state,
        psi_state,
        [&batch_claims, &psi_whir_claims],
        Some((late.state, late_claims_vec.as_slice())),
        &mut branch,
    )
    .expect("WHIR pair open");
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
        whir: WhirOpenings::Pair(pair_proof),
        phase2: Some(Phase2Opening { commit: late.commit, anchor_eval: None, proof: None }),
        unified: Some(UnifiedLinkedProof {
            sumcheck,
            psi_evals,
            small_col_evals,
            ec_collapse,
            fk_collapse,
        }),
    };
    Ok((proof, crate::oracle::Claims::new(desc).keccak))
}

/// Replay and verify the PIOP half of `desc.supports_unified_linked()`.
pub(super) fn verify_zk_piop_linked<'d>(
    public: &PublicInputs<'d>,
    proof: &super::ZkPiopProof,
    phase2: (&[u8], Phase2Values<'_, 'd>),
    t: &mut Transcript,
) -> Result<PiopHalf, ZkVerifyError> {
    let desc = public.descriptor();
    // Reject split-batch remainder commitments and un-unified payloads on unified linked descriptors.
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
    let (groups, psi_lay, layout, col_block, whir_plan) =
        linked_plan_bundle(desc, &plan).map_err(|_| ZkVerifyError::Shape)?;
    let late_lay = linked_late_layout(desc);
    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);
    let slot_vars = UNIFIED_ROUNDS.next_power_of_two().trailing_zeros() as usize;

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

    let mut libra_whir_claims = Vec::with_capacity(UNIFIED_ROUNDS);
    let mut slot_cursor = 0usize;
    let (point, reduced_f) = replay_masked_sumcheck(
        UNIFIED_ROUNDS,
        UNIFIED_RAW_DEG,
        &u.sumcheck,
        &mut slot_cursor,
        slot_vars,
        libra_wvars,
        &mut libra_whir_claims,
        t,
    )?;
    let mut claims = ZkClaims { phase2_challenge: Some(c_p2), ..ZkClaims::default() };
    record_libra(&mut claims, 0, UNIFIED_RAW_DEG, &point, &u.sumcheck.mask_evals);

    let r_x = &point[..10];
    let zeta = [point[10], point[11]];
    if check_blinding_rank(r_x, zeta).is_some() {
        return Err(ZkVerifyError::Shape);
    }

    let total_psi_groups: usize = groups.tables.iter().map(Vec::len).sum();
    if u.psi_evals.len() != 2 * total_psi_groups || u.small_col_evals.len() != 7 {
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
    let z0_scale = Ext5::ONE - zeta[0];
    let mut small_sum = Ext5::ZERO;

    for &ti in &[TABLE_RNG, TABLE_LINK, TABLE_LINK_RNG] {
        let tb = &desc.tables()[ti];
        let n_t = tb.log_rows();
        let inv_rep = pow2_inv(10 - n_t);
        let mut sub_pt = r_x[..n_t].to_vec();
        sub_pt.push(zeta[0]);
        let mut col_vals = Vec::with_capacity(tb.columns().len());
        for (ci, col) in tb.columns().iter().enumerate() {
            let v = match col.kind() {
                ColumnKind::Committed => {
                    let sv = small_iter.next().ok_or(ZkVerifyError::Shape)?;
                    col_claims.push(blocks.of(ti, ci).ok_or(ZkVerifyError::Shape)?, sub_pt.clone(), sv);
                    sv
                }
                ColumnKind::Public => z0_scale * poly::mle_eval_base(&pub_cols[ti][ci], &r_x[..n_t]),
                ColumnKind::Preprocessed => z0_scale * tb.preprocessed_eval(ci, &r_x[..n_t]).unwrap(),
            };
            col_vals.push(v);
        }

        if let Some((zi, zc)) = plan.zerochecks.iter().enumerate().find(|(_, z)| z.table == ti) {
            let (ref gp, ref tau) = zc_challenges[zi];
            let g_val = protocol::gate_combination(desc, &zc.gates, gp, |c| col_vals[c]);
            small_sum += thetas[zi] * poly::eq_eval(tau, &r_x[..n_t]) * inv_rep * g_val;
        }
        if let Some((gi, g)) = plan.gkrs.iter().enumerate().find(|(_, g)| g.table == ti) {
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
            small_sum += thetas[n_zc + gi] * poly::eq_eval(tau, &r_x[..n_t]) * inv_rep * inv_part
                + thetas[n_zc + n_inv] * inv_rep * ch_part;
        }
        if let Some((ei, et)) = plan.evals.iter().enumerate().find(|(_, e)| e.table == ti) {
            for (grp, wg) in et.groups.iter().zip(&eval_w[ei]) {
                let w_v = poly::mle_eval(wg, &r_x[..n_t]);
                let val_v = protocol::eval_value(desc, grp[0]).eval(|c| col_vals[c]);
                small_sum += thetas[n_zc + n_inv] * inv_rep * val_v * w_v;
            }
        }
    }

    let mask_val = (Ext5::ONE - zeta[0]) * (Ext5::ONE - zeta[1]);
    if reduced_f != mask_val * (u.ec_collapse.total_sum + u.fk_collapse.total_sum + small_sum) {
        return Err(ZkVerifyError::ChannelBalance);
    }

    if !u.fk_collapse.outer.rounds.is_empty() || u.fk_collapse.outer.factor_evals.len() != 1 {
        return Err(ZkVerifyError::Shape);
    }
    let fk_inner_sum = u.fk_collapse.outer.factor_evals[0];

    let (ec_const, mut joint_prods, ec_groups, _) = collect_ec_forms(
        desc,
        &plan,
        &groups,
        r_x,
        zeta[0],
        &psi_vals_by_gkr[0],
        &zc_challenges[0].0,
        &zc_challenges[0].1,
        &inv_challenges[0].0,
        &inv_challenges[0].1,
        alpha,
        &bpows,
        &lpows,
        &thetas,
    );
    let (fk_const, fk_prods, _) = build_fk_products(
        desc,
        &plan,
        &groups,
        r_x[0],
        r_x[1],
        zeta,
        psi_vals_by_gkr[1][0],
        psi_vals_by_gkr[2][0],
        &zc_challenges[1].0,
        &zc_challenges[1].1,
        &zc_challenges[2].0,
        &zc_challenges[2].1,
        &inv_challenges[1].0,
        &inv_challenges[1].1,
        &inv_challenges[2].0,
        &inv_challenges[2].1,
        &eval_w,
        alpha,
        &bpows,
        &lpows,
        &thetas,
    );

    let ec_bus_sum = u.ec_collapse.total_sum - ec_const - u.ec_collapse.main_sum;
    let fk_prod_sum = u.fk_collapse.total_sum - fk_const;
    t.absorb_ext(
        b"dsig-piop/zk/collapse-sums",
        &[u.ec_collapse.total_sum, u.ec_collapse.main_sum, u.fk_collapse.total_sum],
    );
    let gamma_fk = t.challenge_ext();
    for (c, mut fs) in fk_prods {
        for fl in &mut fs {
            for col in &mut fl.cols {
                *col += EC_COLS;
            }
        }
        joint_prods.push((gamma_fk * c, fs));
    }
    let joint_sum = u.ec_collapse.main_sum + gamma_fk * fk_prod_sum;

    let u_joint = verify_outer_products(&joint_prods, 3, joint_sum, &u.ec_collapse.outer_main, t)?;
    let (u_bus, _) = verify_ec_groups(&ec_groups, ec_bus_sum, &u.ec_collapse.outer_bus, t)?;

    let wn_mask = group_num_comm_mask(&ec_groups);
    let beta = t.challenge_ext();
    let bp = protocol::powers(beta, 3 + u.ec_collapse.outer_bus.factor_evals.len());
    let mut w_joint = vec![Ext5::ZERO; EC_COLS + FK_COLS];
    let mut c0_joint = Ext5::ZERO;
    accumulate_folded_weights(&joint_prods, &u_joint, &bp[..3], &mut c0_joint, &mut w_joint);
    accumulate_ec_group_weights(&ec_groups, &u_bus, &wn_mask, &bp[3..], &mut c0_joint, &mut w_joint[..EC_COLS]);

    let mut rhs_joint = -c0_joint;
    for (q, &yv) in u
        .ec_collapse
        .outer_main
        .factor_evals
        .iter()
        .chain(&u.ec_collapse.outer_bus.factor_evals)
        .enumerate()
    {
        rhs_joint += bp[q] * yv;
    }

    t.absorb_ext(b"dsig-piop/zk/collapse-inner-sums", &[u.ec_collapse.lo_sum, fk_inner_sum]);
    let hi_sum = rhs_joint - fk_inner_sum - u.ec_collapse.lo_sum;

    let w_ec = &w_joint[..EC_COLS];
    let w_fk = &w_joint[EC_COLS..];
    let mut pt_ec = r_x[..9].to_vec();
    pt_ec.push(zeta[0]);
    let (z0, z1) = (Ext5::ZERO, Ext5::ONE);
    let claim_lo = verify_inner_prod(&w_ec[..EC_LO_COLS], 9, u.ec_collapse.lo_sum, &u.ec_collapse.inner_lo, &pt_ec, &[z0], t)?;
    let claim_hi = verify_inner_prod(&w_ec[EC_LO_COLS..], 6, hi_sum, &u.ec_collapse.inner_hi, &pt_ec, &[z0, z0, z0, z1], t)?;
    let pt_fk = [r_x[0], r_x[1], zeta[0], zeta[1]];
    let fk_claim = verify_inner_prod(w_fk, 13, fk_inner_sum, &u.fk_collapse.inner, &pt_fk, &[z1, z0, z1], t)?;

    let extra_batch_claims = vec![claim_lo, claim_hi, fk_claim];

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
    let WhirOpenings::Pair(pp) = &proof.whir else { panic!("unified linked proof uses WhirOpenings::Pair") };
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
    w.put_aligned_bytes(&UNIFIED_MAGIC.to_le_bytes());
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

    w.put_ext(u.ec_collapse.total_sum);
    w.put_ext(u.ec_collapse.main_sum);
    put_prod(&mut w, &u.ec_collapse.outer_main);
    put_prod(&mut w, &u.ec_collapse.outer_bus);
    w.put_ext(u.ec_collapse.lo_sum);
    put_inner(&mut w, &u.ec_collapse.inner_lo);
    put_inner(&mut w, &u.ec_collapse.inner_hi);

    w.put_ext(u.fk_collapse.total_sum);
    put_prod(&mut w, &u.fk_collapse.outer);
    put_inner(&mut w, &u.fk_collapse.inner);

    let whir_packed = pp.to_packed_bytes();
    w.put_u32(whir_packed.len());
    w.put_aligned_bytes(&whir_packed);
    w.finish()
}

/// Strict canonical decoder inverse to [`to_unified_bytes`].
pub(super) fn from_unified_bytes(bytes_after_magic: &[u8]) -> Result<super::ZkPiopProof, ZkVerifyError> {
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

    let ec_total = r.take_ext().ok_or_else(enc_err)?;
    let ec_main = r.take_ext().ok_or_else(enc_err)?;
    let outer_main = read_prod(&mut r).ok_or_else(enc_err)?;
    let outer_bus = read_prod(&mut r).ok_or_else(enc_err)?;
    let lo_sum = r.take_ext().ok_or_else(enc_err)?;
    let inner_lo = read_inner(&mut r).ok_or_else(enc_err)?;
    let inner_hi = read_inner(&mut r).ok_or_else(enc_err)?;
    let ec_collapse = EcCollapseProof {
        total_sum: ec_total,
        main_sum: ec_main,
        outer_main,
        outer_bus,
        lo_sum,
        inner_lo,
        inner_hi,
    };

    let fk_total = r.take_ext().ok_or_else(enc_err)?;
    let fk_outer = read_prod(&mut r).ok_or_else(enc_err)?;
    let fk_inner = read_inner(&mut r).ok_or_else(enc_err)?;
    let fk_collapse = FkCollapseProof { total_sum: fk_total, outer: fk_outer, inner: fk_inner };

    let whir_len = r.take_count(8).ok_or_else(enc_err)?;
    let whir_slice = r.take_aligned_bytes(whir_len).ok_or_else(enc_err)?;
    r.finish().ok_or_else(enc_err)?;

    let pair_proof = PairProof::from_packed_bytes(whir_slice).map_err(ZkVerifyError::Whir)?;
    Ok(super::ZkPiopProof {
        batch_commit,
        batch_rem_commit: None,
        psi_commit: Some(psi_commit),
        zerochecks: Vec::new(),
        inv_checks: Vec::new(),
        channel_check: None,
        anchor_eval: None,
        batch_rem_anchor: None,
        whir: WhirOpenings::Pair(pair_proof),
        phase2: Some(Phase2Opening { commit: p2_commit, anchor_eval: None, proof: None }),
        unified: Some(UnifiedLinkedProof {
            sumcheck,
            psi_evals,
            small_col_evals,
            ec_collapse,
            fk_collapse,
        }),
    })
}
