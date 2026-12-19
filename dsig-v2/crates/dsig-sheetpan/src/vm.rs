//! Straight-line SSA multi-bank vector virtual machine (`EvalVmBuilder` / `EvalVmProgram`)
//! executing inside `RowBinExtRegion` + `BinExtShoutSpec` across six compact lane formats:
//!
//! 1. **`Mul2` (`2` ops/lane, `2` queries/op)**: computes BOTH `hi = a * b` AND `lo = a * (1 ^ b) = a ^ hi`
//!    from a single `(a, b)` query pair (3x fewer queries for `eq_table` / `eq_at_index` / `eq_eval`).
//! 2. **`Dot2` (`2` products/lane + global running XOR sum, `2` queries/product)**: accumulates
//!    `run[l] = run[l-1] ^ a0*b0 ^ a1*b1`, so any length-`N` dot product uses `ceil(N/2)` lanes,
//!    with `4` queries per lane. An odd-length dot cancels the previous run in the spare product.
//!    A noninitial even-length dot uses `run[end] ^ run[start-1]`.
//! 3. **`Xor7` (`7` inputs -> `1` XOR sum/lane, `1` query/summand)**: single linear `RowBinExtRow`
//!    summing up to 7 arena values per lane.
//! 4. **`Fma2` (`2` general `a * b ^ c` ops/lane, `3` queries/op)**: general fused multiply-add.
//! 5. **`Dot2Pair` (`4` queries/lane)**: a standalone sum of two products.
//! 6. **`EqStep` (`5` queries/lane)**: an accumulator times two multilinear equality factors.
//!
//! Any lane bank may reside either directly in `arena_seg` (`0` mirror overhead) or in an external
//! `RowBinExtRegion` segment (`fold0`, `alg_aux`, `alg_extra`) whose outputs are mirrored compactly
//! into `arena_seg` via `LinkRangeRule`s (`8x` compression for `Dot2`/`Xor7`, `4x` for `Fma2`,
//! `2x` for `Mul2`). Static constants (`const_pool`) and `bshout` query addresses are hashed in
//! `S_KECCAK` directly into `step_vk_digest` for zero-circularity cryptographic binding.

use std::collections::HashMap;

use dsig_binfield::{BinExt, GF2_64};
use dsig_slab::word_ops::ShiftOp;
use dsig_slab::{Layout, SegId};

use crate::bshout::BinExtShoutValRange;
use crate::structured::{LaneRef, LinkRangeRule, RowBinExtLin, RowBinExtRegion, RowBinExtTerm};

/// Index of a 512-bit `BinExt` slot in the `BinExtShoutSpec` arena (`0 .. 2^log_k`).
pub type SlotId = u16;

/// One contiguous bank of `8`-slot lanes assigned to a single VM instruction format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmLaneBank {
    pub seg: SegId,
    pub lane_vars: usize,
    pub lane_start: usize,
    pub num_lanes: usize,
    /// When `seg != arena_seg`, lane outputs are mirrored via `LinkRangeRule`s into `arena_seg`
    /// starting at `mirror_lane_start` (ignored when `seg == arena_seg`).
    pub mirror_lane_start: usize,
}

impl VmLaneBank {
    #[inline]
    pub fn is_local(&self, arena_seg: SegId) -> bool {
        self.seg == arena_seg
    }
}

/// One `nz_bit`-gated zero-assertion slot range `(lane_start, lane_count, slot_idx)` inside `arena_seg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmAssertRange {
    pub lane_start: usize,
    pub lane_count: usize,
    pub slot_idx: usize,
}

/// Fixed geometry of an [`EvalVmProgram`] across `arena_seg` and optional external `RowBinExtRegion` banks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalVmGeometry {
    pub arena_seg: SegId,
    pub arena_lane_vars: usize,
    /// Ordered pool of free `SlotId`s inside `arena_seg` available for `const_pool`.
    pub const_slots: Vec<SlotId>,
    pub mul2_banks: Vec<VmLaneBank>,
    pub dot2_banks: Vec<VmLaneBank>,
    pub dot2_pair_banks: Vec<VmLaneBank>,
    pub eq2_banks: Vec<VmLaneBank>,
    pub xor7_banks: Vec<VmLaneBank>,
    pub fma2_banks: Vec<VmLaneBank>,
    /// `nz_bit`-gated assertion slot ranges inside `arena_seg` (can reuse free slots of `SumcheckChain`).
    pub assert_ranges: Vec<VmAssertRange>,
    /// Fixed `arena_seg` `(lane, slot)` holding `nz_bit` (`0` at `height == 0`, `1` at `height >= 1`).
    pub nz_bit_lane: usize,
    pub nz_bit_slot: u32,
}

impl EvalVmGeometry {
    /// Convenience builder placing all banks contiguously inside `arena_seg`.
    #[allow(clippy::too_many_arguments)]
    pub fn single_segment(
        arena_seg: SegId,
        arena_lane_vars: usize,
        const_lane_start: usize,
        const_lanes: usize,
        mul2_lane_start: usize,
        mul2_lanes: usize,
        dot2_lane_start: usize,
        dot2_lanes: usize,
        xor7_lane_start: usize,
        xor7_lanes: usize,
        fma2_lane_start: usize,
        fma2_lanes: usize,
        assert_lane_start: usize,
        assert_lanes: usize,
        nz_bit_lane: usize,
        nz_bit_slot: u32,
    ) -> Self {
        let const_slots: Vec<SlotId> =
            ((const_lane_start * 8)..((const_lane_start + const_lanes) * 8)).map(|s| s as SlotId).collect();
        let mk = |start: usize, n: usize| {
            if n == 0 {
                Vec::new()
            } else {
                vec![VmLaneBank {
                    seg: arena_seg,
                    lane_vars: arena_lane_vars,
                    lane_start: start,
                    num_lanes: n,
                    mirror_lane_start: 0,
                }]
            }
        };
        let assert_ranges = if assert_lanes == 0 {
            Vec::new()
        } else {
            (0..8)
                .map(|s| VmAssertRange { lane_start: assert_lane_start, lane_count: assert_lanes, slot_idx: s })
                .collect()
        };
        Self {
            arena_seg,
            arena_lane_vars,
            const_slots,
            mul2_banks: mk(mul2_lane_start, mul2_lanes),
            dot2_banks: mk(dot2_lane_start, dot2_lanes),
            dot2_pair_banks: Vec::new(),
            eq2_banks: Vec::new(),
            xor7_banks: mk(xor7_lane_start, xor7_lanes),
            fma2_banks: mk(fma2_lane_start, fma2_lanes),
            assert_ranges,
            nz_bit_lane,
            nz_bit_slot,
        }
    }

    #[inline]
    pub fn max_consts(&self) -> usize {
        self.const_slots.len()
    }

    #[inline]
    pub fn zero_slot(&self) -> SlotId {
        self.const_slots[0]
    }

    #[inline]
    pub fn max_asserts(&self) -> usize {
        self.assert_ranges.iter().map(|r| r.lane_count).sum()
    }

    pub fn total_bshout_queries(&self) -> usize {
        let m: usize = self.mul2_banks.iter().map(|b| b.num_lanes * 4).sum();
        let d: usize = self.dot2_banks.iter().map(|b| b.num_lanes * 4).sum();
        let dp: usize = self.dot2_pair_banks.iter().map(|b| b.num_lanes * 4).sum();
        let eq: usize = self.eq2_banks.iter().map(|b| b.num_lanes * 5).sum();
        let x: usize = self.xor7_banks.iter().map(|b| b.num_lanes * 7).sum();
        let f: usize = self.fma2_banks.iter().map(|b| b.num_lanes * 6).sum();
        m + d + dp + eq + x + f + self.max_asserts()
    }

    /// Arena `SlotId` of `(hi, lo)` for `Mul2` `(bank_idx, op_in_bank)` (`op_in_bank in 0 .. 2*num_lanes`).
    pub fn mul2_out_slots(&self, bank_idx: usize, op_in_bank: usize) -> (SlotId, SlotId) {
        let b = self.mul2_banks[bank_idx];
        let lane_off = op_in_bank / 2;
        let sub = op_in_bank % 2;
        if b.is_local(self.arena_seg) {
            let base = (b.lane_start + lane_off) * 8 + sub * 4 + 2;
            (base as SlotId, (base + 1) as SlotId)
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(2));
            let c = b.num_lanes / 2;
            let chunk = lane_off / c;
            let t = lane_off % c;
            let base = (b.mirror_lane_start + t) * 8 + chunk * 4 + sub * 2;
            (base as SlotId, (base + 1) as SlotId)
        }
    }

    /// Arena `SlotId` of running-sum `slot 7` for `Dot2` `(bank_idx, lane_off)`.
    pub fn dot2_run_slot(&self, bank_idx: usize, lane_off: usize) -> SlotId {
        let b = self.dot2_banks[bank_idx];
        if b.is_local(self.arena_seg) {
            ((b.lane_start + lane_off) * 8 + 7) as SlotId
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(8));
            let c = b.num_lanes / 8;
            let chunk = lane_off / c;
            let t = lane_off % c;
            ((b.mirror_lane_start + t) * 8 + chunk) as SlotId
        }
    }

    /// Arena `SlotId` of output `slot 7` for `Dot2Pair` `(bank_idx, lane_off)`.
    pub fn dot2_pair_out_slot(&self, bank_idx: usize, lane_off: usize) -> SlotId {
        let b = self.dot2_pair_banks[bank_idx];
        if b.is_local(self.arena_seg) {
            ((b.lane_start + lane_off) * 8 + 7) as SlotId
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(8));
            let c = b.num_lanes / 8;
            let chunk = lane_off / c;
            let t = lane_off % c;
            ((b.mirror_lane_start + t) * 8 + chunk) as SlotId
        }
    }

    /// Arena `SlotId` of output `slot 7` for `EqStep` `(bank_idx, lane_off)`.
    pub fn eq2_out_slot(&self, bank_idx: usize, lane_off: usize) -> SlotId {
        let b = self.eq2_banks[bank_idx];
        if b.is_local(self.arena_seg) {
            ((b.lane_start + lane_off) * 8 + 7) as SlotId
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(8));
            let c = b.num_lanes / 8;
            let chunk = lane_off / c;
            let t = lane_off % c;
            ((b.mirror_lane_start + t) * 8 + chunk) as SlotId
        }
    }

    /// Arena `SlotId` of output `slot 7` for `Xor7` `(bank_idx, lane_off)`.
    pub fn xor7_out_slot(&self, bank_idx: usize, lane_off: usize) -> SlotId {
        let b = self.xor7_banks[bank_idx];
        if b.is_local(self.arena_seg) {
            ((b.lane_start + lane_off) * 8 + 7) as SlotId
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(8));
            let c = b.num_lanes / 8;
            let chunk = lane_off / c;
            let t = lane_off % c;
            ((b.mirror_lane_start + t) * 8 + chunk) as SlotId
        }
    }

    /// Arena `SlotId` of output for `Fma2` `(bank_idx, op_in_bank)` (`op_in_bank in 0 .. 2*num_lanes`).
    pub fn fma2_out_slot(&self, bank_idx: usize, op_in_bank: usize) -> SlotId {
        let b = self.fma2_banks[bank_idx];
        let lane_off = op_in_bank / 2;
        let sub = op_in_bank % 2;
        if b.is_local(self.arena_seg) {
            ((b.lane_start + lane_off) * 8 + sub * 4 + 3) as SlotId
        } else {
            debug_assert!(b.num_lanes.is_multiple_of(4));
            let c = b.num_lanes / 4;
            let chunk = lane_off / c;
            let t = lane_off % c;
            ((b.mirror_lane_start + t) * 8 + chunk * 2 + sub) as SlotId
        }
    }

    /// Emit all `RowBinExtRow`s belonging to `region.seg` into `region`.
    pub fn emit_rows_for_region(&self, region: &mut RowBinExtRegion) {
        assert_eq!(region.slot_vars, 3);
        let seg = region.seg;

        for b in self.mul2_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            // Op 0: `s0 * s1 ^ s2 == 0` and `s0 ^ s2 ^ s3 == 0`.
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(0), RowBinExtLin::same(1), RowBinExtLin::same(2));
            region.push_lin(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(0).with_term(RowBinExtTerm::same(2)).with_term(RowBinExtTerm::same(3)),
            );
            // Op 1: `s4 * s5 ^ s6 == 0` and `s4 ^ s6 ^ s7 == 0`.
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(4), RowBinExtLin::same(5), RowBinExtLin::same(6));
            region.push_lin(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(4).with_term(RowBinExtTerm::same(6)).with_term(RowBinExtTerm::same(7)),
            );
        }

        for b in self.dot2_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            // `s0 * s1 ^ s4 == 0`, `s2 * s3 ^ s5 == 0`, `s4 ^ s5 ^ s6 == 0`.
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(0), RowBinExtLin::same(1), RowBinExtLin::same(4));
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(2), RowBinExtLin::same(3), RowBinExtLin::same(5));
            region.push_lin(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(4).with_term(RowBinExtTerm::same(5)).with_term(RowBinExtTerm::same(6)),
            );
            // Running XOR sum in `slot 7`: `l == 0 -> s7 == s6`; `l >= 1 -> s7 == Shift(-1).s7 ^ s6`.
            region.push_lin(
                b.lane_start,
                1,
                RowBinExtLin::same(6).with_term(RowBinExtTerm::same(7)),
            );
            if b.num_lanes > 1 {
                region.push_lin(
                    b.lane_start + 1,
                    b.num_lanes - 1,
                    RowBinExtLin::same(6)
                        .with_term(RowBinExtTerm::same(7))
                        .with_term(RowBinExtTerm::shifted(7, 0, -1)),
                );
            }
        }

        for b in self.dot2_pair_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            // Standalone length-2 dot product: `s0 * s1 ^ s2 * s3 == s7` (zero running sum, zero Fma2 overhead).
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(0), RowBinExtLin::same(1), RowBinExtLin::same(4));
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(2), RowBinExtLin::same(3), RowBinExtLin::same(5));
            region.push_lin(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(4).with_term(RowBinExtTerm::same(5)).with_term(RowBinExtTerm::same(7)),
            );
        }

        for b in self.eq2_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            // 2-bit `eq_eval` step: `s4 = (1 ^ s0 ^ s1) * (1 ^ s2 ^ s3)`, `s7 = s5 * s4`.
            region.push_mul(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::constant(BinExt::ONE).with_term(RowBinExtTerm::same(0)).with_term(RowBinExtTerm::same(1)),
                RowBinExtLin::constant(BinExt::ONE).with_term(RowBinExtTerm::same(2)).with_term(RowBinExtTerm::same(3)),
                RowBinExtLin::same(4),
            );
            region.push_mul(b.lane_start, b.num_lanes, RowBinExtLin::same(5), RowBinExtLin::same(4), RowBinExtLin::same(7));
        }

        for b in self.xor7_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            let mut lin = RowBinExtLin::zero();
            for s in 0..8u32 {
                lin = lin.with_term(RowBinExtTerm::same(s));
            }
            region.push_lin(b.lane_start, b.num_lanes, lin);
        }

        for b in self.fma2_banks.iter().filter(|b| b.seg == seg && b.num_lanes > 0) {
            region.push_mul(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(0),
                RowBinExtLin::same(1),
                RowBinExtLin::same(2).with_term(RowBinExtTerm::same(3)),
            );
            region.push_mul(
                b.lane_start,
                b.num_lanes,
                RowBinExtLin::same(4),
                RowBinExtLin::same(5),
                RowBinExtLin::same(6).with_term(RowBinExtTerm::same(7)),
            );
        }

        if seg == self.arena_seg {
            let nz = RowBinExtLin::zero().with_term(RowBinExtTerm {
                slot: self.nz_bit_slot,
                frob: 0,
                gf64_word: None,
                lane_ref: LaneRef::Fixed(self.nz_bit_lane as u32),
            });
            for ar in &self.assert_ranges {
                if ar.lane_count > 0 {
                    region.push_mul(
                        ar.lane_start,
                        ar.lane_count,
                        RowBinExtLin::same(ar.slot_idx as u32),
                        nz.clone(),
                        RowBinExtLin::zero(),
                    );
                }
            }
        }
    }

    /// Emit `LinkRangeRule`s mirroring external (`seg != arena_seg`) bank outputs into `arena_seg`.
    pub fn emit_mirror_links(&self, out: &mut Vec<LinkRangeRule>) {
        // Mul2: 2 chunks mirroring slots [2, 3, 6, 7] -> [4*k + 0..4].
        for b in &self.mul2_banks {
            if b.is_local(self.arena_seg) || b.num_lanes == 0 {
                continue;
            }
            assert!(b.num_lanes.is_multiple_of(2));
            let c = b.num_lanes / 2;
            for chunk in 0..2usize {
                let mut pairs = Vec::with_capacity(20);
                for (i, src_slot) in [2usize, 3, 6, 7].into_iter().enumerate() {
                    let dst_slot = chunk * 4 + i;
                    for limb in 0..5usize {
                        pairs.push((src_slot * 8 + limb, dst_slot * 8 + limb));
                    }
                }
                out.push(LinkRangeRule {
                    src_seg: b.seg,
                    src_word_base: (b.lane_start + chunk * c) * 64,
                    src_stride_log: 6,
                    dst_seg: self.arena_seg,
                    dst_word_base: b.mirror_lane_start * 64,
                    dst_stride_log: 6,
                    count: c,
                    word_pairs: pairs,
                });
            }
        }
        // Dot2, Dot2Pair, EqStep, & Xor7: 8 chunks mirroring slot 7 -> slot `chunk`.
        for b in self
            .dot2_banks
            .iter()
            .chain(&self.dot2_pair_banks)
            .chain(&self.eq2_banks)
            .chain(&self.xor7_banks)
        {
            if b.is_local(self.arena_seg) || b.num_lanes == 0 {
                continue;
            }
            assert!(b.num_lanes.is_multiple_of(8));
            let c = b.num_lanes / 8;
            for chunk in 0..8usize {
                let pairs: Vec<(usize, usize)> = (0..5usize).map(|limb| (7 * 8 + limb, chunk * 8 + limb)).collect();
                out.push(LinkRangeRule {
                    src_seg: b.seg,
                    src_word_base: (b.lane_start + chunk * c) * 64,
                    src_stride_log: 6,
                    dst_seg: self.arena_seg,
                    dst_word_base: b.mirror_lane_start * 64,
                    dst_stride_log: 6,
                    count: c,
                    word_pairs: pairs,
                });
            }
        }
        // Fma2: 4 chunks mirroring slots [3, 7] -> [2*k, 2*k+1].
        for b in &self.fma2_banks {
            if b.is_local(self.arena_seg) || b.num_lanes == 0 {
                continue;
            }
            assert!(b.num_lanes.is_multiple_of(4));
            let c = b.num_lanes / 4;
            for chunk in 0..4usize {
                let mut pairs = Vec::with_capacity(10);
                for (i, src_slot) in [3usize, 7].into_iter().enumerate() {
                    let dst_slot = chunk * 2 + i;
                    for limb in 0..5usize {
                        pairs.push((src_slot * 8 + limb, dst_slot * 8 + limb));
                    }
                }
                out.push(LinkRangeRule {
                    src_seg: b.seg,
                    src_word_base: (b.lane_start + chunk * c) * 64,
                    src_stride_log: 6,
                    dst_seg: self.arena_seg,
                    dst_word_base: b.mirror_lane_start * 64,
                    dst_stride_log: 6,
                    count: c,
                    word_pairs: pairs,
                });
            }
        }
    }

    /// Emit `BinExtShoutValRange` entries starting at `q_start` covering every bank's input slots
    /// and every assertion slot, returning the next free `q_start`.
    pub fn emit_bshout_val_ranges(&self, q_start: usize, out: &mut Vec<BinExtShoutValRange>) -> usize {
        let mut cur = q_start;
        let mut push_bank = |b: &VmLaneBank, slots: &[usize]| {
            if b.num_lanes == 0 {
                return;
            }
            for &s in slots {
                out.push(BinExtShoutValRange {
                    q_start: cur,
                    count: b.num_lanes,
                    seg: b.seg,
                    lane_vars: b.lane_vars,
                    slot_vars: 3,
                    lane_start: b.lane_start,
                    slot_idx: s,
                });
                cur += b.num_lanes;
            }
        };
        for b in &self.mul2_banks {
            push_bank(b, &[0, 1, 4, 5]);
        }
        for b in &self.dot2_banks {
            push_bank(b, &[0, 1, 2, 3]);
        }
        for b in &self.dot2_pair_banks {
            push_bank(b, &[0, 1, 2, 3]);
        }
        for b in &self.eq2_banks {
            push_bank(b, &[0, 1, 2, 3, 5]);
        }
        for b in &self.xor7_banks {
            push_bank(b, &[0, 1, 2, 3, 4, 5, 6]);
        }
        for b in &self.fma2_banks {
            push_bank(b, &[0, 1, 2, 4, 5, 6]);
        }
        for ar in &self.assert_ranges {
            if ar.lane_count > 0 {
                out.push(BinExtShoutValRange {
                    q_start: cur,
                    count: ar.lane_count,
                    seg: self.arena_seg,
                    lane_vars: self.arena_lane_vars,
                    slot_vars: 3,
                    lane_start: ar.lane_start,
                    slot_idx: ar.slot_idx,
                });
                cur += ar.lane_count;
            }
        }
        cur
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mul2Op {
    pub a: SlotId,
    pub b: SlotId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dot2LaneOp {
    pub a0: SlotId,
    pub b0: SlotId,
    pub a1: SlotId,
    pub b1: SlotId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Eq2LaneOp {
    pub a0: SlotId,
    pub b0: SlotId,
    pub a1: SlotId,
    pub b1: SlotId,
    pub acc: SlotId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Xor7LaneOp {
    pub x: [SlotId; 7],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fma2Op {
    pub a: SlotId,
    pub b: SlotId,
    pub c: SlotId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmStepRef {
    Mul2 { bank: usize, op: usize },
    Dot2 { bank: usize, lane: usize },
    Dot2Pair { bank: usize, lane: usize },
    Eq2 { bank: usize, lane: usize },
    Xor7 { bank: usize, lane: usize },
    Fma2 { bank: usize, op: usize },
}

/// Compiled static multi-bank VM program.
#[derive(Clone, Debug)]
pub struct EvalVmProgram {
    pub geom: EvalVmGeometry,
    pub const_pool: Vec<BinExt>,
    pub mul2_ops: Vec<Vec<Mul2Op>>,
    pub dot2_ops: Vec<Vec<Dot2LaneOp>>,
    pub dot2_pair_ops: Vec<Vec<Dot2LaneOp>>,
    pub eq2_ops: Vec<Vec<Eq2LaneOp>>,
    pub xor7_ops: Vec<Vec<Xor7LaneOp>>,
    pub fma2_ops: Vec<Vec<Fma2Op>>,
    pub exec_order: Vec<VmStepRef>,
    pub assert_addrs: Vec<SlotId>,
}

impl EvalVmProgram {
    /// Return the flat list of `geom.total_bshout_queries()` arena addresses matching
    /// [`EvalVmGeometry::emit_bshout_val_ranges`] order.
    pub fn bshout_query_addrs(&self) -> Vec<usize> {
        let z = self.geom.zero_slot() as usize;
        let mut addrs = Vec::with_capacity(self.geom.total_bshout_queries());

        for (bi, b) in self.geom.mul2_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.mul2_ops[bi];
            let get = |idx: usize| ops.get(idx).copied().unwrap_or(Mul2Op { a: z as SlotId, b: z as SlotId });
            for l in 0..b.num_lanes { addrs.push(get(2 * l).a as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l).b as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l + 1).a as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l + 1).b as usize); }
        }
        for (bi, b) in self.geom.dot2_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.dot2_ops[bi];
            let get = |l: usize| {
                ops.get(l).copied().unwrap_or(Dot2LaneOp { a0: z as SlotId, b0: z as SlotId, a1: z as SlotId, b1: z as SlotId })
            };
            for l in 0..b.num_lanes { addrs.push(get(l).a0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).a1 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b1 as usize); }
        }
        for (bi, b) in self.geom.dot2_pair_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.dot2_pair_ops[bi];
            let get = |l: usize| {
                ops.get(l).copied().unwrap_or(Dot2LaneOp { a0: z as SlotId, b0: z as SlotId, a1: z as SlotId, b1: z as SlotId })
            };
            for l in 0..b.num_lanes { addrs.push(get(l).a0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).a1 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b1 as usize); }
        }
        for (bi, b) in self.geom.eq2_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.eq2_ops[bi];
            let get = |l: usize| {
                ops.get(l).copied().unwrap_or(Eq2LaneOp {
                    a0: z as SlotId,
                    b0: z as SlotId,
                    a1: z as SlotId,
                    b1: z as SlotId,
                    acc: z as SlotId,
                })
            };
            for l in 0..b.num_lanes { addrs.push(get(l).a0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b0 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).a1 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).b1 as usize); }
            for l in 0..b.num_lanes { addrs.push(get(l).acc as usize); }
        }
        for (bi, b) in self.geom.xor7_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.xor7_ops[bi];
            let get = |l: usize| ops.get(l).copied().unwrap_or(Xor7LaneOp { x: [z as SlotId; 7] });
            for s in 0..7usize {
                for l in 0..b.num_lanes {
                    addrs.push(get(l).x[s] as usize);
                }
            }
        }
        for (bi, b) in self.geom.fma2_banks.iter().enumerate() {
            if b.num_lanes == 0 {
                continue;
            }
            let ops = &self.fma2_ops[bi];
            let get = |idx: usize| ops.get(idx).copied().unwrap_or(Fma2Op { a: z as SlotId, b: z as SlotId, c: z as SlotId });
            for l in 0..b.num_lanes { addrs.push(get(2 * l).a as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l).b as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l).c as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l + 1).a as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l + 1).b as usize); }
            for l in 0..b.num_lanes { addrs.push(get(2 * l + 1).c as usize); }
        }
        let mut a_idx = 0usize;
        for ar in &self.geom.assert_ranges {
            for _ in 0..ar.lane_count {
                addrs.push(self.assert_addrs.get(a_idx).copied().unwrap_or(z as SlotId) as usize);
                a_idx += 1;
            }
        }
        debug_assert_eq!(addrs.len(), self.geom.total_bshout_queries());
        addrs
    }

    /// Execute the program directly on the full table `words`, writing `const_pool`, every active
    /// and idle bank lane, every external mirror slot in `arena_seg`, and every assertion slot.
    pub fn execute(&self, layout: &Layout, words: &mut [u64]) {
        let arena_seg = self.geom.arena_seg;
        let read_arena = |words: &[u64], slot: SlotId| -> BinExt {
            let sw = &words[layout.word_range(arena_seg)];
            RowBinExtRegion::read_slot(sw, 3, (slot as usize) >> 3, (slot as usize) & 7)
        };
        let write_slot = |words: &mut [u64], seg: SegId, lane: usize, slot: usize, val: BinExt| {
            let sw = &mut words[layout.word_range(seg)];
            RowBinExtRegion::write_slot(sw, 3, lane, slot, val);
        };
        let write_arena = |words: &mut [u64], slot: SlotId, val: BinExt| {
            let sw = &mut words[layout.word_range(arena_seg)];
            RowBinExtRegion::write_slot(sw, 3, (slot as usize) >> 3, (slot as usize) & 7, val);
        };

        // 1. Write constant pool into `arena_seg`.
        for (i, &slot) in self.geom.const_slots.iter().enumerate() {
            let v = self.const_pool.get(i).copied().unwrap_or(BinExt::ZERO);
            write_arena(words, slot, v);
        }

        // 2. Track running XOR sums per `Dot2` bank (initialized to ZERO).
        let mut dot_running = vec![BinExt::ZERO; self.geom.dot2_banks.len()];
        let mut dot_filled = vec![0usize; self.geom.dot2_banks.len()];

        // 3. Execute all instructions in exact SSA topological order.
        for &step in &self.exec_order {
            match step {
                VmStepRef::Mul2 { bank, op } => {
                    let b = self.geom.mul2_banks[bank];
                    let ins = self.mul2_ops[bank][op];
                    let va = read_arena(words, ins.a);
                    let vb = read_arena(words, ins.b);
                    let hi = va * vb;
                    let lo = va ^ hi;
                    let lane = b.lane_start + (op / 2);
                    let off = (op % 2) * 4;
                    write_slot(words, b.seg, lane, off, va);
                    write_slot(words, b.seg, lane, off + 1, vb);
                    write_slot(words, b.seg, lane, off + 2, hi);
                    write_slot(words, b.seg, lane, off + 3, lo);
                    if !b.is_local(arena_seg) {
                        let (s_hi, s_lo) = self.geom.mul2_out_slots(bank, op);
                        write_arena(words, s_hi, hi);
                        write_arena(words, s_lo, lo);
                    }
                }
                VmStepRef::Dot2 { bank, lane: lane_off } => {
                    let b = self.geom.dot2_banks[bank];
                    let ins = self.dot2_ops[bank][lane_off];
                    debug_assert_eq!(lane_off, dot_filled[bank]);
                    let va0 = read_arena(words, ins.a0);
                    let vb0 = read_arena(words, ins.b0);
                    let va1 = read_arena(words, ins.a1);
                    let vb1 = read_arena(words, ins.b1);
                    let p0 = va0 * vb0;
                    let p1 = va1 * vb1;
                    let pair = p0 ^ p1;
                    let run = dot_running[bank] ^ pair;
                    dot_running[bank] = run;
                    dot_filled[bank] = lane_off + 1;
                    let lane = b.lane_start + lane_off;
                    write_slot(words, b.seg, lane, 0, va0);
                    write_slot(words, b.seg, lane, 1, vb0);
                    write_slot(words, b.seg, lane, 2, va1);
                    write_slot(words, b.seg, lane, 3, vb1);
                    write_slot(words, b.seg, lane, 4, p0);
                    write_slot(words, b.seg, lane, 5, p1);
                    write_slot(words, b.seg, lane, 6, pair);
                    write_slot(words, b.seg, lane, 7, run);
                    if !b.is_local(arena_seg) {
                        let s_run = self.geom.dot2_run_slot(bank, lane_off);
                        write_arena(words, s_run, run);
                    }
                }
                VmStepRef::Dot2Pair { bank, lane: lane_off } => {
                    let b = self.geom.dot2_pair_banks[bank];
                    let ins = self.dot2_pair_ops[bank][lane_off];
                    let va0 = read_arena(words, ins.a0);
                    let vb0 = read_arena(words, ins.b0);
                    let va1 = read_arena(words, ins.a1);
                    let vb1 = read_arena(words, ins.b1);
                    let p0 = va0 * vb0;
                    let p1 = va1 * vb1;
                    let out = p0 ^ p1;
                    let lane = b.lane_start + lane_off;
                    write_slot(words, b.seg, lane, 0, va0);
                    write_slot(words, b.seg, lane, 1, vb0);
                    write_slot(words, b.seg, lane, 2, va1);
                    write_slot(words, b.seg, lane, 3, vb1);
                    write_slot(words, b.seg, lane, 4, p0);
                    write_slot(words, b.seg, lane, 5, p1);
                    write_slot(words, b.seg, lane, 6, BinExt::ZERO);
                    write_slot(words, b.seg, lane, 7, out);
                    if !b.is_local(arena_seg) {
                        let s_out = self.geom.dot2_pair_out_slot(bank, lane_off);
                        write_arena(words, s_out, out);
                    }
                }
                VmStepRef::Eq2 { bank, lane: lane_off } => {
                    let b = self.geom.eq2_banks[bank];
                    let ins = self.eq2_ops[bank][lane_off];
                    let va0 = read_arena(words, ins.a0);
                    let vb0 = read_arena(words, ins.b0);
                    let va1 = read_arena(words, ins.a1);
                    let vb1 = read_arena(words, ins.b1);
                    let vacc = read_arena(words, ins.acc);
                    let e0 = BinExt::ONE ^ va0 ^ vb0;
                    let e1 = BinExt::ONE ^ va1 ^ vb1;
                    let e01 = e0 * e1;
                    let out = vacc * e01;
                    let lane = b.lane_start + lane_off;
                    write_slot(words, b.seg, lane, 0, va0);
                    write_slot(words, b.seg, lane, 1, vb0);
                    write_slot(words, b.seg, lane, 2, va1);
                    write_slot(words, b.seg, lane, 3, vb1);
                    write_slot(words, b.seg, lane, 4, e01);
                    write_slot(words, b.seg, lane, 5, vacc);
                    write_slot(words, b.seg, lane, 6, BinExt::ZERO);
                    write_slot(words, b.seg, lane, 7, out);
                    if !b.is_local(arena_seg) {
                        let s_out = self.geom.eq2_out_slot(bank, lane_off);
                        write_arena(words, s_out, out);
                    }
                }
                VmStepRef::Xor7 { bank, lane: lane_off } => {
                    let b = self.geom.xor7_banks[bank];
                    let ins = self.xor7_ops[bank][lane_off];
                    let mut acc = BinExt::ZERO;
                    let lane = b.lane_start + lane_off;
                    for s in 0..7usize {
                        let v = read_arena(words, ins.x[s]);
                        write_slot(words, b.seg, lane, s, v);
                        acc ^= v;
                    }
                    write_slot(words, b.seg, lane, 7, acc);
                    if !b.is_local(arena_seg) {
                        let s_out = self.geom.xor7_out_slot(bank, lane_off);
                        write_arena(words, s_out, acc);
                    }
                }
                VmStepRef::Fma2 { bank, op } => {
                    let b = self.geom.fma2_banks[bank];
                    let ins = self.fma2_ops[bank][op];
                    let va = read_arena(words, ins.a);
                    let vb = read_arena(words, ins.b);
                    let vc = read_arena(words, ins.c);
                    let out = (va * vb) ^ vc;
                    let lane = b.lane_start + (op / 2);
                    let off = (op % 2) * 4;
                    write_slot(words, b.seg, lane, off, va);
                    write_slot(words, b.seg, lane, off + 1, vb);
                    write_slot(words, b.seg, lane, off + 2, vc);
                    write_slot(words, b.seg, lane, off + 3, out);
                    if !b.is_local(arena_seg) {
                        let s_out = self.geom.fma2_out_slot(bank, op);
                        write_arena(words, s_out, out);
                    }
                }
            }
        }

        // 4. Propagate running XOR sum into trailing idle `Dot2` lanes so `Shift(-1)` holds everywhere!
        for (bi, b) in self.geom.dot2_banks.iter().enumerate() {
            let run = dot_running[bi];
            for lane_off in dot_filled[bi]..b.num_lanes {
                let lane = b.lane_start + lane_off;
                for s in 0..7 {
                    write_slot(words, b.seg, lane, s, BinExt::ZERO);
                }
                write_slot(words, b.seg, lane, 7, run);
                if !b.is_local(arena_seg) {
                    let s_run = self.geom.dot2_run_slot(bi, lane_off);
                    write_arena(words, s_run, run);
                }
            }
        }

        // 4b. Fill idle `EqStep` lanes (`s0 = s1 = s2 = s3 = s5 = 0 -> s4 = 1 * 1 = 1, s7 = 0`)!
        for (bi, b) in self.geom.eq2_banks.iter().enumerate() {
            for lane_off in self.eq2_ops[bi].len()..b.num_lanes {
                let lane = b.lane_start + lane_off;
                for s in 0..8 {
                    write_slot(words, b.seg, lane, s, if s == 4 { BinExt::ONE } else { BinExt::ZERO });
                }
                if !b.is_local(arena_seg) {
                    let s_out = self.geom.eq2_out_slot(bi, lane_off);
                    write_arena(words, s_out, BinExt::ZERO);
                }
            }
        }

        // 5. Populate `nz_bit`-gated assertion slots.
        let z_slot = self.geom.zero_slot();
        let mut a_idx = 0usize;
        for ar in &self.geom.assert_ranges {
            for l_off in 0..ar.lane_count {
                let src = self.assert_addrs.get(a_idx).copied().unwrap_or(z_slot);
                let val = read_arena(words, src);
                write_slot(words, arena_seg, ar.lane_start + l_off, ar.slot_idx, val);
                a_idx += 1;
            }
        }
    }
}

/// The first resource that ran out during compilation, with utilization at that point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalVmCapacityError {
    pub resource: &'static str,
    pub usage: String,
}

impl core::fmt::Display for EvalVmCapacityError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "EvalVm {} capacity exceeded ({})", self.resource, self.usage)
    }
}

impl std::error::Error for EvalVmCapacityError {}

/// SSA builder emitting compact CSE-deduplicated multi-bank instructions into an [`EvalVmProgram`].
/// Capacity failures are sticky. [`Self::try_finish`] rejects the entire program if any allocation failed.
pub struct EvalVmBuilder {
    capacity_error: Option<EvalVmCapacityError>,
    geom: EvalVmGeometry,
    const_pool: Vec<BinExt>,
    const_map: HashMap<[u64; 5], SlotId>,
    mul2_ops: Vec<Vec<Mul2Op>>,
    dot2_ops: Vec<Vec<Dot2LaneOp>>,
    dot2_pair_ops: Vec<Vec<Dot2LaneOp>>,
    eq2_ops: Vec<Vec<Eq2LaneOp>>,
    xor7_ops: Vec<Vec<Xor7LaneOp>>,
    fma2_ops: Vec<Vec<Fma2Op>>,
    exec_order: Vec<VmStepRef>,
    /// Cache for `Mul2` `(a, b) -> (hi = a*b, lo = a*(1^b))` (asymmetric in `a, b` because `lo = a ^ a*b`).
    mul2_cache: HashMap<(SlotId, SlotId), (SlotId, SlotId)>,
    /// Both outputs of a split XOR back to the prefix, so sibling
    /// selectors can be combined without issuing an arithmetic instruction.
    sibling: HashMap<SlotId, (SlotId, SlotId)>,
    /// Symmetric cache for `a * b` regardless of operand order.
    mul_sym_cache: HashMap<(SlotId, SlotId), SlotId>,
    fma_cache: HashMap<(SlotId, SlotId, SlotId), SlotId>,
    dot2_pair_cache: HashMap<[(SlotId, SlotId); 2], SlotId>,
    eq2_cache: HashMap<([(SlotId, SlotId); 2], SlotId), SlotId>,
    xor7_cache: HashMap<[SlotId; 7], SlotId>,
    assert_addrs: Vec<SlotId>,
    zero: SlotId,
    one: SlotId,
    eq_idx_cache: HashMap<(Vec<SlotId>, usize), SlotId>,
    eq_shift_cache: HashMap<(Vec<SlotId>, Vec<SlotId>, usize, usize, usize), SlotId>,
    carry_dp_cache: HashMap<(Vec<SlotId>, Vec<SlotId>, usize), (SlotId, SlotId)>,
    eq_range_cache: HashMap<(Vec<SlotId>, usize, usize), SlotId>,
    eq_table_cache: HashMap<Vec<SlotId>, Vec<SlotId>>,
    pow_cache: HashMap<(SlotId, u64), SlotId>,
    geom_prod_cache: HashMap<(SlotId, Vec<SlotId>), SlotId>,
    dot_cache: HashMap<Vec<(SlotId, SlotId)>, SlotId>,
    sum_xor_cache: HashMap<Vec<SlotId>, SlotId>,
    eq_eval_cache: HashMap<Vec<(SlotId, SlotId)>, SlotId>,
}

impl EvalVmBuilder {
    pub fn new(geom: EvalVmGeometry) -> Self {
        let mul2_ops = vec![Vec::new(); geom.mul2_banks.len()];
        let dot2_ops = vec![Vec::new(); geom.dot2_banks.len()];
        let dot2_pair_ops = vec![Vec::new(); geom.dot2_pair_banks.len()];
        let eq2_ops = vec![Vec::new(); geom.eq2_banks.len()];
        let xor7_ops = vec![Vec::new(); geom.xor7_banks.len()];
        let fma2_ops = vec![Vec::new(); geom.fma2_banks.len()];
        let mut b = Self {
            capacity_error: None,
            geom,
            const_pool: Vec::new(),
            const_map: HashMap::new(),
            mul2_ops,
            dot2_ops,
            dot2_pair_ops,
            eq2_ops,
            xor7_ops,
            fma2_ops,
            exec_order: Vec::new(),
            mul2_cache: HashMap::new(),
            sibling: HashMap::new(),
            mul_sym_cache: HashMap::new(),
            fma_cache: HashMap::new(),
            dot2_pair_cache: HashMap::new(),
            eq2_cache: HashMap::new(),
            xor7_cache: HashMap::new(),
            assert_addrs: Vec::new(),
            zero: 0,
            one: 0,
            eq_idx_cache: HashMap::new(),
            eq_shift_cache: HashMap::new(),
            carry_dp_cache: HashMap::new(),
            eq_range_cache: HashMap::new(),
            eq_table_cache: HashMap::new(),
            pow_cache: HashMap::new(),
            geom_prod_cache: HashMap::new(),
            dot_cache: HashMap::new(),
            sum_xor_cache: HashMap::new(),
            eq_eval_cache: HashMap::new(),
        };
        b.zero = b.const_ext(BinExt::ZERO);
        b.one = b.const_ext(BinExt::ONE);
        b
    }

    #[inline]
    pub fn zero(&self) -> SlotId {
        self.zero
    }

    #[inline]
    pub fn one(&self) -> SlotId {
        self.one
    }

    pub fn used_mul2_lanes(&self) -> usize {
        self.mul2_ops.iter().map(|v| v.len().div_ceil(2)).sum()
    }

    pub fn used_dot2_lanes(&self) -> usize {
        self.dot2_ops.iter().map(Vec::len).sum()
    }

    pub fn used_dot2_pair_lanes(&self) -> usize {
        self.dot2_pair_ops.iter().map(Vec::len).sum()
    }

    pub fn used_eq2_lanes(&self) -> usize {
        self.eq2_ops.iter().map(Vec::len).sum()
    }

    pub fn used_xor7_lanes(&self) -> usize {
        self.xor7_ops.iter().map(Vec::len).sum()
    }

    pub fn used_fma2_lanes(&self) -> usize {
        self.fma2_ops.iter().map(|v| v.len().div_ceil(2)).sum()
    }

    pub fn num_consts(&self) -> usize {
        self.const_pool.len()
    }

    pub fn num_asserts(&self) -> usize {
        self.assert_addrs.len()
    }

    pub fn num_ops(&self) -> usize {
        self.exec_order.len()
    }

    // Keep the algebraic builder API uniform. Once an allocation fails, subsequent
    // equations may use the zero slot as a placeholder, but no program can escape.
    #[cold]
    fn exhausted(&mut self, resource: &'static str) -> SlotId {
        if self.capacity_error.is_none() {
            self.capacity_error = Some(EvalVmCapacityError { resource, usage: self.bank_usage_report() });
        }
        self.zero
    }

    /// Intern a static `BinExt` constant in `const_pool`.
    pub fn const_ext(&mut self, v: BinExt) -> SlotId {
        let key = v.0.map(|x| x.0);
        if let Some(&slot) = self.const_map.get(&key) {
            return slot;
        }
        let idx = self.const_pool.len();
        let Some(&slot) = self.geom.const_slots.get(idx) else {
            return self.exhausted("constants");
        };
        self.const_pool.push(v);
        self.const_map.insert(key, slot);
        slot
    }

    #[inline]
    pub fn const_gf64(&mut self, v: GF2_64) -> SlotId {
        self.const_ext(BinExt::from_gf64(v))
    }

    #[inline]
    fn has_mul2_capacity(&self) -> bool {
        self.geom
            .mul2_banks
            .iter()
            .enumerate()
            .any(|(bi, bk)| self.mul2_ops[bi].len() < bk.num_lanes * 2)
    }

    #[inline]
    fn has_dot2_pair_capacity(&self) -> bool {
        self.geom
            .dot2_pair_banks
            .iter()
            .enumerate()
            .any(|(bi, bk)| self.dot2_pair_ops[bi].len() < bk.num_lanes)
    }

    #[inline]
    fn has_eq2_capacity(&self) -> bool {
        self.geom
            .eq2_banks
            .iter()
            .enumerate()
            .any(|(bi, bk)| self.eq2_ops[bi].len() < bk.num_lanes)
    }

    /// Human-readable summary of current VM bank utilization.
    pub fn usage_summary(&self) -> String {
        self.bank_usage_report()
    }

    fn bank_usage_report(&self) -> String {
        let m_u: usize = self.mul2_ops.iter().map(Vec::len).sum();
        let m_c: usize = self.geom.mul2_banks.iter().map(|b| b.num_lanes * 2).sum();
        let d_u: usize = self.dot2_ops.iter().map(Vec::len).sum();
        let d_c: usize = self.geom.dot2_banks.iter().map(|b| b.num_lanes).sum();
        let dp_u: usize = self.dot2_pair_ops.iter().map(Vec::len).sum();
        let dp_c: usize = self.geom.dot2_pair_banks.iter().map(|b| b.num_lanes).sum();
        let eq_u: usize = self.eq2_ops.iter().map(Vec::len).sum();
        let eq_c: usize = self.geom.eq2_banks.iter().map(|b| b.num_lanes).sum();
        let x_u: usize = self.xor7_ops.iter().map(Vec::len).sum();
        let x_c: usize = self.geom.xor7_banks.iter().map(|b| b.num_lanes).sum();
        let f_u: usize = self.fma2_ops.iter().map(Vec::len).sum();
        let f_c: usize = self.geom.fma2_banks.iter().map(|b| b.num_lanes * 2).sum();
        format!(
            "mul2={m_u}/{m_c} ({}/{}L), dot2={d_u}/{d_c}L, dp={dp_u}/{dp_c}L, eq2={eq_u}/{eq_c}L, xor7={x_u}/{x_c}L, fma2={f_u}/{f_c} ({}/{}L), consts={}/{}, assertions={}/{}",
            m_u.div_ceil(2),
            m_c / 2,
            f_u.div_ceil(2),
            f_c / 2,
            self.const_pool.len(),
            self.geom.const_slots.len(),
            self.assert_addrs.len(),
            self.geom.max_asserts(),
        )
    }

    fn emit_fma2_raw(&mut self, mut a: SlotId, mut b: SlotId, c: SlotId) -> SlotId {
        if a > b {
            core::mem::swap(&mut a, &mut b);
        }
        let key = (a, b, c);
        if let Some(&out) = self.fma_cache.get(&key) {
            return out;
        }
        let bank = self
            .geom
            .fma2_banks
            .iter()
            .enumerate()
            .find(|&(bi, bk)| self.fma2_ops[bi].len() < bk.num_lanes * 2)
            .map(|(bi, _)| bi);
        // Cache by expression, independent of which bank had room. A
        // repeated request still succeeds after the last spill lane fills.
        let out = if let Some(bi) = bank {
            let op_idx = self.fma2_ops[bi].len();
            self.fma2_ops[bi].push(Fma2Op { a, b, c });
            self.exec_order.push(VmStepRef::Fma2 { bank: bi, op: op_idx });
            self.geom.fma2_out_slot(bi, op_idx)
        } else {
            self.spill_fma(a, b, c)
        };
        self.fma_cache.insert(key, out);
        out
    }

    fn spill_fma(&mut self, a: SlotId, b: SlotId, c: SlotId) -> SlotId {
        // EqStep evaluates acc * (1 ^ a0 ^ b0) * (1 ^ a1 ^ b1).
        if self.has_eq2_capacity() {
            if c == self.zero {
                return self.emit_eq2(a, self.one, b, self.one, self.one);
            }
            if c == a || c == b {
                let other = if c == a { b } else { a };
                return self.emit_eq2(c, self.one, other, self.zero, self.one);
            }
        }
        let linear = a == self.one || b == self.one;
        // A full Mul2 bank can still supply a previously computed product.
        if self.has_xor7_capacity()
            && (linear || self.has_mul2_capacity() || self.mul_sym_cache.contains_key(&(a.min(b), a.max(b))))
        {
            let product = self.mul(a, b);
            return self.emit_xor7([product, c, self.zero, self.zero, self.zero, self.zero, self.zero]);
        }
        if self.has_dot2_pair_capacity() {
            return self.emit_dot2_pair(a, b, c, self.one);
        }
        self.exhausted(if linear { "Xor7" } else { "Fma2" })
    }

    /// Emit a `Mul2` instruction computing BOTH `(hi = a * b, lo = a * (1 ^ b))` from 2 queries.
    pub fn mul_split(&mut self, a: SlotId, b: SlotId) -> (SlotId, SlotId) {
        if a == self.zero {
            return (self.zero, self.zero);
        }
        if b == self.zero {
            return (self.zero, a);
        }
        if b == self.one {
            return (a, self.zero);
        }
        if let Some(&pair) = self.mul2_cache.get(&(a, b)) {
            return pair;
        }
        let mut chosen = None;
        for (bi, bank) in self.geom.mul2_banks.iter().enumerate() {
            if self.mul2_ops[bi].len() < bank.num_lanes * 2 {
                chosen = Some(bi);
                break;
            }
        }
        let Some(bi) = chosen else {
            return (self.exhausted("Mul2"), self.zero);
        };
        let op_idx = self.mul2_ops[bi].len();
        self.mul2_ops[bi].push(Mul2Op { a, b });
        self.exec_order.push(VmStepRef::Mul2 { bank: bi, op: op_idx });
        let (hi, lo) = self.geom.mul2_out_slots(bi, op_idx);
        self.mul2_cache.insert((a, b), (hi, lo));
        self.sibling.insert(hi, (lo, a));
        self.sibling.insert(lo, (hi, a));
        let skey = if a <= b { (a, b) } else { (b, a) };
        self.mul_sym_cache.entry(skey).or_insert(hi);
        (hi, lo)
    }

    /// Emit `a * b` on `Mul2` or spill through the scalar FMA scheduler.
    pub fn mul(&mut self, mut a: SlotId, mut b: SlotId) -> SlotId {
        if a == self.zero || b == self.zero {
            return self.zero;
        }
        if a == self.one {
            return b;
        }
        if b == self.one {
            return a;
        }
        if a > b {
            core::mem::swap(&mut a, &mut b);
        }
        if let Some(&cached) = self.mul_sym_cache.get(&(a, b)) {
            return cached;
        }
        if self.has_mul2_capacity() {
            self.mul_split(a, b).0
        } else {
            let out = self.emit_fma2_raw(a, b, self.zero);
            self.mul_sym_cache.insert((a, b), out);
            out
        }
    }

    /// Emit `a * (1 ^ b)` on `Mul2` or spill through the scalar FMA scheduler.
    pub fn mul_one_xor(&mut self, a: SlotId, b: SlotId) -> SlotId {
        if a == self.zero || b == self.one {
            return self.zero;
        }
        if b == self.zero {
            return a;
        }
        if self.has_mul2_capacity() || self.mul2_cache.contains_key(&(a, b)) {
            self.mul_split(a, b).1
        } else {
            self.emit_fma2_raw(a, b, a)
        }
    }

    /// Emit general `a * b ^ c` with algebraic simplifications and CSE deduplication.
    pub fn fma(&mut self, a: SlotId, b: SlotId, c: SlotId) -> SlotId {
        if a == self.zero || b == self.zero {
            return c;
        }
        if c == self.zero {
            return self.mul(a, b);
        }
        if a == self.one {
            return self.xor(b, c);
        }
        if b == self.one {
            return self.xor(a, c);
        }
        if a == c {
            return self.mul_one_xor(a, b);
        }
        if b == c {
            return self.mul_one_xor(b, a);
        }
        self.emit_fma2_raw(a, b, c)
    }

    #[inline]
    pub fn xor(&mut self, a: SlotId, b: SlotId) -> SlotId {
        if a == self.zero {
            return b;
        }
        if b == self.zero {
            return a;
        }
        if a == b {
            return self.zero;
        }
        if let Some(&(sibling, parent)) = self.sibling.get(&a) {
            if sibling == b {
                return parent;
            }
        }
        if a == self.one && self.has_mul2_capacity() {
            return self.mul_one_xor(self.one, b);
        }
        if b == self.one && self.has_mul2_capacity() {
            return self.mul_one_xor(self.one, a);
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.emit_fma2_raw(self.one, lo, hi)
    }

    #[inline]
    pub fn xor_one(&mut self, a: SlotId) -> SlotId {
        self.xor(a, self.one)
    }

    #[inline]
    pub fn square(&mut self, a: SlotId) -> SlotId {
        self.mul(a, a)
    }

    fn emit_xor7(&mut self, mut x: [SlotId; 7]) -> SlotId {
        x.sort_unstable();
        if let Some(&cached) = self.xor7_cache.get(&x) {
            return cached;
        }
        let mut chosen = None;
        for (bi, bank) in self.geom.xor7_banks.iter().enumerate() {
            if self.xor7_ops[bi].len() < bank.num_lanes {
                chosen = Some(bi);
                break;
            }
        }
        let Some(bi) = chosen else {
            return self.exhausted("Xor7");
        };
        let lane_off = self.xor7_ops[bi].len();
        self.xor7_ops[bi].push(Xor7LaneOp { x });
        self.exec_order.push(VmStepRef::Xor7 { bank: bi, lane: lane_off });
        let out = self.geom.xor7_out_slot(bi, lane_off);
        self.xor7_cache.insert(x, out);
        out
    }

    #[inline]
    fn has_xor7_capacity(&self) -> bool {
        self.geom
            .xor7_banks
            .iter()
            .enumerate()
            .any(|(bi, bk)| self.xor7_ops[bi].len() < bk.num_lanes)
    }

    /// Sum a slice of slots via XOR (`ZERO` if empty), canceling duplicates in char 2 and using
    /// `Xor7` (`7` summands/lane, `1` query/summand) whenever `>= 3` distinct terms remain and
    /// `Xor7` capacity is available (falling back to pairwise `xor` otherwise).
    pub fn sum_xor(&mut self, items: &[SlotId]) -> SlotId {
        // Feed a merged pair back through the same reduction, so a
        // complete subtree of selectors collapses to its prefix.
        let mut live = std::collections::BTreeSet::new();
        for &item in items {
            let mut slot = item;
            while slot != self.zero && !live.remove(&slot) {
                if let Some(&(sibling, parent)) = self.sibling.get(&slot) {
                    if live.remove(&sibling) {
                        slot = parent;
                        continue;
                    }
                }
                live.insert(slot);
                break;
            }
        }
        let dedup: Vec<_> = live.into_iter().collect();
        if dedup.is_empty() {
            return self.zero;
        }
        if dedup.len() == 1 {
            return dedup[0];
        }
        if let Some(&cached) = self.sum_xor_cache.get(&dedup) {
            return cached;
        }
        let orig_key = dedup.clone();
        // Each full lane reduces the number of live terms by six.
        // Only the final lane needs padding.
        let mut cur = dedup;
        while cur.len() >= 3 && self.has_xor7_capacity() {
            let n = cur.len().min(7);
            let start = cur.len() - n;
            let mut x = [self.zero; 7];
            x[..n].copy_from_slice(&cur[start..]);
            cur.truncate(start);
            cur.push(self.emit_xor7(x));
        }
        let mut acc = self.zero;
        for x in cur {
            acc = self.xor(acc, x);
        }
        self.sum_xor_cache.insert(orig_key, acc);
        acc
    }

    fn emit_dot2_pair(&mut self, a0: SlotId, b0: SlotId, a1: SlotId, b1: SlotId) -> SlotId {
        let p0 = if a0 <= b0 { (a0, b0) } else { (b0, a0) };
        let p1 = if a1 <= b1 { (a1, b1) } else { (b1, a1) };
        let key = if p0 <= p1 { [p0, p1] } else { [p1, p0] };
        if let Some(&cached) = self.dot2_pair_cache.get(&key) {
            return cached;
        }
        let Some(bi) = self
            .geom
            .dot2_pair_banks
            .iter()
            .enumerate()
            .find(|&(bi, bk)| self.dot2_pair_ops[bi].len() < bk.num_lanes)
            .map(|(bi, _)| bi)
        else {
            return self.exhausted("Dot2Pair");
        };
        let lane_off = self.dot2_pair_ops[bi].len();
        self.dot2_pair_ops[bi].push(Dot2LaneOp { a0: key[0].0, b0: key[0].1, a1: key[1].0, b1: key[1].1 });
        self.exec_order.push(VmStepRef::Dot2Pair { bank: bi, lane: lane_off });
        let out = self.geom.dot2_pair_out_slot(bi, lane_off);
        self.dot2_pair_cache.insert(key, out);
        out
    }

    fn emit_eq2(&mut self, a0: SlotId, b0: SlotId, a1: SlotId, b1: SlotId, acc: SlotId) -> SlotId {
        let p0 = if a0 <= b0 { (a0, b0) } else { (b0, a0) };
        let p1 = if a1 <= b1 { (a1, b1) } else { (b1, a1) };
        let pair_key = if p0 <= p1 { [p0, p1] } else { [p1, p0] };
        let key = (pair_key, acc);
        if let Some(&cached) = self.eq2_cache.get(&key) {
            return cached;
        }
        let Some(bi) = self
            .geom
            .eq2_banks
            .iter()
            .enumerate()
            .find(|&(bi, bk)| self.eq2_ops[bi].len() < bk.num_lanes)
            .map(|(bi, _)| bi)
        else {
            return self.exhausted("EqStep");
        };
        let lane_off = self.eq2_ops[bi].len();
        self.eq2_ops[bi].push(Eq2LaneOp {
            a0: pair_key[0].0,
            b0: pair_key[0].1,
            a1: pair_key[1].0,
            b1: pair_key[1].1,
            acc,
        });
        self.exec_order.push(VmStepRef::Eq2 { bank: bi, lane: lane_off });
        let out = self.geom.eq2_out_slot(bi, lane_off);
        self.eq2_cache.insert(key, out);
        out
    }

    /// Dot product `sum_i a[i] * b[i]` using `Dot2Pair` for length-2 dots (`0` Fma2 overhead!) and
    /// `Dot2` (`2` queries/product, `0.5` lanes/product) for `>= 3` products.
    pub fn dot(&mut self, a: &[SlotId], b: &[SlotId]) -> SlotId {
        assert_eq!(a.len(), b.len());
        let mut raw_pairs: Vec<(SlotId, SlotId)> = Vec::new();
        let mut linear_xors: Vec<SlotId> = Vec::new();
        for (&x, &y) in a.iter().zip(b) {
            if x == self.zero || y == self.zero {
                continue;
            }
            if x == self.one {
                linear_xors.push(y);
            } else if y == self.one {
                linear_xors.push(x);
            } else if x <= y {
                raw_pairs.push((x, y));
            } else {
                raw_pairs.push((y, x));
            }
        }
        // Sort and cancel duplicate pairs in characteristic 2 (`p ^ p == 0`) for canonical CSE.
        raw_pairs.sort_unstable();
        let mut pairs: Vec<(SlotId, SlotId)> = Vec::with_capacity(raw_pairs.len());
        let mut pi = 0usize;
        while pi < raw_pairs.len() {
            if pi + 1 < raw_pairs.len() && raw_pairs[pi] == raw_pairs[pi + 1] {
                pi += 2;
            } else {
                pairs.push(raw_pairs[pi]);
                pi += 1;
            }
        }
        if pairs.is_empty() {
            return self.sum_xor(&linear_xors);
        }
        if pairs.len() == 1 {
            let (x, y) = pairs[0];
            if linear_xors.is_empty() {
                return self.mul(x, y);
            }
            let lin = self.sum_xor(&linear_xors);
            return self.fma(x, y, lin);
        }
        if pairs.len() == 2
            && (self.has_dot2_pair_capacity() || self.dot2_pair_cache.contains_key(&[pairs[0], pairs[1]]))
        {
            let dot_res = self.emit_dot2_pair(pairs[0].0, pairs[0].1, pairs[1].0, pairs[1].1);
            return if linear_xors.is_empty() {
                dot_res
            } else {
                linear_xors.push(dot_res);
                self.sum_xor(&linear_xors)
            };
        }
        let dot_res = if let Some(&cached) = self.dot_cache.get(&pairs) {
            cached
        } else {
            let need_lanes = pairs.len().div_ceil(2);
            let bank_opt = self
                .geom
                .dot2_banks
                .iter()
                .enumerate()
                .find(|&(bi, bk)| self.dot2_ops[bi].len() + need_lanes <= bk.num_lanes)
                .map(|(bi, _)| bi);
            let res = if let Some(bi) = bank_opt {
                let start_lane = self.dot2_ops[bi].len();
                let prev_slot = (start_lane > 0).then(|| self.geom.dot2_run_slot(bi, start_lane - 1));
                for chunk in pairs.chunks(2) {
                    let (a0, b0) = chunk[0];
                    // An odd-length dot has a free product in the final lane.
                    // Cancel the incoming prefix there, saving a separate XOR.
                    let (a1, b1) = chunk.get(1).copied().unwrap_or((prev_slot.unwrap_or(self.zero), self.one));
                    let lane_off = self.dot2_ops[bi].len();
                    self.dot2_ops[bi].push(Dot2LaneOp { a0, b0, a1, b1 });
                    self.exec_order.push(VmStepRef::Dot2 { bank: bi, lane: lane_off });
                }
                let end_slot = self.geom.dot2_run_slot(bi, start_lane + need_lanes - 1);
                match prev_slot {
                    Some(ps) if pairs.len().is_multiple_of(2) => self.xor(end_slot, ps),
                    _ => end_slot,
                }
            } else {
                // Fallback when `Dot2` is unconfigured or full.
                let mut acc = self.zero;
                for &(x, y) in &pairs {
                    acc = self.fma(x, y, acc);
                }
                acc
            };
            self.dot_cache.insert(pairs, res);
            res
        };
        if linear_xors.is_empty() {
            dot_res
        } else {
            linear_xors.push(dot_res);
            self.sum_xor(&linear_xors)
        }
    }

    /// Product `prod_i items[i]` (`ONE` if empty).
    pub fn prod(&mut self, items: &[SlotId]) -> SlotId {
        let mut acc = self.one;
        for &x in items {
            acc = self.mul(acc, x);
        }
        acc
    }

    /// Enforce `lhs == rhs` whenever `nz_bit == 1` (`height >= 1`).
    pub fn assert_eq_if_nz(&mut self, lhs: SlotId, rhs: SlotId) {
        let diff = self.xor(lhs, rhs);
        self.assert_zero_if_nz(diff);
    }

    /// Enforce `val == 0` whenever `nz_bit == 1` (`height >= 1`).
    pub fn assert_zero_if_nz(&mut self, val: SlotId) {
        if val == self.zero {
            return;
        }
        if self.assert_addrs.len() >= self.geom.max_asserts() {
            self.exhausted("assertions");
            return;
        }
        self.assert_addrs.push(val);
    }

    /// Evaluate `eq(a, b) = prod_u (1 ^ a[u] ^ b[u])` using 2-bit `EqStep` lanes (`eq2_banks`,
    /// halving lane & query cost!) with graceful fallback to `Mul2` (`mul_one_xor`).
    pub fn eq_eval(&mut self, a: &[SlotId], b: &[SlotId]) -> SlotId {
        assert_eq!(a.len(), b.len());
        let mut live: Vec<(SlotId, SlotId)> = Vec::with_capacity(a.len());
        for (&x, &y) in a.iter().zip(b) {
            if x == y {
                continue;
            }
            if (x == self.zero && y == self.one) || (x == self.one && y == self.zero) {
                return self.zero;
            }
            live.push(if x <= y { (x, y) } else { (y, x) });
        }
        if live.is_empty() {
            return self.one;
        }
        live.sort_unstable();
        if let Some(&cached) = self.eq_eval_cache.get(&live) {
            return cached;
        }
        let mut acc = self.one;
        let mut idx = 0usize;
        while idx + 1 < live.len() && self.has_eq2_capacity() {
            let (a0, b0) = live[idx];
            let (a1, b1) = live[idx + 1];
            acc = self.emit_eq2(a0, b0, a1, b1, acc);
            idx += 2;
        }
        for &(x, y) in &live[idx..] {
            let d = self.xor(x, y);
            acc = self.mul_one_xor(acc, d);
        }
        self.eq_eval_cache.insert(live, acc);
        acc
    }

    /// Evaluate `eq(point, idx)` using MSB-to-LSB cached binary prefix sharing (~1.2 ops per distinct index!).
    pub fn eq_at_index(&mut self, point: &[SlotId], idx: usize) -> SlotId {
        if point.is_empty() {
            return self.one;
        }
        let key = (point.to_vec(), idx);
        if let Some(&cached) = self.eq_idx_cache.get(&key) {
            return cached;
        }
        let res = if point.len() == 1 {
            if (idx & 1) == 1 { point[0] } else { self.xor_one(point[0]) }
        } else {
            let hi = self.eq_at_index(&point[1..], idx >> 1);
            // Keep the prefix in the first operand even for an odd index.
            // Sorting operands for a plain multiply can lose the free sibling.
            if self.has_mul2_capacity() && hi != self.one {
                let (odd, even) = self.mul_split(hi, point[0]);
                self.eq_idx_cache.insert((point.to_vec(), idx ^ 1), if idx & 1 == 1 { even } else { odd });
                if idx & 1 == 1 { odd } else { even }
            } else if idx & 1 == 1 {
                self.mul(hi, point[0])
            } else {
                self.mul_one_xor(hi, point[0])
            }
        };
        self.eq_idx_cache.insert(key, res);
        res
    }

    /// Build `eq_table(point)` (`2^point.len()` entries) via `Mul2` `mul_split` (`2` queries per butterfly!).
    pub fn eq_table(&mut self, point: &[SlotId]) -> Vec<SlotId> {
        let key = point.to_vec();
        if let Some(cached) = self.eq_table_cache.get(&key) {
            return cached.clone();
        }
        let mut out = vec![self.one];
        for &r in point {
            let mut next = vec![self.zero; out.len() * 2];
            for (i, &v) in out.iter().enumerate() {
                let (hi, lo) = self.mul_split(v, r);
                next[i] = lo;
                next[i + out.len()] = hi;
            }
            out = next;
        }
        self.eq_table_cache.insert(key, out.clone());
        out
    }

    /// Evaluate `base^exp` via 4-bit base-16 windowing (`base^{d * 16^c}` cached per `(base, exp)`),
    /// costing only `1..4` muls per arbitrary 20-bit offset instead of `~25` squarings+muls!
    pub fn pow_ext(&mut self, base: SlotId, exp: u64) -> SlotId {
        if exp == 0 {
            return self.one;
        }
        if exp == 1 {
            return base;
        }
        if let Some(&cached) = self.pow_cache.get(&(base, exp)) {
            return cached;
        }
        // Small powers `2..=15` and pure powers of 2 build the shared window tables `base^(d * 16^c)`.
        let res = if exp < 16 {
            if exp.is_power_of_two() {
                let half = self.pow_ext(base, exp >> 1);
                self.square(half)
            } else {
                let prev = self.pow_ext(base, exp - 1);
                self.mul(prev, base)
            }
        } else {
            // Find the lowest nonzero nibble `c` (`4*c` trailing zero bits) and split `exp = hi_part + d * 16^c`.
            let c = (exp.trailing_zeros() / 4) as u32;
            let shift = 4 * c;
            let d = (exp >> shift) & 0xF;
            let unit = 1u64 << shift;
            let chunk_exp = d << shift;
            let rest = exp ^ chunk_exp;
            if rest == 0 {
                // Compute `base^(d * 16^c)` from `base^(16^c)` (`16^c` via 4 squarings of `16^(c-1)`).
                if d == 1 {
                    let prev_unit = self.pow_ext(base, unit >> 4);
                    let s2 = self.square(prev_unit);
                    let s4 = self.square(s2);
                    let s8 = self.square(s4);
                    self.square(s8)
                } else {
                    let u_slot = self.pow_ext(base, unit);
                    let prev = self.pow_ext(base, (d - 1) << shift);
                    self.mul(prev, u_slot)
                }
            } else {
                let lo_slot = self.pow_ext(base, chunk_exp);
                let hi_slot = self.pow_ext(base, rest);
                self.mul(hi_slot, lo_slot)
            }
        };
        self.pow_cache.insert((base, exp), res);
        res
    }

    /// Exact division-free geometric sum `sum_{t=0..count-1} r^t` in `<= 2 * log2(count)` ops.
    pub fn geom_sum(&mut self, r: SlotId, count: usize) -> SlotId {
        match count {
            0 => self.zero,
            1 => self.one,
            _ if count.is_multiple_of(2) => {
                let half = count / 2;
                let g_half = self.geom_sum(r, half);
                let r_half = self.pow_ext(r, half as u64);
                self.mul_one_xor(g_half, r_half)
            }
            _ => {
                let g_even = self.geom_sum(r, count - 1);
                self.fma(r, g_even, self.one)
            }
        }
    }

    fn geom_prod_prefix(&mut self, r: SlotId, rho_prefix: &[SlotId]) -> SlotId {
        if rho_prefix.is_empty() {
            return self.one;
        }
        let key = (r, rho_prefix.to_vec());
        if let Some(&cached) = self.geom_prod_cache.get(&key) {
            return cached;
        }
        let u = rho_prefix.len() - 1;
        let prev = self.geom_prod_prefix(r, &rho_prefix[..u]);
        let r_2u = self.pow_ext(r, 1u64 << u);
        let one_plus_r = self.xor_one(r_2u);
        let factor = self.fma(rho_prefix[u], one_plus_r, self.one);
        let res = self.mul(prev, factor);
        self.geom_prod_cache.insert(key, res);
        res
    }

    /// Closed-form `O(log count)` geometric-series multilinear weight matching
    /// [`crate::transcript_tape::geom_range_weight`], lazily building `prod_lo` ONLY up to the
    /// largest dyadic block `k` actually needed for `[base, base + count)`.
    pub fn geom_range_weight(&mut self, r: SlotId, rho: &[SlotId], base: usize, count: usize) -> SlotId {
        let l = rho.len();
        if count == 0 {
            return self.zero;
        }
        let lim = 1usize << l;
        assert!(base + count <= lim);
        if l == 0 {
            return self.one;
        }
        if count == 1 {
            return self.eq_at_index(rho, base);
        }
        if base == 0 && count == lim {
            return self.geom_prod_prefix(r, rho);
        }
        let mut cur = base;
        let end = base + count;
        let mut a_terms = Vec::new();
        let mut b_terms = Vec::new();
        while cur < end {
            let rem = end - cur;
            let max_tz = if cur == 0 { l } else { cur.trailing_zeros() as usize };
            let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
            let k = max_tz.min(max_rem);
            let hi_eq = self.eq_at_index(&rho[k..], cur >> k);
            let prod_k = self.geom_prod_prefix(r, &rho[..k]);
            let term = self.mul(hi_eq, prod_k);
            let r_pow = self.pow_ext(r, (cur - base) as u64);
            a_terms.push(r_pow);
            b_terms.push(term);
            cur += 1usize << k;
        }
        self.dot(&a_terms, &b_terms)
    }

    /// 2-state carry DP for `sum_{t=0..2^m - 1} eq(r_s, t) * eq(rho_s, (d + t) mod 2^m)` split by
    /// carry-out `c in {0, 1}` (`d` odd, `1 <= d < 2^m`, `m >= 1`). Costs only `~3` muls/bit and is
    /// aggressively CSE-cached across shifted blocks sharing low-bit offsets.
    fn carry_dp_odd(&mut self, r_s: &[SlotId], rho_s: &[SlotId], d: usize) -> (SlotId, SlotId) {
        let m = r_s.len();
        debug_assert!(m >= 1 && rho_s.len() == m && (d & 1) == 1 && d < (1usize << m));
        let key = (r_s.to_vec(), rho_s.to_vec(), d);
        if let Some(&cached) = self.carry_dp_cache.get(&key) {
            return cached;
        }
        let mut dp0 = self.one;
        let mut dp1 = self.zero;
        for u in 0..m {
            let ru = r_s[u];
            let rhou = rho_s[u];
            let p01 = self.mul_one_xor(rhou, ru); // (1 ^ ru) * rhou
            let p10 = self.mul_one_xor(ru, rhou); // ru * (1 ^ rhou)
            let d_bit = (d >> u) & 1;
            let (n0, n1) = if d_bit == 0 {
                let ru_xor_rhou = self.xor(ru, rhou);
                let eq_u = self.xor_one(ru_xor_rhou);
                let n0 = self.dot(&[dp0, dp1], &[eq_u, p01]);
                let n1 = self.mul(dp1, p10);
                (n0, n1)
            } else {
                let n0 = self.mul(dp0, p01);
                let n1 = if dp1 == self.zero {
                    self.mul(dp0, p10)
                } else {
                    let ru_xor_rhou = self.xor(ru, rhou);
                    let eq_u = self.xor_one(ru_xor_rhou);
                    self.dot(&[dp0, dp1], &[p10, eq_u])
                };
                (n0, n1)
            };
            dp0 = n0;
            dp1 = n1;
        }
        self.carry_dp_cache.insert(key, (dp0, dp1));
        (dp0, dp1)
    }

    /// Exact `O(L)` shifted range eq-sum matching [`crate::structured::eq_shifted_range`],
    /// using symmetric dyadic decomposition + 2-state carry DP (with trailing-zero skip) and CSE.
    pub fn eq_shifted_range(
        &mut self,
        r: &[SlotId],
        rho: &[SlotId],
        base_r: usize,
        base_rho: usize,
        count: usize,
    ) -> SlotId {
        let l = r.len();
        assert_eq!(rho.len(), l);
        if count == 0 {
            return self.zero;
        }
        let lim = 1usize << l;
        assert!(base_r + count <= lim && base_rho + count <= lim);
        if count == 1 {
            let er = self.eq_at_index(r, base_r);
            let erho = self.eq_at_index(rho, base_rho);
            return self.mul(er, erho);
        }
        if base_r == 0 && base_rho == 0 && count == lim {
            return self.eq_eval(r, rho);
        }
        let key = (r.to_vec(), rho.to_vec(), base_r, base_rho, count);
        if let Some(&cached) = self.eq_shift_cache.get(&key) {
            return cached;
        }

        // General block factorization: whenever `[base_r, base_r + count)` stays inside one
        // `2^k`-aligned block `B_r` AND `[base_rho, base_rho + count)` stays inside one
        // `2^k`-aligned block `B_rho` with `k < l`, factor out `eq(r[k..], B_r) * eq(rho[k..], B_rho)`!
        let xor_r = base_r ^ (base_r + count - 1);
        let xor_rho = base_rho ^ (base_rho + count - 1);
        let k_blk = (usize::BITS - (xor_r | xor_rho).leading_zeros()) as usize;
        if k_blk < l {
            let mask = (1usize << k_blk) - 1;
            let lo = self.eq_shifted_range(&r[..k_blk], &rho[..k_blk], base_r & mask, base_rho & mask, count);
            let hi_r = self.eq_at_index(&r[k_blk..], base_r >> k_blk);
            let hi_rho = self.eq_at_index(&rho[k_blk..], base_rho >> k_blk);
            let hi = self.mul(hi_r, hi_rho);
            let res = self.mul(hi, lo);
            self.eq_shift_cache.insert(key, res);
            return res;
        }

        // Fast dyadic path when `base_r == base_rho` (`delta == 0`).
        if base_r == base_rho {
            let mut pref_eq = Vec::with_capacity(l + 1);
            pref_eq.push(self.one);
            for u in 0..l {
                let d = self.xor(r[u], rho[u]);
                let prev = pref_eq[u];
                let next = self.mul_one_xor(prev, d);
                pref_eq.push(next);
            }
            let mut cur = base_r;
            let end = base_r + count;
            let mut a_terms = Vec::new();
            let mut b_terms = Vec::new();
            while cur < end {
                let rem = end - cur;
                let max_tz = if cur == 0 { l } else { cur.trailing_zeros() as usize };
                let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
                let k = max_tz.min(max_rem);
                let hi_r = self.eq_at_index(&r[k..], cur >> k);
                let hi_rho = self.eq_at_index(&rho[k..], cur >> k);
                let hi_prod = self.mul(hi_r, hi_rho);
                a_terms.push(hi_prod);
                b_terms.push(pref_eq[k]);
                cur += 1usize << k;
            }
            let acc = self.dot(&a_terms, &b_terms);
            self.eq_shift_cache.insert(key, acc);
            return acc;
        }

        // Choose whichever side has fewer dyadic intervals (or better initial alignment) as the
        // aligned side `[cur_a, cur_a + 2^k)`, then run the tiny 2-state carry DP on the other side!
        let count_dyadic = |mut cur: usize, cnt: usize| -> usize {
            let end = cur + cnt;
            let mut n = 0usize;
            while cur < end {
                let rem = end - cur;
                let max_tz = if cur == 0 { l } else { cur.trailing_zeros() as usize };
                let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
                cur += 1usize << max_tz.min(max_rem);
                n += 1;
            }
            n
        };
        let n_r = count_dyadic(base_r, count);
        let n_rho = count_dyadic(base_rho, count);
        let swap = n_rho < n_r
            || (n_rho == n_r && base_rho.trailing_zeros() > base_r.trailing_zeros());
        let (ra, rb, a0, b0) = if swap {
            (rho, r, base_rho, base_r)
        } else {
            (r, rho, base_r, base_rho)
        };

        let mut cur_a = a0;
        let end_a = a0 + count;
        let mut a_terms = Vec::new();
        let mut b_terms = Vec::new();
        while cur_a < end_a {
            let rem = end_a - cur_a;
            let max_tz = if cur_a == 0 { l } else { cur_a.trailing_zeros() as usize };
            let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
            let k = max_tz.min(max_rem);
            let cur_b = b0 + (cur_a - a0);
            let hi_a = self.eq_at_index(&ra[k..], cur_a >> k);
            let b_hi = cur_b >> k;
            let b_lo = cur_b & ((1usize << k) - 1);
            let inner = if b_lo == 0 {
                let eq_lo = self.eq_eval(&ra[..k], &rb[..k]);
                let hi_b0 = self.eq_at_index(&rb[k..], b_hi);
                self.mul(hi_b0, eq_lo)
            } else {
                let z = b_lo.trailing_zeros() as usize;
                let eq_z = self.eq_eval(&ra[..z], &rb[..z]);
                let (c0, c1) = self.carry_dp_odd(&ra[z..k], &rb[z..k], b_lo >> z);
                let hi_b0 = self.eq_at_index(&rb[k..], b_hi);
                let hi_b1 = self.eq_at_index(&rb[k..], b_hi + 1);
                let carry_mix = self.dot(&[hi_b0, hi_b1], &[c0, c1]);
                self.mul(eq_z, carry_mix)
            };
            a_terms.push(hi_a);
            b_terms.push(inner);
            cur_a += 1usize << k;
        }
        let res = self.dot(&a_terms, &b_terms);
        self.eq_shift_cache.insert(key, res);
        res
    }

    /// Exact `O(L)` child range eq-sum matching [`crate::structured::eq_child_range`].
    pub fn eq_child_range(
        &mut self,
        r: &[SlotId],
        rho: &[SlotId],
        base_r: usize,
        base_rho: usize,
        count: usize,
    ) -> SlotId {
        let l = r.len();
        assert_eq!(rho.len(), l);
        if count == 0 {
            return self.zero;
        }
        let rho0 = if (base_rho & 1) == 1 { rho[0] } else { self.xor_one(rho[0]) };
        let half = 1usize << (l - 1);
        let end_r = base_r + count;
        let mut a_terms = Vec::new();
        let mut b_terms = Vec::new();
        if base_r < half {
            let lo_cnt = end_r.min(half) - base_r;
            let f = self.mul_one_xor(rho0, r[l - 1]);
            let sub = self.eq_shifted_range(&r[..l - 1], &rho[1..], base_r, base_rho >> 1, lo_cnt);
            a_terms.push(f);
            b_terms.push(sub);
        }
        if end_r > half {
            let hi_start = base_r.max(half);
            let hi_cnt = end_r - hi_start;
            let t_off = hi_start - base_r;
            let f = self.mul(rho0, r[l - 1]);
            let sub = self.eq_shifted_range(&r[..l - 1], &rho[1..], hi_start - half, (base_rho >> 1) + t_off, hi_cnt);
            a_terms.push(f);
            b_terms.push(sub);
        }
        self.dot(&a_terms, &b_terms)
    }

    /// Exact `O(L)` stride-4 range eq-sum matching [`crate::structured::eq_stride4_range`].
    pub fn eq_stride4_range(
        &mut self,
        r: &[SlotId],
        rho: &[SlotId],
        base_r: usize,
        base_rho: usize,
        count: usize,
    ) -> SlotId {
        let l = r.len();
        assert_eq!(rho.len(), l);
        if count == 0 {
            return self.zero;
        }
        let rho_lo2 = self.eq_at_index(&rho[..2], base_rho & 3);
        let quarter = 1usize << (l - 2);
        let end_r = base_r + count;
        let mut a_terms = Vec::new();
        let mut b_terms = Vec::new();
        for q in 0..4usize {
            let q_lo = q * quarter;
            let q_hi = q_lo + quarter;
            if end_r <= q_lo || base_r >= q_hi {
                continue;
            }
            let lo = base_r.max(q_lo);
            let hi = end_r.min(q_hi);
            let rq = self.eq_at_index(&r[l - 2..], q);
            let f = self.mul(rq, rho_lo2);
            let sub = self.eq_shifted_range(&r[..l - 2], &rho[2..], lo - q_lo, (base_rho >> 2) + (lo - base_r), hi - lo);
            a_terms.push(f);
            b_terms.push(sub);
        }
        self.dot(&a_terms, &b_terms)
    }

    /// Exact `O(L)` range sum matching [`crate::structured::eq_range_sum`], CSE-cached.
    pub fn eq_range_sum(&mut self, r: &[SlotId], base_r: usize, count: usize) -> SlotId {
        let l = r.len();
        if count == 0 {
            return self.zero;
        }
        let lim = 1usize << l;
        assert!(base_r + count <= lim);
        if base_r == 0 && count == lim {
            return self.one;
        }
        if count == 1 {
            return self.eq_at_index(r, base_r);
        }
        let key = (r.to_vec(), base_r, count);
        if let Some(&cached) = self.eq_range_cache.get(&key) {
            return cached;
        }
        let mut cur = base_r;
        let end = base_r + count;
        let mut terms = Vec::new();
        while cur < end {
            let rem = end - cur;
            let max_tz = if cur == 0 { l } else { cur.trailing_zeros() as usize };
            let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
            let k = max_tz.min(max_rem);
            terms.push(self.eq_at_index(&r[k..], cur >> k));
            cur += 1usize << k;
        }
        let acc = self.sum_xor(&terms);
        self.eq_range_cache.insert(key, acc);
        acc
    }

    /// Evaluate `LaneRef::eval_weight` on VM slots.
    pub fn lane_ref_weight(
        &mut self,
        lr: LaneRef,
        r_lane: &[SlotId],
        rho_lane: &[SlotId],
        start: usize,
        count: usize,
    ) -> SlotId {
        match lr {
            LaneRef::Same => self.eq_shifted_range(r_lane, rho_lane, start, start, count),
            LaneRef::Shift(d) => {
                let dst = (start as isize + d as isize) as usize;
                self.eq_shifted_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Child(off) => {
                let dst = ((start << 1) as isize + off as isize) as usize;
                self.eq_child_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Stride4(off) => {
                let dst = ((start << 2) as isize + off as isize) as usize;
                self.eq_stride4_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Fixed(fl) => {
                let rs = self.eq_range_sum(r_lane, start, count);
                let rf = self.eq_at_index(rho_lane, fl as usize);
                self.mul(rs, rf)
            }
        }
    }

    /// Evaluate [`crate::structured::eval_strided_word_sum`] on VM slots.
    pub fn eval_strided_word_sum(
        &mut self,
        tau_l: &[SlotId],
        rho_hi: &[SlotId],
        start_word: usize,
        stride_log: usize,
        count: usize,
    ) -> SlotId {
        if count == 0 {
            return self.zero;
        }
        if count == 1 {
            let e_l = self.eq_at_index(tau_l, 0);
            let e_w = self.eq_at_index(rho_hi, start_word);
            return self.mul(e_l, e_w);
        }
        let low_eq = self.eq_at_index(&rho_hi[..stride_log], start_word & ((1usize << stride_log) - 1));
        let hi_rho = &rho_hi[stride_log..];
        let base_hi = start_word >> stride_log;
        let l_len = tau_l.len();
        let h_len = hi_rho.len();
        let high_sum = if l_len == h_len {
            self.eq_shifted_range(tau_l, hi_rho, 0, base_hi, count)
        } else if l_len < h_len {
            let mut ext = tau_l.to_vec();
            ext.resize(h_len, self.zero);
            self.eq_shifted_range(&ext, hi_rho, 0, base_hi, count)
        } else {
            let mut ext = hi_rho.to_vec();
            ext.resize(l_len, self.zero);
            self.eq_shifted_range(tau_l, &ext, 0, base_hi, count)
        };
        self.mul(low_eq, high_sum)
    }

    /// Evaluate `tilde_beta_frob(frob, rho_9)`.
    pub fn tilde_beta_frob(&mut self, frob: u16, rho_9: &[SlotId]) -> SlotId {
        assert_eq!(rho_9.len(), 9);
        let mut x_factor = self.one;
        for u in 0..6usize {
            let mut gx = BinExt::from_gf64(GF2_64(1u64 << (1usize << u)));
            for _ in 0..frob {
                gx = gx.square();
            }
            let c_xor_1 = self.const_ext(gx ^ BinExt::ONE);
            let term = self.fma(rho_9[u], c_xor_1, self.one);
            x_factor = self.mul(x_factor, term);
        }
        let mut y_pows = [BinExt::ONE; 5];
        for d in 1..5 {
            y_pows[d] = y_pows[d - 1].mul_y();
        }
        for yp in &mut y_pows {
            for _ in 0..frob {
                *yp = yp.square();
            }
        }
        let eq_d = self.eq_table(&rho_9[6..9]);
        let cy: Vec<SlotId> = y_pows.iter().map(|&yp| self.const_ext(yp)).collect();
        let y_factor = self.dot(&cy, &eq_d[..5]);
        self.mul(x_factor, y_factor)
    }

    /// Evaluate `tilde_beta_gf64_frob(frob, rho_6)` (bits `0..64` of a `GF2_64` word).
    pub fn tilde_beta_gf64_frob(&mut self, frob: u16, rho_6: &[SlotId]) -> SlotId {
        assert_eq!(rho_6.len(), 6);
        let mut acc = self.one;
        for u in 0..6usize {
            let mut gx = GF2_64(1u64 << (1usize << u));
            for _ in 0..(frob % 64) {
                gx = gx.square();
            }
            let c_xor_1 = self.const_gf64(gx ^ GF2_64::ONE);
            let term = self.fma(rho_6[u], c_xor_1, self.one);
            acc = self.mul(acc, term);
        }
        acc
    }

    /// Evaluate `ShiftOp` bit-bilinear weight `sum_{dst} eq(r_j, dst) * eq(rho_j, src(dst))` in `O(6)` ops.
    pub fn shift_bilinear(&mut self, op: ShiftOp, r_j: &[SlotId], rho_j: &[SlotId]) -> SlotId {
        assert_eq!(r_j.len(), 6);
        assert_eq!(rho_j.len(), 6);
        match op {
            ShiftOp::Id => self.eq_eval(r_j, rho_j),
            ShiftOp::Sll(k) => {
                let k = k as usize;
                if k >= 64 { self.zero } else { self.eq_shifted_range(r_j, rho_j, k, 0, 64 - k) }
            }
            ShiftOp::Srl(k) => {
                let k = k as usize;
                if k >= 64 { self.zero } else { self.eq_shifted_range(r_j, rho_j, 0, k, 64 - k) }
            }
            ShiftOp::Sar(k) => {
                let k = k as usize;
                if k == 0 {
                    return self.eq_eval(r_j, rho_j);
                }
                let lo = if k < 64 { self.eq_shifted_range(r_j, rho_j, 0, k, 64 - k) } else { self.zero };
                let hi_r = self.eq_range_sum(r_j, 64 - k.min(64), k.min(64));
                let top_rho = self.eq_at_index(rho_j, 63);
                self.fma(hi_r, top_rho, lo)
            }
            ShiftOp::Rotr64(k) => {
                let k = (k as usize) & 63;
                if k == 0 {
                    return self.eq_eval(r_j, rho_j);
                }
                let a = self.eq_shifted_range(r_j, rho_j, 0, k, 64 - k);
                let b = self.eq_shifted_range(r_j, rho_j, 64 - k, 0, k);
                self.xor(a, b)
            }
            ShiftOp::Sll32(_) | ShiftOp::Srl32(_) | ShiftOp::Rotr32(_) | ShiftOp::LaneRot32 { .. } | ShiftOp::Rsm { .. } => {
                let er = self.eq_table(r_j);
                let erho = self.eq_table(rho_j);
                let mut a_t = Vec::new();
                let mut b_t = Vec::new();
                for dst in 0..64 {
                    if let Some(src) = op.src_bit(dst) {
                        a_t.push(er[dst]);
                        b_t.push(erho[src]);
                    }
                }
                self.dot(&a_t, &b_t)
            }
        }
    }

    /// Evaluate `one_hot_poly(&[r0, r1, r2, r3, a0, a1], beta)` matching `BinExtShoutSpec`.
    pub fn one_hot_poly(&mut self, v: &[SlotId; 6], beta: SlotId) -> SlotId {
        let [r0, r1, r2, r3, a0, a1] = *v;
        let r23 = self.xor(r2, r3);
        let r123 = self.xor(r1, r23);
        let e1 = self.sum_xor(&[r0, r1, r2, r3, self.one]);
        let e2 = self.dot(&[r0, r1, r2], &[r123, r23, r3]);
        let b0 = self.sum_xor(&[a0, r1, r3]);
        let b1 = self.sum_xor(&[a1, r2, r3]);
        let s2 = self.fma(beta, b1, b0);
        let s1 = self.fma(beta, s2, e2);
        self.fma(beta, s1, e1)
    }

    /// Finalize a program whose geometry is known to fit.
    pub fn finish(self) -> EvalVmProgram {
        self.try_finish().unwrap_or_else(|err| panic!("{err}"))
    }

    /// Return a complete program or the first failed allocation.
    pub fn try_finish(self) -> Result<EvalVmProgram, EvalVmCapacityError> {
        if let Some(err) = self.capacity_error {
            return Err(err);
        }
        Ok(EvalVmProgram {
            geom: self.geom,
            const_pool: self.const_pool,
            mul2_ops: self.mul2_ops,
            dot2_ops: self.dot2_ops,
            dot2_pair_ops: self.dot2_pair_ops,
            eq2_ops: self.eq2_ops,
            xor7_ops: self.xor7_ops,
            fma2_ops: self.fma2_ops,
            exec_order: self.exec_order,
            assert_addrs: self.assert_addrs,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bshout::BinExtShoutSpec;
    use crate::structured::{eq_child_range, eq_range_sum, eq_shifted_range, eq_stride4_range, shift_bilinear, tilde_beta_gf64};
    use crate::transcript_tape::geom_range_weight;
    use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
    use dsig_binfield::{BinTarget, BinTranscript};
    use dsig_field::rng::{SplitMix64, XofRng};
    use dsig_slab::binext_mul::tilde_beta_frob;
    use dsig_slab::{Bits, Layout, SlabProver, SlabVerifier};

    #[test]
    fn exhausted_vm_cannot_produce_a_partial_program() {
        let mut geom = EvalVmGeometry::single_segment(SegId(0), 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        geom.const_slots.truncate(2);
        let check = |resource, emit: fn(&mut EvalVmBuilder)| {
            let mut vm = EvalVmBuilder::new(geom.clone());
            emit(&mut vm);
            // A later failure must not obscure where the first one occurred.
            vm.assert_zero_if_nz(8);
            assert_eq!(vm.try_finish().unwrap_err().resource, resource);
        };
        check("assertions", |vm| vm.assert_zero_if_nz(8));
        check("constants", |vm| { vm.const_gf64(GF2_64(9)); });
        check("Mul2", |vm| { vm.eq_table(&[8, 9]); });
        check("Fma2", |vm| { vm.mul(8, 9); });
        check("Fma2", |vm| { vm.fma(8, 9, 10); });
        check("Xor7", |vm| { vm.xor(8, 9); });
        check("Dot2Pair", |vm| { vm.emit_dot2_pair(8, 9, 10, 11); });
        check("EqStep", |vm| { vm.emit_eq2(8, 9, 10, 11, 12); });

        // Even reserving ZERO and ONE can fail.
        geom.const_slots.clear();
        let err = EvalVmBuilder::new(geom).try_finish().unwrap_err();
        assert_eq!(err.resource, "constants");
    }

    /// Every region's row weight reads `eq(r[..rv])`; the builder computes one table per point.
    /// Two regions of the same row variables and different points get their own tables (the
    /// values of each point's), and a repeated point costs nothing.
    #[test]
    fn eq_tables_are_shared_by_point_not_by_length() {
        let layout = Layout::new(&[("arena", 22)]).unwrap();
        let seg = layout.id("arena").unwrap();
        let geom = EvalVmGeometry::single_segment(seg, 10, 8, 4, 16, 480, 496, 128, 624, 128, 752, 256, 0, 0, 7, 0);
        let mut vm = EvalVmBuilder::new(geom);
        let (a, b): (Vec<SlotId>, Vec<SlotId>) = ((0..4).collect(), (4..8).collect());
        let ta = vm.eq_table(&a);
        let used = vm.used_mul2_lanes();
        assert_eq!(vm.eq_table(&a), ta);
        assert_eq!(vm.used_mul2_lanes(), used);
        let tb = vm.eq_table(&b);
        assert!(vm.used_mul2_lanes() > used);
        assert!(ta.iter().zip(&tb).all(|(x, y)| x != y));
        let program = vm.try_finish().unwrap();
        let mut rng = SplitMix64::new(7);
        let mut table = vec![0u64; layout.words()];
        let point: Vec<BinExt> = (0..8).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let arena = &mut table[layout.word_range(seg)];
        for (i, &v) in point.iter().enumerate() {
            RowBinExtRegion::write_slot(arena, 3, i >> 3, i & 7, v);
        }
        program.execute(&layout, &mut table);
        let arena = &table[layout.word_range(seg)];
        let read = |t: &[SlotId]| -> Vec<BinExt> {
            t.iter().map(|&s| RowBinExtRegion::read_slot(arena, 3, s as usize >> 3, s as usize & 7)).collect()
        };
        assert_eq!(read(&ta), dsig_binfield::poly::eq_table(&point[..4]));
        assert_eq!(read(&tb), dsig_binfield::poly::eq_table(&point[4..]));
    }

    #[test]
    fn exhausted_dot_bank_can_spill_before_rejecting() {
        // Three products fit as one Mul2 and two Fma2 operations. A reused
        // dot consumes no extra capacity.
        let geom = EvalVmGeometry::single_segment(SegId(0), 5, 0, 1, 2, 2, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0);
        let mut vm = EvalVmBuilder::new(geom);
        let lhs = [8, 9, 10];
        let rhs = [11, 12, 13];
        let dot = vm.dot(&lhs, &rhs);
        assert_eq!(dot, vm.dot(&lhs, &rhs));
        let program = vm.try_finish().unwrap();
        assert_eq!(program.exec_order.len(), 3);
        assert_eq!(program.fma2_ops[0].len(), 2);
    }

    #[test]
    fn selector_siblings_share_one_split_in_either_order() {
        let geom = EvalVmGeometry::single_segment(SegId(0), 4, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        let mut vm = EvalVmBuilder::new(geom);
        let point = [0, 1, 2];
        let leaves = [3, 0, 2, 1].map(|idx| vm.eq_at_index(&point, idx));
        let parent = vm.eq_at_index(&point[2..], 0);
        assert_eq!(vm.xor(leaves[0], leaves[2]), vm.eq_at_index(&point[1..], 1));
        assert_eq!(vm.sum_xor(&leaves), parent);
        assert_eq!(vm.sum_xor(&[leaves[2], leaves[1], leaves[3], leaves[0], parent]), vm.zero());
        assert_eq!(vm.try_finish().unwrap().exec_order.len(), 4);
    }

    #[test]
    fn cached_product_survives_full_multiply_bank() {
        let layout = Layout::new(&[("arena", 16)]).unwrap();
        let seg = layout.id("arena").unwrap();
        let geom = EvalVmGeometry::single_segment(seg, 4, 1, 1, 2, 1, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0);
        let mut vm = EvalVmBuilder::new(geom);
        vm.mul(0, 1);
        vm.mul(0, 2);
        assert!(!vm.has_mul2_capacity());
        let out = vm.fma(1, 0, 2) as usize;
        let program = vm.try_finish().unwrap();
        assert_eq!(program.exec_order.len(), 3);
        let mut words = vec![0; layout.words()];
        let [a, b, c] = [7, 11, 13].map(|x| BinExt::from_gf64(GF2_64(x)));
        for (i, value) in [a, b, c].into_iter().enumerate() {
            RowBinExtRegion::write_slot(&mut words, 3, 0, i, value);
        }
        program.execute(&layout, &mut words);
        assert_eq!(RowBinExtRegion::read_slot(&words, 3, out / 8, out % 8), (a * b) ^ c);
    }

    #[test]
    fn odd_dot_and_spills_match_direct_field_arithmetic() {
        let layout = Layout::new(&[("arena", 16)]).unwrap();
        let seg = layout.id("arena").unwrap();
        // No Mul2, Fma2 or Xor7. The second odd dot has to cancel a
        // nonempty prefix in its last product, and the two remaining
        // pairs and two equality lanes must suffice for four scalar ops.
        let mut geom = EvalVmGeometry::single_segment(seg, 4, 1, 1, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0);
        let bank = |lane_start| VmLaneBank { seg, lane_vars: 4, lane_start, num_lanes: 2, mirror_lane_start: 0 };
        geom.dot2_pair_banks.push(bank(6));
        geom.eq2_banks.push(bank(8));
        let mut vm = EvalVmBuilder::new(geom);
        let first = vm.dot(&[0, 1, 2], &[3, 4, 5]);
        let second = vm.dot(&[0, 2, 4], &[1, 3, 5]);
        let fma = vm.fma(0, 2, first);
        let xor = vm.xor(first, second);
        let product = vm.mul(3, 4);
        let low = vm.mul_one_xor(5, 1);
        assert_eq!(vm.fma(2, 0, first), fma);
        assert_eq!(vm.xor(second, first), xor);
        assert_eq!(vm.mul_one_xor(5, 1), low);
        let program = vm.try_finish().unwrap();
        assert_eq!(program.exec_order.len(), 8);
        let mut rng = SplitMix64::new(0x6bbe_a012);
        let mut words = vec![0; layout.words()];
        let [a, b, c, d, e, f] = [(); 6].map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))));
        for (idx, value) in [a, b, c, d, e, f].into_iter().enumerate() {
            RowBinExtRegion::write_slot(&mut words[layout.word_range(seg)], 3, 0, idx, value);
        }
        program.execute(&layout, &mut words);
        let x = (a * d) ^ (b * e) ^ (c * f);
        let y = (a * b) ^ (c * d) ^ (e * f);
        for (slot, expected) in [
            (first, x), (second, y), (fma, (a * c) ^ x), (xor, x ^ y), (product, d * e), (low, f * (BinExt::ONE ^ b)),
        ] {
            let sw = &words[layout.word_range(seg)];
            let got = RowBinExtRegion::read_slot(sw, 3, slot as usize / 8, slot as usize % 8);
            assert_eq!(got, expected);
        }
    }

    #[test]
    fn eval_vm_multibank_and_external_mirror_prove_inside_unified_step_co() {
        let mut rng = SplitMix64::new(0x55AA_1234);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Arena: 512 lanes x 8 slots = 4,096 BinExt slots (log_k = 12, vars = 21);
        // ext_seg: 128 lanes x 8 slots (vars = 19) hosting external `Dot2` + `Xor7` + `Fma2` banks mirrored into arena!
        // ind: 4,096 queries (log_n = 12, vars = 18).
        let layout = Layout::new(&[("arena", 21), ("ext", 19), ("ind", 18)]).unwrap();
        let arena_seg = layout.id("arena").unwrap();
        let ext_seg = layout.id("ext").unwrap();
        let ind_seg = layout.id("ind").unwrap();

        let const_slots: Vec<SlotId> = (40..120).map(|s| s as SlotId).collect(); // lanes 5..15
        let geom = EvalVmGeometry {
            arena_seg,
            arena_lane_vars: 9,
            const_slots,
            mul2_banks: vec![VmLaneBank {
                seg: arena_seg,
                lane_vars: 9,
                lane_start: 16,
                num_lanes: 160,
                mirror_lane_start: 0,
            }],
            dot2_banks: vec![VmLaneBank {
                seg: ext_seg,
                lane_vars: 7,
                lane_start: 0,
                num_lanes: 32,
                mirror_lane_start: 180, // 32/8 = 4 mirror lanes (180..184)
            }],
            dot2_pair_banks: vec![VmLaneBank {
                seg: ext_seg,
                lane_vars: 7,
                lane_start: 32,
                num_lanes: 16,
                mirror_lane_start: 184, // 16/8 = 2 mirror lanes (184..186)
            }],
            eq2_banks: vec![VmLaneBank {
                seg: ext_seg,
                lane_vars: 7,
                lane_start: 48,
                num_lanes: 16,
                mirror_lane_start: 186, // 16/8 = 2 mirror lanes (186..188)
            }],
            xor7_banks: vec![VmLaneBank {
                seg: ext_seg,
                lane_vars: 7,
                lane_start: 64,
                num_lanes: 32,
                mirror_lane_start: 188, // 32/8 = 4 mirror lanes (188..192)
            }],
            fma2_banks: vec![
                VmLaneBank {
                    seg: ext_seg,
                    lane_vars: 7,
                    lane_start: 96,
                    num_lanes: 32,
                    mirror_lane_start: 192, // 32/4 = 8 mirror lanes (192..200)
                },
                VmLaneBank {
                    seg: arena_seg,
                    lane_vars: 9,
                    lane_start: 208,
                    num_lanes: 96,
                    mirror_lane_start: 0,
                },
            ],
            assert_ranges: (0..8)
                .map(|s| VmAssertRange { lane_start: 200, lane_count: 4, slot_idx: s })
                .collect(),
            nz_bit_lane: 4,
            nz_bit_slot: 0,
        };

        let mut words = vec![0u64; layout.words()];
        let r6: Vec<BinExt> = (0..6).map(|_| ext()).collect();
        let rho6: Vec<BinExt> = (0..6).map(|_| ext()).collect();
        let rho9: Vec<BinExt> = (0..9).map(|_| ext()).collect();
        let zeta = ext();
        {
            let aw = &mut words[layout.word_range(arena_seg)];
            for i in 0..6 {
                RowBinExtRegion::write_slot(aw, 3, i >> 3, i & 7, r6[i]);
                RowBinExtRegion::write_slot(aw, 3, (6 + i) >> 3, (6 + i) & 7, rho6[i]);
            }
            for i in 0..9 {
                RowBinExtRegion::write_slot(aw, 3, (12 + i) >> 3, (12 + i) & 7, rho9[i]);
            }
            RowBinExtRegion::write_slot(aw, 3, 21 >> 3, 21 & 7, zeta);
            RowBinExtRegion::write_slot(aw, 3, geom.nz_bit_lane, geom.nz_bit_slot as usize, BinExt::ONE);
        }

        let r6_s: Vec<SlotId> = (0..6).map(|i| i as SlotId).collect();
        let rho6_s: Vec<SlotId> = (6..12).map(|i| i as SlotId).collect();
        let rho9_s: Vec<SlotId> = (12..21).map(|i| i as SlotId).collect();
        let zeta_s: SlotId = 21;

        let mut b = EvalVmBuilder::new(geom.clone());
        let s_shift = b.eq_shifted_range(&r6_s, &rho6_s, 7, 19, 25);
        // Exercise aligned-block fast-path (`base_r = 16*2 = 32`, `base_rho = 16*1 = 16`, `count = 12`).
        let s_blk = b.eq_shifted_range(&r6_s, &rho6_s, 32, 16, 12);
        // Exercise Shift(-1) inside a 16-block (`base_r = 17, base_rho = 16, count = 15`).
        let s_sh1 = b.eq_shifted_range(&r6_s, &rho6_s, 17, 16, 15);
        let s_child = b.eq_child_range(&r6_s, &rho6_s, 3, 11, 12);
        let s_s4 = b.eq_stride4_range(&r6_s, &rho6_s, 2, 5, 9);
        let s_rsum = b.eq_range_sum(&r6_s, 9, 27);
        let s_geom = b.geom_range_weight(zeta_s, &r6_s, 5, 29);
        let s_beta = b.tilde_beta_frob(73, &rho9_s);
        let s_bg64 = b.tilde_beta_gf64_frob(0, &rho6_s);
        let s_rotr = b.shift_bilinear(ShiftOp::Rotr64(17), &r6_s, &rho6_s);
        let s_sar = b.shift_bilinear(ShiftOp::Sar(63), &r6_s, &rho6_s);
        let start = b.used_dot2_lanes();
        let odd_a = b.dot(&r6_s[..3], &rho6_s[..3]);
        let odd_b = b.dot(&r6_s[3..], &rho6_s[3..]);
        assert_eq!(b.used_dot2_lanes(), start + 4);
        let s_dot = b.dot(&r6_s, &rho6_s);
        let s_dot2 = b.dot(&r6_s[..2], &rho6_s[..2]);
        let s_eq6 = b.eq_eval(&r6_s, &rho6_s);
        let s_xsum = b.sum_xor(&rho9_s);

        let exp_shift = eq_shifted_range(&r6, &rho6, 7, 19, 25);
        let exp_blk = eq_shifted_range(&r6, &rho6, 32, 16, 12);
        let exp_sh1 = eq_shifted_range(&r6, &rho6, 17, 16, 15);
        let exp_child = eq_child_range(&r6, &rho6, 3, 11, 12);
        let exp_s4 = eq_stride4_range(&r6, &rho6, 2, 5, 9);
        let exp_rsum = eq_range_sum(&r6, 9, 27);
        let exp_geom = geom_range_weight(zeta, &r6, 5, 29);
        let exp_beta = tilde_beta_frob(73, &rho9);
        let exp_bg64 = tilde_beta_gf64(0, &rho6);
        let eq_r6 = dsig_binfield::poly::eq_table(&r6);
        let eq_rho6 = dsig_binfield::poly::eq_table(&rho6);
        let exp_rotr = shift_bilinear(ShiftOp::Rotr64(17), &eq_r6, &eq_rho6);
        let exp_sar = shift_bilinear(ShiftOp::Sar(63), &eq_r6, &eq_rho6);
        let exp_dot = r6.iter().zip(&rho6).fold(BinExt::ZERO, |a, (&x, &y)| a ^ (x * y));
        let exp_dot2 = (r6[0] * rho6[0]) ^ (r6[1] * rho6[1]);
        let exp_eq6 = dsig_binfield::poly::eq_eval(&r6, &rho6);
        let exp_xsum = rho9.iter().copied().fold(BinExt::ZERO, |a, x| a ^ x);

        assert!(b.used_dot2_pair_lanes() > 0, "expected Dot2Pair bank usage");
        assert!(b.used_eq2_lanes() > 0, "expected EqStep bank usage");

        for (got_s, exp_v) in [
            (s_shift, exp_shift),
            (s_blk, exp_blk),
            (s_sh1, exp_sh1),
            (s_child, exp_child),
            (s_s4, exp_s4),
            (s_rsum, exp_rsum),
            (s_geom, exp_geom),
            (s_beta, exp_beta),
            (s_bg64, exp_bg64),
            (s_rotr, exp_rotr),
            (s_sar, exp_sar),
            (odd_a, exp_dot2 ^ (r6[2] * rho6[2])),
            (odd_b, exp_dot ^ exp_dot2 ^ (r6[2] * rho6[2])),
            (s_dot, exp_dot),
            (s_dot2, exp_dot2),
            (s_eq6, exp_eq6),
            (s_xsum, exp_xsum),
        ] {
            let c_exp = b.const_ext(exp_v);
            b.assert_eq_if_nz(got_s, c_exp);
        }

        let prog = b.finish();
        prog.execute(&layout, &mut words);

        let mut reg_arena = RowBinExtRegion::new(arena_seg, 9, 3);
        let mut reg_ext = RowBinExtRegion::new(ext_seg, 7, 3);
        geom.emit_rows_for_region(&mut reg_arena);
        geom.emit_rows_for_region(&mut reg_ext);

        let mut link_ranges = Vec::new();
        geom.emit_mirror_links(&mut link_ranges);

        let mut val_sources = Vec::new();
        let q_used = geom.emit_bshout_val_ranges(0, &mut val_sources);
        assert!(q_used <= (1 << 12));
        let bshout = BinExtShoutSpec { arena_seg, log_k: 12, ind_seg, log_n: 12, val_sources };

        let addrs = prog.bshout_query_addrs();
        let ind_w = &mut words[layout.word_range(ind_seg)];
        for i in 0..(1 << 12) {
            let a = addrs.get(i).copied().unwrap_or(geom.zero_slot() as usize);
            ind_w[i] = bshout.encode_ind_word(a);
        }

        let spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![reg_arena, reg_ext],
            link_ranges,
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: Some(bshout),
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        spec.check_witness(&Bits { layout: &layout, words: &words }, &[]).unwrap();

        let mut xrng = XofRng::from_seed([99; 32]);
        let mut tp = BinTranscript::new(b"vm-mb-test");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"vm", &mut tp).unwrap();
        let uni = UnifiedStepCo { spec: &spec, vk_digest: [0x33; 50], dynamic_values: &[], prior_claims: &[], bound: false };
        let proof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"vm-mb-test");
        let mut sv = SlabVerifier::new(layout, &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"vm", &mut tv).unwrap();
        sv.run(&uni, &proof, &mut tv).unwrap();
        sv.finish(&op, &mut tv).unwrap();
    }
}
