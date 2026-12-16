//! Bind the two SDW1 openings in the same unified reduction.

use super::*;
use crate::bshout::{BinExtShoutSpec, BinExtShoutValRange};
use crate::circuit_layout::{SW_W_FIB_ADDR, SW_W_OFF1, SW_W_POS0_SH, SW_W_POS1, SW_W_QCARRY, SW_W_QIDX};
use crate::structured::CrossSegMask;

/// Add the stage transition to [`WrapBaseFoldLayout::emit_links`].
///
/// The second-stage fibers occupy the start of the lookup arena in draw
/// order. Its first Q reads select one symbol from each. The base fold
/// output already linked into the algebra segment is the claimed value.
/// Use slot 7 of the extension codeword lanes for these claims. In the
/// words segment reserve five consecutive words starting at `tw6_word`
/// per query (stride 32). The first belongs to the base fold.
#[derive(Clone, Copy, Debug)]
pub struct WrapSelector {
    pub extension: WrapExtensionFoldLayout,
    pub ports: WrapFiberPorts,
}

impl WrapSelector {
    /// Append the selector to the same word region, link table and
    /// lookup argument that the enclosing verifier uses. Other lookup
    /// sources must use the suffix following the Q dynamic queries.
    pub fn emit(
        &self,
        sw: &mut StructWordRegion,
        ranges: &mut Vec<LinkRangeRule>,
        lookup: &mut BinExtShoutSpec,
        subs: &Subspaces,
    ) {
        let ext = self.extension;
        let p = self.ports;
        let n = ext.q_count;
        let tw = p.tw6_word % 32;
        let tw_lane = p.tw6_word / 32;
        assert_eq!(sw.word_vars, 5);
        assert!(tw + 5 <= 32 && tw_lane >= SW_Q_LANE_BASE + n);
        assert_eq!(ext.fiber_base, 0);
        assert!(n > 0 && n <= 1 << lookup.log_n);
        assert_eq!(lookup.arena_seg, p.algebra);
        assert!(ext.end_lane() * 8 <= 1 << lookup.log_k);
        assert_eq!(p.output_word, ext.cw_base() * 64 + 56);
        assert!(lookup.val_sources.iter().all(|r| r.q_start >= n));
        lookup.val_sources.push(BinExtShoutValRange {
            q_start: 0,
            count: n,
            seg: p.algebra,
            lane_vars: lookup.log_k - 3,
            slot_vars: 3,
            lane_start: ext.cw_base(),
            slot_idx: 7,
        });

        let start = SW_Q_LANE_BASE;
        let word = |w: usize| StructWordLin::same(w as u32);
        let shift = |w: usize, op| StructWordTerm::same(w as u32, op);
        sw.push_xor(start, n, word(SW_W_POS1).with_term(shift(SW_W_POS0, ShiftOp::Srl(4))));
        sw.push_and(start, n, word(SW_W_POS0), StructWordLin::from_const(15), word(SW_W_OFF1));

        // Prove q by induction. For q>0 carry[0]=1 and
        // carry[i+1] = bit(q-1,i) AND carry[i].
        sw.push_xor(start, 1, word(SW_W_QIDX));
        if n > 1 {
            let prev = StructWordTerm::shifted(SW_W_QIDX as u32, ShiftOp::Id, -1);
            let one = || StructWordLin::from_const(1);
            sw.push_and(start + 1, n - 1, word(SW_W_QCARRY), one(), one());
            sw.push_and(
                start + 1,
                n - 1,
                StructWordLin::zero().with_term(prev),
                word(SW_W_QCARRY),
                StructWordLin::zero().with_term(shift(SW_W_QCARRY, ShiftOp::Srl(1))),
            );
            sw.push_xor(start + 1, n - 1, word(SW_W_QIDX).with_term(prev).with_term(shift(SW_W_QCARRY, ShiftOp::Id)));
        }
        sw.push_xor(
            start,
            n,
            word(SW_W_FIB_ADDR).with_term(shift(SW_W_QIDX, ShiftOp::Sll(4))).with_term(shift(SW_W_OFF1, ShiftOp::Id)),
        );
        sw.push_cross_and(
            start,
            n,
            StructWordLin::from_const(u64::MAX),
            CrossSegMask {
                seg: lookup.ind_seg,
                lane_vars: lookup.log_n,
                word_vars: 0,
                word_idx: 0,
                lane_base: 0,
                op: ShiftOp::Srl(lookup.addr_bit(0) as u8),
            },
            0,
            word(SW_W_FIB_ADDR),
        );

        // Clear the four low index bits in the affine twiddle coordinate.
        // Subspace basis vectors contain only the linear part, so the
        // coset offset already in tw6 survives exactly once.
        let mut aligned = word(tw + 4).with_term(shift(tw, ShiftOp::Id));
        for b in 0..4 {
            let tmp = SW_W_POS0_SH + b;
            sw.push_xor(start, n, word(tmp).with_term(shift(SW_W_POS0, ShiftOp::Sll(63 - b as u8))));
            let mask = StructWordTerm::shifted(tmp as u32, ShiftOp::Sar(63), start as i32 - tw_lane as i32);
            let dst = if b == 3 {
                aligned.clone()
            } else {
                aligned = aligned.with_term(shift(tw + 1 + b, ShiftOp::Id));
                word(tw + 1 + b)
            };
            sw.push_and(
                tw_lane,
                n,
                StructWordLin::from_const(subs.step_basis(6)[b].0),
                StructWordLin::zero().with_term(mask),
                dst,
            );
        }
        ranges.push(LinkRangeRule {
            src_seg: sw.seg,
            src_word_base: p.tw6_word + 4,
            src_stride_log: 5,
            dst_seg: p.algebra,
            dst_word_base: ext.split_tw_lane(0) * 64 + 56 + 4,
            dst_stride_log: 6,
            count: n,
            word_pairs: vec![(0, 0)],
        });
        // Extension rounds consume the next four consecutive challenges.
        for (src, stride, dst_slot) in [(p.alpha_word, 6, 0), (p.beta_word, 3, 4)] {
            ranges.push(LinkRangeRule {
                src_seg: p.algebra,
                src_word_base: src + (7 << stride),
                src_stride_log: stride,
                dst_seg: p.algebra,
                dst_word_base: ext.chal_lane * 64 + dst_slot * 8,
                dst_stride_log: 3,
                count: 4,
                word_pairs: (0..5).map(|i| (i, i)).collect(),
            });
        }
    }

    /// Synthesize query words and the dynamic lookup prefix using the
    /// base gadget's outputs. The lookup compares those values to the
    /// independently committed extension symbols.
    pub fn fill(
        &self,
        raw: &[u64],
        outputs: &[BinExt],
        sw_seg: SegId,
        layout: &dsig_slab::Layout,
        words: &mut [u64],
        lookup: &BinExtShoutSpec,
        subs: &Subspaces,
    ) {
        assert_eq!(raw.len(), self.extension.q_count);
        assert_eq!(outputs.len(), raw.len());
        for (q, &draw) in raw.iter().enumerate() {
            let sw = &mut words[layout.word_range(sw_seg)];
            let pos = draw & ((1 << STEP_HEIGHT0) - 1);
            let addr = (q << 4) | (pos as usize & 15);
            let idx = (SW_Q_LANE_BASE + q) * 32;
            sw[idx + SW_W_RAW_Q] = draw;
            sw[idx + SW_W_POS0] = pos;
            sw[idx + SW_W_POS1] = pos >> 4;
            sw[idx + SW_W_OFF1] = pos & 15;
            sw[idx + SW_W_QIDX] = q as u64;
            sw[idx + SW_W_QCARRY] = (q ^ q.saturating_sub(1)) as u64;
            sw[idx + SW_W_FIB_ADDR] = addr as u64;
            sw[idx + SW_W_TW0_BASE] = (pos << 7) ^ subs.twiddle(0, 0).0;
            let tw = self.ports.tw6_word + q * 32;
            sw[tw] = subs.twiddle(6, pos as usize).0;
            for b in 0..4 {
                sw[idx + SW_W_POS0_SH + b] = pos << (63 - b);
                if b < 3 {
                    sw[tw + 1 + b] = subs.step_basis(6)[b].0 * ((pos >> b) & 1);
                }
            }
            sw[tw + 4] = subs.twiddle(6, (pos as usize) & !15).0;
            words[layout.word_range(lookup.ind_seg).start + q] = lookup.encode_ind_word(addr);
            RowBinExtRegion::write_slot(
                &mut words[layout.word_range(self.ports.algebra)],
                3,
                self.extension.cw_base() + q,
                7,
                outputs[q],
            );
        }
    }
}
