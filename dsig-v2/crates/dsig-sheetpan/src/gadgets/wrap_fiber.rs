//! First opening of a `[7,4]` Slab proof. A fiber of 128 base symbols folds
//! to one extension symbol at index `pos0` in the second codeword.
//!
//! Use both [`WrapBaseFoldLayout::emit_rows`] and [`WrapBaseFoldLayout::emit_links`].
//! The latter connects the leaf sponge, the transcript ports and the
//! selected symbol port. Bind those ports to the surrounding verifier,
//! including a TurboSHAKE12 coprocessor over the same Keccak segment.

use dsig_binfield::{
    BinExt, GF2_64,
    pcs::{BinPcsError, Subspaces, TreeOpening},
};

pub mod auth;
mod selector;
pub use selector::WrapSelector;

use super::lin_twiddle;

/// SDW1 starts the four extension rounds after seven base rounds.
pub type WrapExtensionFoldLayout = super::ExtensionFoldLayout<7>;
use crate::circuit_layout::{STEP_HEIGHT0, SW_Q_LANE_BASE, SW_W_POS0, SW_W_RAW_Q, SW_W_TW0_BASE};
use crate::structured::{LaneRef, RowBinExtLin as Lin, RowBinExtRegion, RowBinExtTerm as Term};
use crate::structured::{LinkRangeRule, LinkTripleRule, StructWordLin, StructWordRegion, StructWordTerm};
use dsig_binfield::merkle::bin_leaf_addr;
use dsig_field::keccak::{DOMAIN_LEAF, keccak_p};
use dsig_slab::{SegId, word_ops::ShiftOp};

/// Each lane has eight slots. Only slot zero uses packed base symbols.
/// A holds 8 symbols, one product and 6 fold outputs per lane. B handles
/// pairs of A lanes. C handles pairs of B lanes, then groups of four C
/// lanes finish the fiber. All strides are supported by `LaneRef`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapBaseFoldLayout {
    pub q_count: usize,
}

fn field(t: Term) -> Lin {
    Lin::zero().with_term(t)
}

fn base(x: GF2_64) -> Lin {
    Lin::constant(BinExt::from_gf64(x))
}

fn at(lane_ref: LaneRef, slot: u32) -> Term {
    Term { lane_ref, ..Term::same(slot) }
}

fn coord(lane_ref: LaneRef, word: u8) -> Term {
    Term { lane_ref, ..Term::same_gf64(0, word) }
}

impl WrapBaseFoldLayout {
    /// Expand the canonical merged opening in transcript order, preserving
    /// repeated draws. This is witness material only. No path is accepted here.
    pub fn unpack(&self, raw: &[u64], opening: &TreeOpening) -> Result<(Vec<usize>, Vec<[GF2_64; 128]>), BinPcsError> {
        if raw.len() != self.q_count || !opening.ext_fibers.is_empty() {
            return Err(BinPcsError::Shape);
        }
        let pos: Vec<_> = raw.iter().map(|&w| w as usize & ((1 << STEP_HEIGHT0) - 1)).collect();
        let mut keys = pos.clone();
        keys.sort_unstable();
        keys.dedup();
        if opening.base_fibers.len() != keys.len() * 128 {
            return Err(BinPcsError::Shape);
        }
        let fibers = pos
            .iter()
            .map(|p| {
                let i = keys.binary_search(p).unwrap() * 128;
                opening.base_fibers[i..i + 128].try_into().unwrap()
            })
            .collect();
        Ok((pos, fibers))
    }

    fn b(&self) -> usize {
        16 * self.q_count
    }

    fn c(&self) -> usize {
        24 * self.q_count
    }

    pub fn total_lanes(&self) -> usize {
        28 * self.q_count + 2
    }

    pub fn alpha_loc(&self, step: usize) -> (usize, usize) {
        assert!(step < 7);
        (self.total_lanes() - 2, 1 + step)
    }

    pub fn beta_loc(&self, step: usize) -> (usize, usize) {
        assert!(step < 7);
        (self.total_lanes() - 1, 1 + step)
    }

    pub fn out_loc(&self, q: usize) -> (usize, usize) {
        (self.c() + 4 * q, 7)
    }

    /// Segment-local word offsets. Consecutive queries advance 1024
    /// words for the input symbols and 256 words for twiddles and output.
    pub fn fiber_word(&self, q: usize, i: usize) -> usize {
        assert!(i < 128);
        (16 * q + i / 8) * 64 + i % 8
    }

    pub fn tw0_word(&self, q: usize) -> usize {
        (self.c() + 4 * q) * 64
    }

    pub fn tw6_word(&self, q: usize) -> usize {
        self.tw0_word(q) + 6
    }

    // Describe assignments once in dependency order. Each assignment is one
    // SIMD equation out = a*b + c. Its destinations are also the witness writes.
    fn assignments(&self, subs: &Subspaces, g0_invs: &[GF2_64], mut assign: impl FnMut(usize, Term, Lin, Lin, Lin)) {
        let q = self.q_count;
        let b = self.b() as i32;
        let c = self.c() as i32;
        let b_lane = LaneRef::Shift(b);
        let c_lane = LaneRef::Shift(c);
        let quarter = |i| LaneRef::Stride4(c + i);
        let half = |i| LaneRef::Child(b + i);

        // C[4q] holds the linked coordinate. Derive every other C and B
        // coordinate by linear differences, paying the coset offset once.
        for i in 1..4 {
            assign(
                q,
                coord(quarter(i), 0),
                Lin::zero(),
                Lin::zero(),
                field(coord(quarter(0), 0)).with_const(BinExt::from_gf64(lin_twiddle(subs, 0, i as usize * 16))),
            );
        }
        for i in 0..2 {
            assign(
                4 * q,
                coord(half(i), 0),
                Lin::zero(),
                Lin::zero(),
                field(coord(c_lane, 0)).with_const(BinExt::from_gf64(lin_twiddle(subs, 0, i as usize * 8))),
            );
        }

        // Frobenius recurrence. B covers 16 symbols, C covers 32. After
        // step 4, only the first quarter's base coordinate is needed.
        for (count, lane, steps) in [(8 * q, b_lane, 1..4), (4 * q, c_lane, 4..6), (q, quarter(0), 6..8)] {
            for step in steps {
                let prev = if step == 4 { coord(half(0), 3) } else { coord(lane, step - 1) };
                assign(
                    count,
                    coord(lane, step),
                    field(prev).with_term(Term { frob: 1, ..prev }),
                    base(g0_invs[step as usize]),
                    Lin::zero(),
                );
            }
        }

        // Consecutive pairs have y and y+1, so share a single beta*y.
        // One row per product and one per fold, including the final pair.
        let fixed = |(lane, slot): (usize, usize)| Term::fixed(slot as u32, 0, lane as u32);
        for (s, width, count) in [(0, 8, 8 * q), (1, 4, 8 * q), (2, 2, 8 * q), (3, 2, 4 * q), (4, 1, 4 * q), (5, 2, q), (6, 1, q)]
        {
            let lane = match s {
                0..=2 => b_lane,
                3..=4 => c_lane,
                _ => quarter(0),
            };
            let x = if s == 3 { coord(half(0), 3) } else { coord(lane, s as u8) };
            let y = coord(lane, s as u8 + 1);
            let alpha = fixed(self.alpha_loc(s));
            let beta = fixed(self.beta_loc(s));
            let a = |i: u32| LaneRef::Child(i as i32);
            for u in 0..width {
                let m = match s {
                    0 if u < 4 => at(a(u / 2), 1),
                    0 => at(lane, u / 2 - 1),
                    1 => at(lane, 3 + u / 2),
                    2 => at(lane, 5),
                    3 => at(lane, 1),
                    4 => at(lane, 2),
                    5 => at(quarter(0), 6),
                    6 => at(quarter(1), 6),
                    _ => unreachable!(),
                };
                if u % 2 == 0 {
                    let dy = lin_twiddle(subs, s + 1, u as usize / 2);
                    assign(count, m, field(beta), base(dy).with_term(y), Lin::zero());
                }
                let mut factor = base(lin_twiddle(subs, s, u as usize)).with_term(alpha).with_term(x).with_term(m);
                if u % 2 != 0 {
                    factor = factor.with_term(beta);
                }
                let input = |i: u32| match s {
                    0 => coord(a(i / 8), (i % 8) as u8),
                    1 => at(a(i / 4), 2 + i % 4),
                    2 => at(a(i / 2), 6 + i % 2),
                    3 => at(half((i / 2) as i32), 6 + i % 2),
                    4 => at(lane, 4 + i),
                    5 => at(quarter(i as i32), 3),
                    6 => at(quarter(2 + i as i32), 7),
                    _ => unreachable!(),
                };
                let out = match s {
                    0 => at(a(u / 4), 2 + u % 4),
                    1 => at(a(u / 2), 6 + u % 2),
                    2 => at(lane, 6 + u),
                    3 => at(lane, 4 + u),
                    4 => at(lane, 3),
                    5 => at(quarter(2 + u as i32), 7),
                    6 => at(lane, 7),
                    _ => unreachable!(),
                };
                let lo = input(2 * u);
                assign(count, out, factor, field(lo).with_term(input(2 * u + 1)), field(lo));
            }
        }
    }

    /// Reserve slot 0 for packed words and emit all internal constraints.
    pub fn emit_rows(&self, reg: &mut RowBinExtRegion, subs: &Subspaces, g0_invs: &[GF2_64]) {
        assert_eq!(reg.slot_vars, 3);
        assert!(self.q_count > 0 && self.total_lanes() <= reg.num_lanes());
        assert_eq!(reg.packed_gf64_slots & !1, 0, "slots 1 through 7 require canonical extension tails");
        reg.packed_gf64_slots = 1;
        self.assignments(subs, g0_invs, |count, out, a, b, c| {
            reg.push_mul(0, count, a, b, c.with_term(out));
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fill(
        &self,
        words: &mut [u64],
        queries: &[usize],
        fibers: &[[GF2_64; 128]],
        alphas: &[BinExt; 7],
        betas: &[BinExt; 7],
        subs: &Subspaces,
        g0_invs: &[GF2_64],
    ) -> Vec<BinExt> {
        assert_eq!(queries.len(), self.q_count);
        assert_eq!(fibers.len(), self.q_count);
        for s in 0..7 {
            for ((lane, slot), value) in [(self.alpha_loc(s), alphas[s]), (self.beta_loc(s), betas[s])] {
                RowBinExtRegion::write_slot(words, 3, lane, slot, value);
            }
        }
        for (q, &pos) in queries.iter().enumerate() {
            for (i, f) in fibers[q].iter().enumerate() {
                words[self.fiber_word(q, i)] = f.0;
            }
            words[self.tw0_word(q)] = subs.twiddle(0, pos << 6).0;
        }
        self.assignments(subs, g0_invs, |count, out, a, b, c| {
            for i in 0..count {
                let eval = |l| RowBinExtRegion::eval_lin_words(l, words, 3, i);
                let value = eval(&a) * eval(&b) ^ eval(&c);
                let lane = out.lane_ref.resolve(i);
                let slot = out.slot as usize;
                if let Some(w) = out.gf64_word {
                    words[lane * 64 + slot * 8 + w as usize] = value.0[0].0;
                } else {
                    RowBinExtRegion::write_slot(words, 3, lane, slot, value);
                }
            }
        });
        (0..self.q_count)
            .map(|q| {
                let (lane, slot) = self.out_loc(q);
                RowBinExtRegion::read_slot(words, 3, lane, slot)
            })
            .collect()
    }
}

/// Segment-relative offsets for the first opening. The three algebra
/// offsets refer to the first value in each run. Challenges come from
/// the sumcheck (one alpha per lane and one beta per slot). The folded
/// values go to the dynamic lookup (one result per lane).
#[derive(Clone, Copy, Debug)]
pub struct WrapFiberPorts {
    pub algebra: SegId,
    pub alpha_word: usize,
    pub beta_word: usize,
    pub output_word: usize,
    /// In the words segment, the alignment code consumes the step-6 coordinate here, stride 32.
    pub tw6_word: usize,
    /// Eight groups of Q TurboSHAKE12 instances. Output words 0..6 of
    /// the last group feed the first Merkle level.
    pub leaf_blocks: [usize; 8],
}

impl WrapBaseFoldLayout {
    /// Bind both sides of the arithmetic to the existing Step-style
    /// algebra and words ports. The caller supplies the transcript squeeze
    /// rules for raw queries and challenges, the Keccak coprocessor, the
    /// Merkle paths and the lookup selecting each second-stage symbol.
    #[allow(clippy::too_many_arguments)]
    pub fn emit_links(
        &self,
        ports: &WrapFiberPorts,
        fold: SegId,
        sw: &mut StructWordRegion,
        keccak: &mut StructWordRegion,
        ranges: &mut Vec<LinkRangeRule>,
        triples: &mut Vec<LinkTripleRule>,
        subs: &Subspaces,
    ) {
        let q = self.q_count;
        assert_eq!(sw.word_vars, 5);
        assert_eq!(keccak.word_vars, 5);
        let instances = keccak.num_lanes() / 2;
        let blocks = ports.leaf_blocks;
        for (i, &block) in blocks.iter().enumerate() {
            assert!(block + q <= instances);
            assert!(blocks[..i].iter().all(|p| block.abs_diff(*p) >= q));
        }
        let k = keccak.seg;
        let mut link = |src_seg, src_word_base, src_stride_log, dst_seg, dst_word_base, dst_stride_log, count, word_pairs| {
            ranges.push(LinkRangeRule {
                src_seg,
                src_word_base,
                src_stride_log,
                dst_seg,
                dst_word_base,
                dst_stride_log,
                count,
                word_pairs,
            });
        };
        let loc = |(lane, slot): (usize, usize)| lane * 64 + slot * 8;
        let same = |n| (0..n).map(|i| (i, i)).collect::<Vec<_>>();
        link(ports.algebra, ports.alpha_word, 6, fold, loc(self.alpha_loc(0)), 3, 7, same(5));
        link(ports.algebra, ports.beta_word, 3, fold, loc(self.beta_loc(0)), 3, 7, same(5));
        link(fold, loc(self.out_loc(0)), 8, ports.algebra, ports.output_word, 6, q, same(5));

        // The queried address feeds both the affine fold and the addressed hash.
        sw.push_and(
            SW_Q_LANE_BASE,
            q,
            StructWordLin::same(SW_W_RAW_Q as u32),
            StructWordLin::from_const((1 << STEP_HEIGHT0) - 1),
            StructWordLin::same(SW_W_POS0 as u32),
        );
        sw.push_xor(
            SW_Q_LANE_BASE,
            q,
            StructWordLin::same(SW_W_TW0_BASE as u32)
                .with_term(StructWordTerm::same(SW_W_POS0 as u32, ShiftOp::Sll(7)))
                .with_const(subs.twiddle(0, 0).0),
        );
        let query = SW_Q_LANE_BASE * 32;
        link(sw.seg, query + SW_W_TW0_BASE, 5, fold, self.tw0_word(0), 8, q, same(1));
        link(fold, self.tw6_word(0), 8, sw.seg, ports.tw6_word, 5, q, same(1));

        // 7 full rate blocks, then 9 symbols, le64(pos0), domain and pad.
        let payload = |block: usize| (0..17.min(128 - block * 17)).map(move |i| (self.fiber_word(0, block * 17 + i), i));
        link(fold, 0, 10, k, blocks[0] * 32, 5, q, payload(0).collect());
        for w in 17..25 {
            keccak.push_xor(blocks[0], q, StructWordLin::same(w));
        }
        for block in 1..8 {
            let prev = instances + blocks[block - 1];
            let cur = blocks[block];
            let mut pairs: Vec<_> = (17..25).map(|i| (i, i)).collect();
            if block == 7 {
                pairs.extend((11..16).map(|i| (i, i)));
                for (w, constant) in [(10, DOMAIN_LEAF as u64), (16, 1 << 63)] {
                    keccak.push_xor(
                        cur,
                        q,
                        StructWordLin::same(w)
                            .with_term(StructWordTerm::shifted(w, ShiftOp::Id, prev as i32 - cur as i32))
                            .with_const(constant),
                    );
                }
                triples.push(LinkTripleRule {
                    a_seg: k,
                    a_word_base: prev * 32 + 9,
                    a_stride_log: 5,
                    b_seg: sw.seg,
                    b_word_base: query + SW_W_POS0,
                    b_stride_log: 5,
                    c_seg: k,
                    c_word_base: cur * 32 + 9,
                    c_stride_log: 5,
                    count: q,
                    word_triples: vec![(0, 0, 0)],
                });
            }
            link(k, prev * 32, 5, k, cur * 32, 5, q, pairs);
            triples.push(LinkTripleRule {
                a_seg: k,
                a_word_base: prev * 32,
                a_stride_log: 5,
                b_seg: fold,
                b_word_base: 0,
                b_stride_log: 10,
                c_seg: k,
                c_word_base: cur * 32,
                c_stride_log: 5,
                count: q,
                word_triples: payload(block).map(|(src, i)| (i, src, i)).collect(),
            });
        }
    }

    /// Write the leaf states into a stacked Keccak input/output segment.
    /// Other permutations, including unused instances, belong to the caller.
    pub fn fill_leaves(&self, ports: &WrapFiberPorts, keccak: &mut [u64], queries: &[usize], fibers: &[[GF2_64; 128]]) {
        assert_eq!(queries.len(), self.q_count);
        assert_eq!(fibers.len(), self.q_count);
        let instances = keccak.len() / 64;
        for (q, &pos) in queries.iter().enumerate() {
            let mut state = [0; 25];
            for (block, chunk) in fibers[q].chunks(17).enumerate() {
                for (dst, symbol) in state.iter_mut().zip(chunk) {
                    *dst ^= symbol.0;
                }
                if block == 7 {
                    state[9] ^= bin_leaf_addr(0, pos as u64);
                    state[10] ^= DOMAIN_LEAF as u64;
                    state[16] ^= 1 << 63;
                }
                let lane = ports.leaf_blocks[block] + q;
                let input = lane * 32;
                let output = (instances + lane) * 32;
                keccak[input..input + 25].copy_from_slice(&state);
                keccak_p(&mut state, 12);
                keccak[output..output + 25].copy_from_slice(&state);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bshout::BinExtShoutSpec;
    use crate::unified::UnifiedStepSpec;
    use dsig_binfield::{
        BinTarget,
        merkle::hash_leaf_gf64,
        pcs::{BinPcsParams, OpenedFibers},
    };
    use dsig_field::rng::SplitMix64;
    use dsig_slab::{Bits, Layout};

    #[test]
    #[ignore = "set DWW_WRAP_FIBERS to the SDW1 inspector export"]
    fn wrap_fiber_recorded_opening() {
        let wire = std::fs::read(std::env::var_os("DWW_WRAP_FIBERS").unwrap()).unwrap();
        let mut r = dsig_binfield::wire::Reader::new(&wire);
        let folds: Vec<_> = (0..11).map(|_| (r.ext().unwrap(), r.ext().unwrap())).collect();
        let raw: Vec<_> = (0..116).map(|_| r.word().unwrap()).collect();
        let opening = dsig_slab::SlabOpening::from_bytes(r.rest()).unwrap();
        assert!(opening.batch.is_none());
        exercise(&raw, &folds, &opening.pcs.openings, Some(&opening.pcs.final_coeffs));
    }

    #[test]
    fn wrap_fiber_matches_native_openings() {
        let mut rng = SplitMix64::new(0x701d);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let coins: Vec<_> = (0..11).map(|_| (ext(), ext())).collect();
        // Out of order, duplicate, sibling positions, both extremes.
        let mut raw: Vec<_> = (0..112).map(|i| i * 4609).collect();
        raw.extend([1, 15, u64::MAX, 1 << 19]);
        let openings = [
            TreeOpening {
                base_fibers: (0..115 * 128).map(|_| GF2_64(rng.next_u64())).collect(),
                ext_fibers: vec![],
                siblings: vec![],
            },
            TreeOpening { base_fibers: vec![], ext_fibers: vec![coins[0].0; 16 * 113 - 115], siblings: vec![] },
        ];
        exercise(&raw, &coins, &openings, None);
        let mut one = openings;
        let f = WrapBaseFoldLayout { q_count: 116 };
        one[0].base_fibers.pop();
        assert!(f.unpack(&raw, &one[0]).is_err());
        one[0].base_fibers.truncate(128);
        one[1].ext_fibers.truncate(15);
        exercise(&[u64::MAX], &coins, &one, None);
    }

    fn exercise(raw: &[u64], coins: &[(BinExt, BinExt)], openings: &[TreeOpening], coeffs: Option<&[BinExt]>) {
        let params = BinPcsParams::new_with_schedule(29, 3, vec![7, 4], 12, BinTarget::Classical128, 20).unwrap();
        let qn = raw.len();
        let stride = qn.next_power_of_two();
        let log_q = stride.trailing_zeros() as usize;
        let subs = Subspaces::coset(26, 26);
        let g = super::super::subspace_g0_invs(26, 26);
        let f = WrapBaseFoldLayout { q_count: qn };
        let (pos, fibers) = f.unpack(raw, &openings[0]).unwrap();
        let mut unique = pos.clone();
        unique.sort_unstable();
        unique.dedup();
        let native = OpenedFibers::rebuild_openings(&params, openings, unique, coins, &subs).unwrap();
        let next = &native.stages[1];
        let pos1: Vec<_> = pos.iter().map(|p| p >> 4).collect();
        let mut symbols: Vec<[BinExt; 16]> = pos1
            .iter()
            .map(|p| {
                let start = next.queries.binary_search(p).unwrap() * 16;
                next.fibers[start..start + 16].try_into().unwrap()
            })
            .collect();
        let expected: Vec<_> = pos1.iter().map(|p| native.last_folds[next.queries.binary_search(p).unwrap()].1).collect();
        let (high, values) = if let Some(coeffs) = coeffs {
            use dsig_binfield::pcs::final_codeword;
            let (high, low) = coeffs.split_last().unwrap();
            let full = final_codeword(&params, coeffs, &subs);
            let cw = final_codeword(&params, low, &subs);
            assert_eq!(expected, pos1.iter().map(|&p| full[p]).collect::<Vec<_>>());
            (*high, pos1.iter().map(|&p| cw[p]).collect::<Vec<_>>())
        } else {
            let high = coins[0].1;
            (high, pos1.iter().zip(&expected).map(|(&p, &e)| e ^ high.mul_gf64(subs.point(23, p >> 12))).collect())
        };
        let stage = WrapExtensionFoldLayout { fiber_base: 0, fold_base: 2 * qn, chal_lane: 4 * qn, q_count: qn };
        let log_k = if qn == 1 { 8 } else { 14 };
        let log_n = log_q.max(1);
        let layout = Layout::new(&[
            ("fold", 17 + log_q),
            ("keccak", 15 + log_q),
            ("alg", 9 + log_k),
            ("sw", 12 + log_q),
            ("ind", 6 + log_n),
        ])
        .unwrap();
        let mut words = vec![0; layout.words()];
        let fold = layout.id("fold").unwrap();
        let k = layout.id("keccak").unwrap();
        let sw = layout.id("sw").unwrap();
        let algebra = layout.id("alg").unwrap();
        let ports = WrapFiberPorts {
            algebra,
            alpha_word: stage.end_lane() * 64 + 24,
            beta_word: (stage.end_lane() + 11) * 64,
            output_word: stage.cw_base() * 64 + 56,
            tw6_word: stride * 32,
            leaf_blocks: [2, 3, 4, 5, 6, 7, 0, 1].map(|i| stride * i),
        };
        let mut reg = RowBinExtRegion::new(fold, 5 + log_q, 3);
        let mut kr = StructWordRegion::new(k, 4 + log_q, 5);
        let mut wr = StructWordRegion::new(sw, 1 + log_q, 5);
        let mut link_ranges = vec![];
        let mut link_triples = vec![];
        f.emit_rows(&mut reg, &subs, &g);
        f.emit_links(&ports, fold, &mut wr, &mut kr, &mut link_ranges, &mut link_triples, &subs);
        if qn != 1 {
            assert_eq!(qn, params.queries);
            assert_eq!((reg.rows.len(), reg.row_vars(), f.total_lanes()), (43, 6, 3250));
            assert_eq!(reg.rows.iter().map(|r| r.active_count).sum::<usize>(), 27608);
            assert_eq!((wr.rows.len(), kr.rows.len()), (2, 10));
            assert_eq!((link_ranges.len(), link_triples.len()), (13, 8));
            assert_eq!(link_ranges.iter().map(|r| r.word_pairs.len() * r.count).sum::<usize>(), 9930);
            assert_eq!(link_triples.iter().map(|r| r.word_triples.len() * r.count).sum::<usize>(), 12992);
        }
        let selector = WrapSelector { extension: stage, ports };
        let ind = layout.id("ind").unwrap();
        let mut lookup = BinExtShoutSpec { arena_seg: algebra, ind_seg: ind, log_k, log_n, val_sources: vec![] };
        let mut ext_reg = RowBinExtRegion::new(algebra, log_k - 3, 3);
        ext_reg.packed_gf64_slots = 1 << 7;
        stage.emit_rows(&mut ext_reg, &subs, &g);
        selector.emit(&mut wr, &mut link_ranges, &mut lookup, &subs);
        if qn != 1 {
            assert_eq!((ext_reg.rows.len(), stage.end_lane()), (41, 814));
            assert_eq!((wr.rows.len(), link_ranges.len()), (18, 16));
            assert_eq!(link_ranges.iter().map(|r| r.word_pairs.len() * r.count).sum::<usize>(), 10086);
        }
        let spec = UnifiedStepSpec {
            word_regions: vec![kr, wr],
            binext_regions: vec![reg, ext_reg],
            link_ranges,
            link_triples,
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: Some(lookup),
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        spec.validate(&layout).unwrap();
        assert_eq!(spec.link_dims(), (4, log_q.max(3), 5));
        let alphas = core::array::from_fn(|s| coins[s].0);
        let betas = core::array::from_fn(|s| coins[s].1);
        let got = f.fill(&mut words[layout.word_range(fold)], &pos, &fibers, &alphas, &betas, &subs, &g);
        // Pad unused instances with the actual permutation of zero.
        let mut zero = [0; 25];
        keccak_p(&mut zero, 12);
        for state in words[layout.word_range(k)][8 * stride * 32..].chunks_exact_mut(32) {
            state[..25].copy_from_slice(&zero);
        }
        f.fill_leaves(&ports, &mut words[layout.word_range(k)], &pos, &fibers);
        let offset = |seg| layout.word_range(seg).start;
        let ext = |words: &mut [u64], word, value: BinExt| {
            words[offset(algebra) + word..offset(algebra) + word + 5].copy_from_slice(&value.0.map(|x| x.0));
        };
        for (s, &(alpha, beta)) in coins.iter().enumerate() {
            ext(&mut words, ports.alpha_word + s * 64, alpha);
            ext(&mut words, ports.beta_word + s * 8, beta);
        }
        let alpha = core::array::from_fn(|i| coins[i + 7].0);
        let beta = core::array::from_fn(|i| coins[i + 7].1);
        let fill_stage = |words: &mut [u64], symbols: &[[BinExt; 16]]| {
            stage.fill(&mut words[layout.word_range(algebra)], &pos1, symbols, &alpha, &beta, high, &values, &subs, &g)
        };
        assert_eq!(fill_stage(&mut words, &symbols), expected);
        let bs = spec.bshout.as_ref().unwrap();
        // Unused lookup reads claim zero. Route those to a free slot.
        words[layout.word_range(ind)].fill(bs.encode_ind_word(stage.high_loc().0 * 8 + 1));
        selector.fill(raw, &got, sw, &layout, &mut words, bs, &subs);
        for (q, &p) in pos.iter().enumerate() {
            let slot = next.queries.binary_search(&(p >> 4)).unwrap() * 16 + (p & 15);
            assert_eq!(got[q], next.fibers[slot]);
            assert_eq!(words[offset(sw) + 32 * q + crate::circuit_layout::SW_W_POS1], (p >> 4) as u64);
            assert_eq!(words[offset(sw) + ports.tw6_word + 32 * q + 4], subs.twiddle(6, p & !15).0);

            let leaf = hash_leaf_gf64(0, p as u64, &fibers[q]);
            let digest = offset(k) + (8 * stride + ports.leaf_blocks[7] + q) * 32;
            for (i, chunk) in leaf.chunks_exact(8).enumerate() {
                assert_eq!(words[digest + i], u64::from_le_bytes(chunk.try_into().unwrap()));
            }
        }
        let check = |words: &[u64]| spec.check_witness(&Bits { layout: &layout, words }, &[]);
        check(&words).unwrap();
        // Detach the selected symbol without changing the extension
        // fold or any public port. Adding (z,1+z) to a pair is in the
        // kernel of (lo,hi) -> lo + z*(lo+hi).
        let mut detached = words.clone();
        let i = pos[0] & 14;
        let j = pos1[0] * 8 + i / 2;
        let z = alpha[0] ^ BinExt::from_gf64(subs.twiddle(7, j)) ^ beta[0].mul_gf64(subs.point(8, j));
        symbols[0][i] ^= z;
        symbols[0][i + 1] ^= z ^ BinExt::from_gf64(GF2_64(1));
        assert_eq!(fill_stage(&mut detached, &symbols), expected);
        let mut without_lookup = spec.clone();
        without_lookup.bshout = None;
        without_lookup.check_witness(&Bits { layout: &layout, words: &detached }, &[]).unwrap();
        assert_eq!(bs.check_witness(&layout, &detached), Err(0));
        if qn == 1 {
            prove_joint(&layout, spec, words, &selector, detached);
            return;
        }
        // Even a compensating low-word change preserving the final
        // product must fail if the high coordinate is wrong.
        let off = offset(algebra) + stage.cw_base() * 64;
        let mut bad = words.clone();
        bad[off + 16] ^= 1;
        for i in 0..5 {
            bad[off + i] ^= high.0[i].0;
        }
        assert!(check(&bad).is_err());
        // Mutate internal witnesses and the independent inputs to the links.
        let last = offset(k) + ports.leaf_blocks[7] * 32;
        for i in [
            offset(fold) + f.fiber_word(qn - 1, 127),
            offset(fold) + f.tw6_word(0) + 1,
            offset(fold) + 64 * (f.c() + 1) + 6 * 8,
            offset(fold) + 64 * f.out_loc(0).0 + 7 * 8,
            offset(sw) + SW_W_RAW_Q,
            offset(sw) + ports.tw6_word,
            offset(algebra) + ports.beta_word + 6 * 8 + 4,
            offset(algebra) + ports.alpha_word,
            offset(algebra) + ports.output_word,
            offset(sw) + ports.tw6_word + 4,
            offset(sw) + crate::circuit_layout::SW_W_QIDX + 32,
            offset(sw) + crate::circuit_layout::SW_W_POS1,
            offset(algebra) + stage.split_tw_lane(0) * 64 + 60,
            offset(algebra) + stage.chal_lane * 64 + 56,
            offset(algebra) + stage.high_loc().0 * 64,
            offset(algebra) + (stage.high_loc().0 + 1) * 64 + 48,
            offset(algebra) + stage.cw_base() * 64,
            offset(algebra) + stage.cw_base() * 64 + 16,
            offset(ind),
            offset(ind) + qn - 1,
            offset(algebra),
            offset(k) + ports.leaf_blocks[0] * 32 + 17,
            last + 8,
            last + 9,
            last + 10,
            last + 13,
            last + 16,
            last + 24,
        ] {
            words[i] ^= 1;
            assert!(check(&words).is_err(), "accepted change at word {i}");
            words[i] ^= 1;
        }
        if coeffs.is_some() {
            prove_joint(&layout, spec, words, &selector, detached);
        }
    }

    // The small fixture and the full inspector replay use the same
    // proving route. Pin the exposed ports, never the transition itself.
    fn prove_joint(layout: &Layout, mut spec: UnifiedStepSpec, mut words: Vec<u64>, selector: &WrapSelector, detached: Vec<u64>) {
        use crate::unified::UnifiedStepCo;
        use dsig_binfield::BinTranscript;
        use dsig_field::rng::XofRng;
        use dsig_slab::{KeccakCo, SlabProver, SlabVerifier, keccak::Variant};

        let k = layout.id("keccak").unwrap();
        let ports = selector.ports;
        let stage = selector.extension;
        let instances = 8 * stage.q_count.next_power_of_two();
        let keccak = KeccakCo { variant: Variant::TurboShake12, seg: k, instances };
        let digest = layout.word_range(k).start + (instances + ports.leaf_blocks[7]) * 32;
        let alg = layout.word_range(ports.algebra).start;
        let high = alg + stage.high_loc().0 * 64;
        spec.dynamic_positions.extend(high..high + 5);
        for q in 0..stage.q_count {
            let h = digest + q * 32;
            spec.dynamic_positions.extend(h..h + 6);
            let cw = alg + (stage.cw_base() + q) * 64;
            spec.dynamic_positions.extend(cw..cw + 5);
            spec.dynamic_positions
                .push(layout.word_range(layout.id("sw").unwrap()).start + (SW_Q_LANE_BASE + q) * 32 + SW_W_RAW_Q);
        }
        for s in 0..11 {
            for word in [ports.alpha_word + s * 64, ports.beta_word + s * 8] {
                let src = layout.word_range(ports.algebra).start + word;
                spec.dynamic_positions.extend(src..src + 5);
            }
        }
        let public: Vec<_> = spec.dynamic_positions.iter().map(|&i| words[i]).collect();
        let run = |w: Vec<u64>| {
            let mut rng = XofRng::from_seed([0x71; 32]);
            let mut tp = BinTranscript::new(b"wrap-fiber");
            let mut sp = SlabProver::commit(layout.clone(), w, BinTarget::Classical128, b"w", &mut tp).unwrap();
            let kp = sp.run(&keccak, &mut rng, &mut tp).unwrap();
            let prior = sp.take_claims();
            let uni = UnifiedStepCo { spec: &spec, vk_digest: spec.spec_digest(), dynamic_values: &public, prior_claims: &prior };
            let up = sp.run(&uni, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            if stage.q_count > 1 {
                eprintln!(
                    "joint {} queries, {} variables, {} pins, unified {} B, opening {} B",
                    stage.q_count,
                    layout.bit_vars(),
                    public.len(),
                    up.to_bytes().len(),
                    opening.byte_len()
                );
            }
            let mut tv = BinTranscript::new(b"wrap-fiber");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"w", &mut tv).unwrap();
            sv.run(&keccak, &kp, &mut tv).unwrap();
            let prior = sv.take_claims();
            let uni = UnifiedStepCo { prior_claims: &prior, ..uni };
            sv.run(&uni, &up, &mut tv).is_ok() && sv.finish(&opening, &mut tv).is_ok()
        };
        assert!(run(words.clone()));
        assert!(!run(detached));
        if stage.q_count > 1 {
            return;
        }
        // Change beta_6*y in the last round while leaving the public
        // output, query, challenges and leaf state intact.
        let mut bad = words.clone();
        let fold = WrapBaseFoldLayout { q_count: 1 };
        bad[layout.word_range(layout.id("fold").unwrap()).start + (fold.c() + 1) * 64 + 6 * 8] ^= 1;
        assert!(!run(bad));
        // Only Keccak constrains this final capacity word. A forged
        // permutation output must fail even when every link still holds.
        words[digest + 17] ^= 1;
        spec.check_witness(&Bits { layout, words: &words }, &public).unwrap();
        assert!(!run(words));
    }
}
