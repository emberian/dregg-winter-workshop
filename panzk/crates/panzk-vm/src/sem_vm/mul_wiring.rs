//! Transparent integer products. Keep the witness in lane order, including padding.
//! The same public layout determines the prover's and the receiver's copy lists.

use super::{Layout, SegId, SimdWordAndCo, Wiring, WordMulBinding, wire_intmul_slot};

pub(super) fn wire_region(
    wiring: &mut Wiring,
    layout: &Layout,
    region: &SimdWordAndCo<'_>,
    intmul: SegId,
    first_slot: usize,
    muls: &[WordMulBinding],
    stride_short: bool,
) {
    let lanes = region.num_lanes();
    let dst = |slot: usize, k: usize| layout.position(intmul, (4 * slot + k) << 6);
    // Changing lists renumbers the constraints and changes the transcript. Leave
    // short runs byte for byte as before unless a separate registration
    // requests them. A strided record takes six words, a literal pair two.
    // Bound the carry states after stripping the power of two from the step,
    // and stay inside WiringC's 16-bit count of strided records.
    let step = 4 * muls.len();
    if (lanes >= 1024 || (stride_short && lanes >= 4)) && step != 0 && step >> step.trailing_zeros() <= 3
        && wiring.strided_copies.len() + step < 1 << 16
    {
        let src_stride = region.bit_position(layout, 1, 0, 0) - region.bit_position(layout, 0, 0, 0);
        for (i, m) in muls.iter().enumerate() {
            // assemble_in appends the four words of product i at slot
            // first_slot + lane * muls.len() + i, even for a disabled lane.
            for (k, word) in [m.a_word, m.b_word, m.lo_word, m.hi_word].into_iter().enumerate() {
                wiring.equal_strided(
                    region.bit_position(layout, 0, word, 0), src_stride,
                    dst(first_slot + i, k), step << 6, lanes, 64,
                );
            }
        }
    } else {
        let mut slot = first_slot;
        for lane in 0..lanes {
            for m in muls {
                wire_intmul_slot(wiring, |word| region.bit_position(layout, lane, word, 0), |k| dst(slot, k), m);
                slot += 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{BinExt, BinExt192, BinTranscript, CoProver, CoVerifier, WordSystem, XofRng};
    use dsig_binfield::poly::{eq_eval, eq_table};
    use dsig_slab::{Bits, WiringWeight, wiring::cover};
    use std::time::Instant;

    // Independent lane-major reference: use the old slot writer on every lane.
    fn literal(layout: &Layout, region: &SimdWordAndCo<'_>, first: usize, muls: &[WordMulBinding]) -> Wiring {
        let mut w = Wiring::default();
        let seg = layout.id("intmul").unwrap();
        let mut slot = first;
        for lane in 0..region.num_lanes() {
            for m in muls {
                wire_intmul_slot(&mut w, |j| region.bit_position(layout, lane, j, 0),
                    |k| layout.position(seg, (4 * slot + k) << 6), m);
                slot += 1;
            }
        }
        w
    }

    // The old list is lane-major. The new transcript gives each port its own
    // block of 'lanes' records. Evaluate the compiled receiver against the
    // literal copies, permuting only the constraint indices. Split the point
    // into two halves so even the full lending case uses small tables.
    fn compare_weight(layout: &Layout, old: &Wiring, w: &Wiring, lanes: usize) {
        let ports = old.word_copies.len() / lanes;
        let weight = WiringWeight::new(w.receiver_statement(layout).2).unwrap();
        let mut t = BinTranscript::new(b"intmul-wiring");
        let point = t.challenge_exts(weight.mu() + layout.bit_vars());
        let (r, rho) = point.split_at(weight.mu());
        let e = eq_table(&r[6..]);
        let (a, b) = rho[6..].split_at((rho.len() - 6) / 2);
        let (lo, hi) = (eq_table(a), eq_table(b));
        let pos = |i: usize| lo[i % lo.len()] * hi[i / lo.len()];
        let mut sum = BinExt::ZERO;
        for (i, &(p, q)) in old.word_copies.iter().enumerate() {
            sum ^= e[(i % ports) * lanes + i / ports] * (pos(p) + pos(q));
        }
        assert_eq!(weight.at(&point), Some(sum * eq_eval(&r[..6], &rho[..6])));
    }

    // The root record and entry pins follow the strided blocks in challenge
    // order. Use the lending offsets, including the noncontiguous output pins.
    // Their values affect the target, not the weight.
    fn entry() -> Wiring {
        let mut w = Wiring::default();
        let base = 109_040_384;
        let record = [0, 4, 1, 2, 3, 2078, 2077, 2076, 7, 8, 9, 10, 11, 12, 13, 14];
        for (src, dst) in (0..12).chain(24..28).zip(record) {
            w.equal_run((base + src) * 64, (109_035_520 + dst) * 64, 64);
        }
        for j in (0..8).chain([8, 16, 9, 17, 10, 18, 11, 19]).chain(24..28).chain((31..64).step_by(2)) {
            w.fix_word((base + j) * 64, j as u64, 64);
        }
        w
    }

    fn check_suffix(layout: &Layout, w: &Wiring, last_hi: usize) {
        let weight = WiringWeight::new(w.receiver_statement(layout).2).unwrap();
        assert_eq!(weight.mu(), 24);
        // Select bit 63 of the last high product word. Change only the
        // first high coordinate, leaving the lane and bit points fixed.
        let point = |record: usize, word: usize| -> Vec<_> {
            let bits = |n: usize, x: usize| (0..n).map(move |i| BinExt::from_bit((x >> i) & 1usize == 1));
            bits(weight.mu(), record * 64 + 63).chain(bits(layout.bit_vars(), word * 64 + 63)).collect()
        };
        let mut p = point(24 * 8192 - 1, last_hi);
        assert_eq!(weight.at(&p), Some(BinExt::ONE));
        p[6 + 13] = BinExt::ZERO;
        assert_eq!(weight.at(&p), Some(BinExt::ZERO));
        p[6 + 13] = BinTranscript::new(b"independent-port").challenge_ext();
        assert_eq!(weight.at(&p), Some(p[6 + 13]));
        // 37 fixed words occupy a 64-record block, followed by 16 root copies.
        assert_eq!(weight.at(&point(24 * 8192 + 36, 109_040_447)), Some(BinExt::ONE));
        assert_eq!(weight.at(&point(24 * 8192 + 37, 109_040_447)), Some(BinExt::ZERO));
        assert_eq!(weight.at(&point(24 * 8192 + 64 + 15, 109_035_534)), Some(BinExt::ONE));
    }

    // 4,435-step lending room. Only the segment offsets matter here, so no
    // allocation of the 2^33-bit table is necessary.
    #[test]
    fn lending_slots_match_every_copy() {
        let layout = Layout::new(&[("r", 32), ("pad1", 31), ("pad2", 28), ("pad3", 27),
            ("pad4", 26), ("pad5", 25), ("intmul", 24)]).unwrap();
        let seg = layout.id("intmul").unwrap();
        assert_eq!(layout.position(seg, 0), 6_945_767_424);
        let sys = WordSystem::new(4480);
        let region = SimdWordAndCo::bound(&layout, "r", &sys, 13).unwrap();
        let muls = std::array::from_fn::<_, 6, _>(|i| WordMulBinding {
            a_word: if i == 0 { 1462 } else { 686 },
            b_word: if i == 0 { 1463 } else { 901 },
            lo_word: 4458 + 4 * i,
            hi_word: 4459 + 4 * i,
        });
        let mut w = entry();
        let mut old = w.clone();
        let start = Instant::now();
        let products = literal(&layout, &region, 0, &muls);
        let generated = start.elapsed();
        old.word_copies.extend_from_slice(&products.word_copies);
        let start = Instant::now();
        let old_words = old.transparent_shape(&layout);
        let encoded = start.elapsed();
        let start = Instant::now();
        wire_region(&mut w, &layout, &region, seg, 0, &muls, false);
        let compact = start.elapsed();
        let new_words = w.transparent_shape(&layout);
        eprintln!("lending multiplier: literal {generated:?} + shape {encoded:?} ({} words), strided {compact:?} + shape {:?} ({} words)",
            old_words.len(), start.elapsed() - compact, new_words.len());
        assert_eq!(old_words.len() - new_words.len(), 2 * 196_608 - 6 * 24);
        assert_eq!(old.word_copies.len(), 196_624);
        assert_eq!(w.word_copies, old.word_copies[..16]);
        assert_eq!(w.fixed_words, old.fixed_words);
        assert_eq!(w.fixed_words.len(), 37);
        assert_eq!(w.strided_copies.len(), 24);
        assert_eq!(w.touched_blocks(&cover(&layout)), old.touched_blocks(&cover(&layout)));
        check_suffix(&layout, &w, old.word_copies.last().unwrap().1);
        let columns = Wiring { strided_copies: w.strided_copies.clone(), ..Wiring::default() };
        compare_weight(&layout, &products, &columns, region.num_lanes());
        for (i, sc) in w.strided_copies.iter().enumerate() {
            assert_eq!((sc.count, sc.bit_width, sc.src_stride, sc.dst_stride), (8192, 64, 524288, 1536));
            for lane in 0..sc.count {
                let (p, q) = old.word_copies[16 + 24 * lane + i];
                assert_eq!((sc.src_bit + lane * sc.src_stride, sc.dst_bit + lane * sc.dst_stride), (p * 64, q * 64));
            }
        }
    }

    // general_margin_vault, regions 1 and 7. Preserve both literal runs by
    // default. A separate registration can encode the same 192 slots in
    // eight columns. The second region starts where the first ended.
    #[test]
    fn short_products_require_a_separate_registration() {
        let layout = Layout::new(&[("r1", 20), ("r7", 19), ("pad1", 19), ("pad2", 17),
            ("pad3", 16), ("intmul", 16)]).unwrap();
        let seg = layout.id("intmul").unwrap();
        let sys = WordSystem::new(96);
        let (mut old, mut new) = (Wiring::default(), Wiring::default());
        for (name, log, slot, b) in [("r1", 7, 0, 27), ("r7", 6, 128, 30)] {
            let region = SimdWordAndCo::bound(&layout, name, &sys, log).unwrap();
            let muls = [WordMulBinding { a_word: 32, b_word: b, lo_word: 33, hi_word: 34 }];
            wire_region(&mut old, &layout, &region, seg, slot, &muls, false);
            wire_region(&mut new, &layout, &region, seg, slot, &muls, true);
        }
        assert_eq!(old.word_copies.len(), 768);
        assert!(old.strided_copies.is_empty());
        assert_eq!(new.strided_copies.len(), 8);
        assert!(new.word_copies.is_empty());
        for (i, sc) in new.strided_copies.iter().enumerate() {
            let (slot, count, b) = if i < 4 { (0, 128, 27) } else { (128, 64, 30) };
            assert_eq!((sc.count, sc.bit_width), (count, 64));
            for lane in 0..count {
                let src = 128 * (slot + lane) + [32, b, 33, 34][i % 4];
                let dst = 35840 + 4 * (slot + lane) + i % 4;
                assert_eq!(old.word_copies[dst - 35840], (src, dst));
                assert_eq!((sc.src_bit + lane * sc.src_stride, sc.dst_bit + lane * sc.dst_stride), (64 * src, 64 * dst));
            }
        }
        let mut words: Vec<_> = (0..layout.words()).map(|k| k as u64 + 1).collect();
        for &(p, q) in &old.word_copies {
            words[q] = words[p];
        }
        let tx = || BinTranscript::new(b"short-products");
        for (registered, other) in [(&old, &new), (&new, &old)] {
            let co = registered.explicit().over::<BinExt192>();
            let (proof, claims) = co.prove(&Bits { layout: &layout, words: &words },
                &mut XofRng::from_seed([3; 32]), &mut tx()).unwrap();
            assert_eq!(co.verify(&layout, &proof, &mut tx()).unwrap(), claims);
            assert!(other.explicit().over::<BinExt192>().verify(&layout, &proof, &mut tx()).is_err());
        }
    }

    #[test]
    fn unaligned_slot_weights_and_irregular_fallback() {
        let sys = WordSystem::new(13);
        let muls = std::array::from_fn::<_, 5, _>(|i| WordMulBinding {
            a_word: 1, b_word: 2, lo_word: 3 + 2 * i, hi_word: 4 + 2 * i,
        });
        for (log, count, strided) in [(0, 3, false), (9, 3, false), (10, 5, false), (10, 3, true), (10, 2, true)] {
            let layout = Layout::new(&[("r", sys.simd_segment_vars(log)), ("intmul", 21)]).unwrap();
            let region = SimdWordAndCo::bound(&layout, "r", &sys, log).unwrap();
            let mut w = Wiring::default();
            // One preceding slot: the destination start is not stride aligned.
            wire_region(&mut w, &layout, &region, layout.id("intmul").unwrap(), 1, &muls[..count], false);
            let old = literal(&layout, &region, 1, &muls[..count]);
            if !strided {
                assert_eq!(w, old);
                continue;
            }
            let ports = count * 4;
            assert_eq!(w.strided_copies.len(), ports);
            assert!(w.word_copies.is_empty());
            let mut words: Vec<_> = (0..layout.words()).map(|k| k as u64 + 1).collect();
            for &(p, q) in &old.word_copies {
                words[q] = words[p];
            }
            let holds = |data: &[u64]| w.holds(&Bits { layout: &layout, words: data });
            assert!(holds(&words));
            for &(p, q) in [old.word_copies.first().unwrap(), old.word_copies.last().unwrap()] {
                for (word, bit) in [(p, 0), (q, 63)] {
                    words[word] ^= 1 << bit;
                    assert!(!holds(&words));
                    words[word] ^= 1 << bit;
                }
            }

            compare_weight(&layout, &old, &w, region.num_lanes());

            // The transparent guest uses the 192-bit field and explicit header.
            let co = w.explicit().over::<BinExt192>();
            let tx = || BinTranscript::new(b"intmul-guest");
            let (proof, claims) = co.prove(&Bits { layout: &layout, words: &words },
                &mut XofRng::from_seed([9; 32]), &mut tx()).unwrap();
            assert_eq!(co.verify(&layout, &proof, &mut tx()).unwrap(), claims);
            w.strided_copies[0].dst_bit += 64;
            assert!(w.explicit().over::<BinExt192>().verify(&layout, &proof, &mut tx()).is_err());
        }
    }
}
