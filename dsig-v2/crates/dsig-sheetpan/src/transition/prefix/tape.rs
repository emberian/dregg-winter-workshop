//! Compile a key's recorded transcript, from a zero-origin duplex, into
//! its Keccak segment and the transcript and squeeze checks.
//!
//! The enclosing key fixes the domain, schedule and public constants. Put
//! all proof-dependent data in witness spans and bind those sources to
//! the corresponding checks. The caller runs TurboShake12 KeccakCo on this
//! segment and folds its claims into UnifiedStepCo.

use crate::structured::LinkRangeRule;
use crate::transcript_tape::{
    BLOCK_WORDS, RATE_WORDS, RecordedTranscript, SqueezeCheckSpec, SqueezeDstSpan, TranscriptCheckSpec,
    TranscriptRecorder,
};
use crate::unified::UnifiedStepSpec;
#[cfg(test)]
use dsig_field::keccak::State;
use dsig_field::keccak::keccak_p12;
use dsig_slab::{Layout, SegId};
use std::collections::BTreeMap;

/// The permutation calls of a compiled tape. The tape's own tests also
/// read where its final state is and how many words it squeezed.
#[derive(Clone, Debug)]
pub struct Ports {
    pub calls: usize,
    #[cfg(test)]
    pub seg: SegId,
    /// Segment-relative first word of the final aligned state.
    #[cfg(test)]
    pub state_word: usize,
    /// Witness assignment, never a substitute for linking the state.
    #[cfg(test)]
    pub state: State,
    #[cfg(test)]
    pub squeezed_words: usize,
}

#[cfg(test)]
impl Ports {
    /// Link the final state, including the last rate word and the eight
    /// capacity words, to `dst_seg` at `dst_word_base`.
    pub fn link_state(&self, spec: &mut UnifiedStepSpec, dst_seg: SegId, dst_word_base: usize) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: self.seg,
            src_word_base: self.state_word,
            src_stride_log: 0,
            dst_seg,
            dst_word_base,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..25).map(|i| (i, i)).collect(),
        });
    }
}

/// Align at the PCS boundary, absorbing any still-pending partial block.
pub fn compile_into(
    layout: &Layout,
    keccak: SegId,
    mut rec: TranscriptRecorder,
    dst: &[SqueezeDstSpan],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Ports, String> {
    rec.align();
    compile_recorded(layout, keccak, rec.finish(), dst, words, spec)
}

/// Compile a completed, aligned recording. The recorder's inputs and
/// outputs supply only the permutation witness. Its message schedule
/// enters the key via TranscriptCheckSpec. Independent polynomial checks
/// cover the full rate and all used squeeze words. If the suffix already
/// occupies the squeeze argument, use exact copies for prefix draws.
///
/// Only the dedicated Keccak segment is written, including zero-input
/// permutations for unused instances. Absorb sources and squeeze targets
/// are supplied by the surrounding gadgets.
pub fn compile_recorded(
    layout: &Layout,
    keccak: SegId,
    rec: RecordedTranscript,
    dst: &[SqueezeDstSpan],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Ports, String> {
    let calls = rec.call_inputs.len();
    if words.len() != layout.words()
        || spec.transcript.is_some()
        || layout.segments().get(keccak.0).is_none_or(|s| s.vars < 13)
        || spec.squeeze.as_ref().is_some_and(|s| s.keccak_seg == keccak)
    {
        return Err("invalid or occupied prefix transcript segment".into());
    }
    let range = layout.word_range(keccak);
    let output = range.len() / 2;
    if calls == 0
        || calls > output / 32
        || rec.call_outputs.len() != calls
        || rec.call_k_words.len() != calls
        || rec.call_used_words.len() != calls
        || rec.call_k_words.iter().any(|&k| k > BLOCK_WORDS)
        || rec.call_used_words.iter().any(|&u| u > RATE_WORDS)
    {
        return Err(format!("invalid prefix transcript schedule ({calls} calls, {} instances)", output / 32));
    }
    // Check the schedule before coalescing, particularly mixed runs
    // crossing a block boundary. Padded positions have no source.
    let mut seen = vec![false; BLOCK_WORDS * calls];
    let mut mark = |base: usize, n: usize| -> Result<(), String> {
        let end = base.checked_add(n).ok_or("prefix span overflow")?;
        let slice = seen.get_mut(base..end).ok_or("prefix span beyond tape")?;
        if slice.iter().any(|&x| x) {
            return Err("overlapping prefix absorb spans".into());
        }
        slice.fill(true);
        Ok(())
    };
    for (base, run) in &rec.const_runs {
        mark(*base, run.len())?;
    }
    for span in &rec.witness_spans {
        if span.seg == keccak || !span.validate(layout) {
            return Err("invalid prefix absorb source".into());
        }
        for j in 0..span.count {
            mark(span.stream_word_offset + j * span.stream_word_stride, span.words_per_lane())?;
        }
    }
    for (block, &n) in seen.chunks_exact(BLOCK_WORDS).zip(&rec.call_k_words) {
        if !block[..n].iter().all(|&x| x) || block[n..].iter().any(|&x| x) {
            return Err("prefix absorb spans do not match duplex blocks".into());
        }
    }
    let transcript = TranscriptCheckSpec {
        keccak_seg: keccak,
        t_calls: calls,
        pad_runs: TranscriptCheckSpec::coalesce_pad_runs(&rec.call_k_words),
        const_runs: rec.const_runs,
        const_words_table: None,
        witness_spans: TranscriptCheckSpec::coalesce_spans(&rec.witness_spans),
        restarts: rec.restarts,
    };
    let mut squeeze = SqueezeCheckSpec {
        keccak_seg: keccak,
        call_runs: SqueezeCheckSpec::coalesce_call_used(&rec.call_used_words),
        dst_spans: dst.to_vec(),
    };
    if !transcript.validate(layout) || !squeeze.validate(layout) || dst.iter().any(|d| d.seg == keccak || d.count == 0)
    {
        return Err("invalid prefix witness or incomplete squeeze coverage".into());
    }
    #[cfg(test)]
    let squeezed_words = squeeze.total_squeezed_words();
    squeeze.dst_spans = SqueezeCheckSpec::coalesce_dst_spans(dst);

    // KeccakCo proves bits 1600..2048 of each boundary are zero. Use
    // the first such word as the zero origin for the capacity words of
    // every call that starts a duplex, and chain the calls between them.
    let starts: Vec<usize> = std::iter::once(0)
        .chain(transcript.restarts.iter().copied())
        .collect();
    for &p in &starts {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: keccak,
            src_word_base: 25,
            src_stride_log: 0,
            dst_seg: keccak,
            dst_word_base: 32 * p,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (RATE_WORDS..25).map(|i| (0, i)).collect(),
        });
    }
    for (i, &p) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(calls);
        if end > p + 1 {
            spec.link_ranges.push(LinkRangeRule {
                src_seg: keccak,
                src_word_base: output + 32 * p,
                src_stride_log: 5,
                dst_seg: keccak,
                dst_word_base: 32 * (p + 1),
                dst_stride_log: 5,
                count: end - p - 1,
                word_pairs: (RATE_WORDS..25).map(|i| (i, i)).collect(),
            });
        }
    }
    spec.transcript = Some(transcript);
    if spec.squeeze.is_some() {
        // The nonzero-origin suffix can keep its own squeeze argument.
        // Materialize the same stream permutation, including draws that
        // straddle two rate blocks, as static link rules.
        let src: Vec<usize> = rec
            .call_used_words
            .iter()
            .enumerate()
            .flat_map(|(p, &n)| (0..n).map(move |w| output + 32 * p + w))
            .collect();
        let mut by_seg = BTreeMap::<usize, Vec<(usize, usize)>>::new();
        for sp in &squeeze.dst_spans {
            let pairs = by_seg.entry(sp.seg.0).or_default();
            for j in 0..sp.count {
                let off = sp.sqz_word_offset + j * sp.sqz_word_stride;
                let base = sp.base_word + j * sp.stride_words;
                pairs.extend((0..sp.elem_words).map(|w| (src[off + w], base + w)));
            }
        }
        for (seg, pairs) in by_seg {
            for chunk in pairs.chunks(32) {
                spec.link_ranges.push(LinkRangeRule {
                    src_seg: keccak,
                    src_word_base: 0,
                    src_stride_log: 0,
                    dst_seg: SegId(seg),
                    dst_word_base: 0,
                    dst_stride_log: 0,
                    count: 1,
                    word_pairs: chunk.to_vec(),
                });
            }
        }
    } else {
        spec.squeeze = Some(squeeze);
    }
    let (inputs, outputs) = words[range].split_at_mut(output);
    inputs.fill(0);
    outputs.fill(0);
    let mut empty = [0u64; 25];
    keccak_p12(&mut empty);
    for (row, state) in inputs.chunks_exact_mut(32).zip(&rec.call_inputs) {
        row[..25].copy_from_slice(state);
    }
    for (p, row) in outputs.chunks_exact_mut(32).enumerate() {
        row[..25].copy_from_slice(rec.call_outputs.get(p).unwrap_or(&empty));
    }
    Ok(Ports {
        calls,
        #[cfg(test)]
        seg: keccak,
        #[cfg(test)]
        state_word: output + 32 * (calls - 1),
        #[cfg(test)]
        state: rec.call_outputs[calls - 1],
        #[cfg(test)]
        squeezed_words,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BinExt, BinTarget, BinTranscript, GF2_64};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, KeccakCo, SlabProver, SlabVerifier, keccak::Variant};

    fn empty_spec() -> UnifiedStepSpec {
        UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        }
    }

    const DOMAIN: &[u8] = b"dsig-sheetpan/wrap-input/v1";

    #[test]
    fn reject_missing_overlapping_and_excess_draws() {
        let layout = Layout::new(&[("k", 14), ("w", 13)]).unwrap();
        let mut words = vec![0; layout.words()];
        let mut run = |dst: &[SqueezeDstSpan]| {
            let mut rec = TranscriptRecorder::new(DOMAIN);
            rec.challenge_ext();
            compile_into(&layout, layout.id("k").unwrap(), rec, dst, &mut words, &mut empty_spec())
        };
        let d = SqueezeDstSpan {
            sqz_word_offset: 0,
            sqz_word_stride: 0,
            seg: layout.id("w").unwrap(),
            base_word: 4,
            stride_words: 0,
            count: 1,
            elem_words: 5,
        };
        assert!(run(&[]).is_err());
        assert!(run(&[d, d]).is_err());
        assert!(run(&[SqueezeDstSpan { elem_words: 6, ..d }]).is_err());
        assert!(run(&[d]).is_ok());
    }

    #[test]
    fn mixed_prefix_proves_from_domain_to_aligned_boundary() {
        for occupied in [false, true] {
            let layout = Layout::new(&[("k", 16), ("data", 15), ("suffix", 13)]).unwrap();
            let mut words = vec![0; layout.words()];
            let seg = layout.id("data").unwrap();
            let k = layout.id("k").unwrap();
            let suffix = layout.id("suffix").unwrap();
            let data = layout.word_range(seg);
            let mut spec = empty_spec();
            let mut real = BinTranscript::new(DOMAIN);
            let mut rec = TranscriptRecorder::new(DOMAIN);
            let raw: [u64; 18] = core::array::from_fn(|i| 100 + i as u64);
            let ext: [BinExt; 3] =
                core::array::from_fn(|i| BinExt(core::array::from_fn(|j| GF2_64((10 * i + j + 11) as u64))));
            let dw = &mut words[data.clone()];
            dw[..raw.len()].copy_from_slice(&raw);
            real.absorb_words(b"raw", &raw);
            rec.absorb_witness_words(seg, 0, &raw);
            real.absorb_count(b"length", 3);
            rec.absorb_const_count(3);
            for (i, e) in ext.iter().enumerate() {
                dw[24 + 8 * i..29 + 8 * i].copy_from_slice(&e.0.map(|x| x.0));
            }
            rec.absorb_witness_exts(seg, 24, &ext);
            real.absorb_ext(b"message", &ext);
            let mut dst = vec![SqueezeDstSpan {
                sqz_word_offset: 0,
                sqz_word_stride: 5,
                seg,
                base_word: 64,
                stride_words: 8,
                count: 6,
                elem_words: 5,
            }];
            for i in 0..6 {
                let r = rec.challenge_ext().0;
                assert_eq!(r, real.challenge_ext());
                dw[64 + 8 * i..69 + 8 * i].copy_from_slice(&r.0.map(|x| x.0));
            }
            rec.absorb_const_words(&[7; 16]);
            real.absorb_words(b"full", &[7; 16]);
            for i in 0..19 {
                dst.push(SqueezeDstSpan {
                    sqz_word_offset: rec.squeezed_words(),
                    sqz_word_stride: 0,
                    seg,
                    base_word: 128 + i,
                    stride_words: 0,
                    count: 1,
                    elem_words: 1,
                });
                dw[128 + i] = rec.draw_word().0;
                assert_eq!(dw[128 + i], real.draw_word());
            }
            // A partial block must change the exported state at align().
            rec.absorb_witness_words(seg, 11, &raw[11..]);
            real.absorb_words(b"closing", &raw[11..]);
            real.align();
            let mut permutations = vec![KeccakCo { variant: Variant::TurboShake12, seg: k, instances: 16 }];
            if occupied {
                // A separate permutation's squeeze constraint remains live.
                let mut zero = [0; 25];
                keccak_p12(&mut zero);
                dw[150] = zero[0];
                let out = layout.word_range(suffix).start + 64;
                for base in [out, out + 32] {
                    words[base..base + 25].copy_from_slice(&zero);
                }
                permutations.push(KeccakCo { variant: Variant::TurboShake12, seg: suffix, instances: 2 });
                spec.squeeze = Some(SqueezeCheckSpec {
                    keccak_seg: suffix,
                    call_runs: SqueezeCheckSpec::coalesce_call_used(&[1]),
                    dst_spans: vec![SqueezeDstSpan {
                        sqz_word_offset: 0,
                        sqz_word_stride: 0,
                        seg,
                        base_word: 150,
                        stride_words: 0,
                        count: 1,
                        elem_words: 1,
                    }],
                });
            }
            rec.align();
            let recorded = rec.finish();
            let draws = recorded.call_used_words.clone();
            let ports = compile_recorded(&layout, k, recorded, &dst, &mut words, &mut spec).unwrap();
            assert_eq!(&ports.state, real.state());
            assert_eq!(ports.squeezed_words, 49);
            assert_eq!(spec.squeeze.as_ref().unwrap().keccak_seg, if occupied { suffix } else { k });
            let boundary = data.start + 160;
            words[boundary..boundary + 25].copy_from_slice(real.state());
            ports.link_state(&mut spec, seg, 160);
            spec.dynamic_positions.extend(boundary..boundary + 25);
            spec.validate(&layout).unwrap();
            spec.check_witness(&Bits { layout: &layout, words: &words }, real.state()).unwrap();

            // Prove complete candidates. None of the negative runs uses
            // a local witness check or the native verifier as its verdict.
            let run = |table: Vec<u64>| proves(&layout, &spec, &permutations, table, boundary);
            assert!(run(words.clone()));
            let base = layout.word_range(k).start;
            for i in [
                data.start + 2,
                data.start + 35,
                data.start + 90,
                data.start + 146,
                base + ports.state_word + 16,
                boundary + 24,
            ] {
                let mut bad = words.clone();
                bad[i] ^= 1;
                assert!(!run(bad), "accepted a change at {i}, occupied={occupied}");
            }
            // Supply fresh valid Keccak permutations, all
            // downstream draws and a new aligned state. Isolate a wrong
            // constant, initial capacity, mid-chain capacity and top pad.
            for (first, w) in [(0, 0), (0, 17), (1, 24), (ports.calls - 1, 16)] {
                let mut delta = [0; 25];
                delta[w] = 1;
                let bad = rederive(&layout, k, &words, &ports, first, delta, &draws, &dst, seg, boundary);
                assert!(!run(bad), "accepted a rederived prefix at call {first} word {w}");
            }
        }
    }

    // Let the candidate name its own final state. Rejection must follow
    // from the equations, even for a new claim.
    fn proves(layout: &Layout, spec: &UnifiedStepSpec, permutations: &[KeccakCo], table: Vec<u64>, boundary: usize) -> bool {
        let claim = table[boundary..boundary + 25].to_vec();
        let mut rng = XofRng::from_seed([42; 32]);
        let mut tp = BinTranscript::new(b"prefix-test");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"t", &mut tp).unwrap();
        let proofs: Vec<_> = permutations.iter().map(|k| sp.run(k, &mut rng, &mut tp).unwrap()).collect();
        let prior = sp.take_claims();
        let uni = UnifiedStepCo {
            spec,
            vk_digest: spec.spec_digest(),
            dynamic_values: &claim,
            prior_claims: &prior,
            bound: false,
        };
        let proof = sp.run(&uni, &mut rng, &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"prefix-test");
        let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"t", &mut tv).unwrap();
        for (k, p) in permutations.iter().zip(&proofs) {
            sv.run(k, p, &mut tv).unwrap();
        }
        let prior = sv.take_claims();
        let v = UnifiedStepCo { prior_claims: &prior, ..uni };
        sv.run(&v, &proof, &mut tv).is_ok() && sv.finish(&op, &mut tv).is_ok()
    }

    // XOR `delta` into the input of call `first`, then supply valid
    // permutations from there on, each next input changed by the change
    // of the output before it, and every downstream draw and the final
    // state copied from the new outputs.
    #[allow(clippy::too_many_arguments)]
    fn rederive(
        layout: &Layout,
        k: SegId,
        words: &[u64],
        ports: &Ports,
        first: usize,
        mut delta: [u64; 25],
        draws: &[usize],
        dst: &[SqueezeDstSpan],
        data: SegId,
        boundary: usize,
    ) -> Vec<u64> {
        let mut bad = words.to_vec();
        let base = layout.word_range(k).start;
        let out = base + layout.word_range(k).len() / 2;
        for p in first..ports.calls {
            let mut state = [0; 25];
            for i in 0..25 {
                bad[base + p * 32 + i] ^= delta[i];
                state[i] = bad[base + p * 32 + i];
            }
            keccak_p12(&mut state);
            for i in 0..25 {
                delta[i] = words[out + 32 * p + i] ^ state[i];
                bad[out + 32 * p + i] = state[i];
            }
        }
        let stream: Vec<_> = draws
            .iter()
            .enumerate()
            .flat_map(|(p, &n)| bad[out + p * 32..out + p * 32 + n].iter().copied())
            .collect();
        let start = layout.word_range(data).start;
        for span in dst {
            for j in 0..span.count {
                let a = span.sqz_word_offset + j * span.sqz_word_stride;
                let b = start + span.base_word + j * span.stride_words;
                bad[b..b + span.elem_words].copy_from_slice(&stream[a..a + span.elem_words]);
            }
        }
        bad.copy_within(base + ports.state_word..base + ports.state_word + 25, boundary);
        bad
    }

    #[test]
    fn two_duplexes_share_one_tape() {
        const OTHER: &[u8] = b"dsig-sheetpan/second-duplex/v1";
        let layout = Layout::new(&[("k", 16), ("data", 15)]).unwrap();
        let mut words = vec![0; layout.words()];
        let seg = layout.id("data").unwrap();
        let k = layout.id("k").unwrap();
        let data = layout.word_range(seg);
        let mut spec = empty_spec();
        let mut rec = TranscriptRecorder::new(DOMAIN);
        let mut reals = [BinTranscript::new(DOMAIN), BinTranscript::new(OTHER)];
        let mut dst = vec![];
        for (s, real) in reals.iter_mut().enumerate() {
            if s == 1 {
                rec.restart(OTHER);
            }
            let raw: [u64; 20] = core::array::from_fn(|i| (100 * s + i + 1) as u64);
            let at = 32 * s;
            words[data.start + at..data.start + at + raw.len()].copy_from_slice(&raw);
            real.absorb_words(b"raw", &raw);
            rec.absorb_witness_words(seg, at, &raw);
            for i in 0..3 {
                let w = 64 + 32 * s + 8 * i;
                dst.push(SqueezeDstSpan {
                    sqz_word_offset: rec.squeezed_words(),
                    sqz_word_stride: 0,
                    seg,
                    base_word: w,
                    stride_words: 0,
                    count: 1,
                    elem_words: 5,
                });
                let r = rec.challenge_ext().0;
                assert_eq!(r, real.challenge_ext());
                words[data.start + w..data.start + w + 5].copy_from_slice(&r.0.map(|x| x.0));
            }
        }
        rec.align();
        reals[1].align();
        let recorded = rec.finish();
        let [restart] = recorded.restarts[..] else {
            panic!("one restart expected");
        };
        let draws = recorded.call_used_words.clone();
        let ports = compile_recorded(&layout, k, recorded, &dst, &mut words, &mut spec).unwrap();
        assert_eq!(spec.transcript.as_ref().unwrap().restarts, [restart]);
        assert_eq!(&ports.state, reals[1].state());
        let boundary = data.start + 160;
        words[boundary..boundary + 25].copy_from_slice(reals[1].state());
        ports.link_state(&mut spec, seg, 160);
        spec.dynamic_positions.extend(boundary..boundary + 25);
        spec.validate(&layout).unwrap();
        spec.check_witness(&Bits { layout: &layout, words: &words }, reals[1].state()).unwrap();
        let permutations = [KeccakCo { variant: Variant::TurboShake12, seg: k, instances: 16 }];
        let run = |table: Vec<u64>| proves(&layout, &spec, &permutations, table, boundary);
        assert!(run(words.clone()));
        // The second duplex continuing the first, with its own message,
        // and a second duplex from a nonzero capacity, each carried
        // through every later permutation, draw and the final state.
        let out = layout.word_range(k).start + layout.word_range(k).len() / 2 + 32 * (restart - 1);
        let mut capacity = [0; 25];
        capacity[17] = 1;
        for delta in [words[out..out + 25].try_into().unwrap(), capacity] {
            let bad = rederive(&layout, k, &words, &ports, restart, delta, &draws, &dst, seg, boundary);
            assert!(!run(bad));
        }
    }
}
