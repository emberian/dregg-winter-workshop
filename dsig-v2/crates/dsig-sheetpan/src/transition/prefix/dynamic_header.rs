//! Record the compact Slab statement without embedding any candidate
//! child digest in the circuit. The counter chooses a seven-word digest,
//! at the word its gate gives for the child's slot.
//! Its last word shares an absorb cell with the first 48 bits of pin zero.
#[cfg(test)]
use super::cycle_key;
use super::standard_unified as uni;
use crate::structured::{LinkRangeRule, StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::transcript_tape::TranscriptRecorder;
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::ShiftOp};

const TAG: u64 = u64::from_le_bytes(*b"SFP1\0\0\0\0");

/// Variables of the narrowest header segment of a child whose statement
/// has `pins` words: the packed statement with its tag and digest, the
/// root, the digest tail and the raw pins (`record`, which takes any
/// segment that holds them).
pub(super) fn vars(pins: usize) -> usize {
    6 + (2 * pins + 15).next_power_of_two().ilog2() as usize
}

pub(super) fn counter(layout: &Layout) -> Result<SegId, String> {
    layout
        .id("counter")
        .filter(|&id| matches!(layout.segment(id).vars, 12..=14))
        .ok_or_else(|| "missing cycle key selector".into())
}

/// The caller absorbs the byte length first and the six-word root last.
/// The raw pin row mirrors the compact positions later filled by the
/// unified recorder. No pin or digest value selects a row or a source.
#[allow(clippy::too_many_arguments)]
pub(super) fn record(
    layout: &Layout,
    h: SegId,
    main: SegId,
    chosen: usize,
    packed: &[u64],
    pins: &[u64],
    rec: &mut TranscriptRecorder,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let selected = counter(layout)?;
    if words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|s| s.vars != uni::SEGMENT_VARS)
        || layout.segments().get(h.0).is_none()
        || pins.is_empty()
        || packed.len() != pins.len() + 8
    {
        return Err("cycle header shape".into());
    }
    // [tag | digest+pinned words | root | 16-bit digest tail | raw pins]
    let raw = packed.len() + 6 + 1;
    let row = &mut words[layout.word_range(h)];
    if raw + pins.len() > row.len() {
        return Err("cycle header capacity".into());
    }
    row[..packed.len()].copy_from_slice(packed);
    row[raw - 1] = packed[7] & 0xffff;
    row[raw..raw + pins.len()].copy_from_slice(pins);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: selected,
        src_word_base: chosen,
        src_stride_log: 0,
        dst_seg: h,
        dst_word_base: 0,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..6).map(|j| (j, j + 1)).chain([(6, raw - 1)]).collect(),
    });
    for start in (0..pins.len()).step_by(250) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: main,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: h,
            dst_word_base: raw,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (start..(start + 250).min(pins.len()))
                .map(|i| (uni::compact_pin_word(i), i))
                .collect(),
        });
    }
    let mut reg = StructWordRegion::new(h, layout.segment(h).vars - 6, 0);
    let delta = raw as i32 - 7;
    let tail = T::shifted(0, ShiftOp::Id, delta - 1);
    let lo = T::shifted(0, ShiftOp::Sll(16), delta);
    let hi = T::shifted(0, ShiftOp::Srl(48), delta - 1);
    reg.push_xor(0, 1, W::same(0).with_const(TAG));
    reg.push_xor(7, 1, W::same(0).with_term(lo).with_term(tail));
    if pins.len() > 1 {
        reg.push_xor(8, pins.len() - 1, W::same(0).with_term(lo).with_term(hi));
    }
    reg.push_xor(7 + pins.len(), 1, W::same(0).with_term(hi));
    spec.word_regions.push(reg);
    rec.absorb_witness_words(h, 0, packed);
    Ok(())
}

#[test]
fn cycle_header_preserves_native_bytes_and_shape() {
    use crate::transition::{prefix::tape, wrap::opening::empty};
    use dsig_binfield::{BinTranscript, wire::Writer};
    use dsig_slab::Bits;

    let layout = Layout::new(&[
        ("main", uni::SEGMENT_VARS),
        ("counter", cycle_key::counter_vars(None)),
        ("header", 20),
        ("tree", 20),
    ])
    .unwrap();
    let h = layout.id("header").unwrap();
    let main = layout.id("main").unwrap();
    let counter = counter(&layout).unwrap();
    let start = layout.word_range(h).start;
    let mut rng = BinTranscript::new(b"cycle/header/sample");
    let base = std::array::from_fn(|i| i as u8);
    for n in [1, 5, 6, 250, 251, 2302] {
        let pins: Vec<_> = (0..n).map(|_| rng.draw_word()).collect();
        let mut registered = None;
        for old in [0, 1, 12] {
            let step = std::array::from_fn(|_| rng.draw_word() as u8);
            let digest = if old == 0 { base } else { step };
            let mut writer = Writer::new();
            writer.tag(b"SFP1");
            writer.part(&digest);
            for &v in &pins {
                writer.word(v);
            }
            let bytes = writer.finish();
            let packed: Vec<_> = bytes
                .chunks(8)
                .map(|c| {
                    let mut word = [0; 8];
                    word[..c.len()].copy_from_slice(c);
                    u64::from_le_bytes(word)
                })
                .collect();
            let mut words = vec![0; layout.words()];
            let mut spec = empty();
            let gate = cycle_key::Gate::Chain;
            cycle_key::build(
                &layout,
                counter,
                gate,
                &base,
                &step,
                &[0; 50],
                &[0; 50],
                &[(u64::from(old != 0), [old, 0, 0, 0, 0])],
                &mut words,
                &mut spec,
            )
            .unwrap();
            for (i, &pin) in pins.iter().enumerate() {
                words[layout.word_range(main).start + uni::compact_pin_word(i)] = pin;
            }
            let mut native = BinTranscript::new(b"cycle/header");
            native.absorb_header(b"statement", &bytes);
            native.align();
            let mut rec = TranscriptRecorder::new(b"cycle/header");
            rec.absorb_const_count(bytes.len());
            record(
                &layout,
                h,
                main,
                gate.slots()[0].selected,
                &packed,
                &pins,
                &mut rec,
                &mut words,
                &mut spec,
            )
            .unwrap();
            let state = tape::compile_into(
                &layout,
                layout.id("tree").unwrap(),
                rec,
                &[],
                &mut words,
                &mut spec,
            )
            .unwrap()
            .state;
            assert_eq!(&state, native.state());
            assert!(spec.dynamic_positions.is_empty());
            spec.validate(&layout).unwrap();
            let key = spec.spec_digest();
            assert_eq!(*registered.get_or_insert(key), key);
            let check = |w: &[u64]| {
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words: w,
                    },
                    &[],
                )
            };
            check(&words).unwrap();
            for i in [0, 1, 6, 7, 8, n + 7, packed.len() + 6, packed.len() + 7] {
                for bit in [0, 15, 16, 63] {
                    words[start + i] ^= 1 << bit;
                    assert!(check(&words).is_err(), "unbound header word {i} bit {bit}");
                    words[start + i] ^= 1 << bit;
                }
            }
        }
    }
}
