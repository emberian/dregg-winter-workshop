//! Public four-payment transition inside the compact recursive step.
use super::{cycle_key as ck, cycle_work as work, standard_unified as uni};
use crate::structured::{LinkRangeRule, StructWordLin as W, StructWordRegion};
use crate::transition::HashPort;
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::keccak_p12;
use dsig_slab::{Layout, SegId};

pub(super) const WORDS: usize = 15;
const HASH_INSTANCE: usize = 3000;
const ROOT_INSTANCE: usize = HASH_INSTANCE - 2;
const TIP_INSTANCE: usize = HASH_INSTANCE - 1;
const INSTANCES: usize = 8192;
const DIGEST_WORD: usize = work::OPS_WORD + 8;

#[derive(Clone, Copy)]
pub(super) struct Anchor {
    pub initial: work::State,
    pub history: [u64; 4],
    pub tip_pin: usize,
}

fn tree(layout: &Layout, spec: &UnifiedStepSpec) -> Result<SegId, String> {
    let tree = layout.id("tree").ok_or("missing payment tree")?;
    if layout.word_range(tree).len() != 2 * INSTANCES * 32
        || spec
            .transcript
            .as_ref()
            .is_some_and(|t| t.keccak_seg != tree || t.t_calls > ROOT_INSTANCE)
    {
        return Err("payment tree width or reserved row collision".into());
    }
    Ok(tree)
}

// The common KeccakCo covers all 8192 rows, including these three
// assignments between the duplex and Merkle ranges. Keep the two
// domain paddings distinct: hash64 has a 136-byte rate.
fn fill(row: &mut [u64], instance: usize, mut state: [u64; 25]) -> [u64; 4] {
    let input = instance * 32;
    let output = (INSTANCES + instance) * 32;
    row[input..input + 25].copy_from_slice(&state);
    row[input + 25..input + 32].fill(0);
    keccak_p12(&mut state);
    row[output..output + 25].copy_from_slice(&state);
    row[output + 25..output + 32].fill(0);
    state[..4].try_into().unwrap()
}

/// Hash the preceding digest, current count, ordered operations and new balances.
pub fn payment_digest(old: [u64; 4], ops: work::Ops, next: work::State, count: u32) -> [u64; 4] {
    let mut state = continuation(old, ops, next, count);
    keccak_p12(&mut state);
    state[..4].try_into().unwrap()
}

/// The wide counter is bound separately, so the one-block history hash
/// carries the ordered operations and resulting balances without it.
pub fn payment_digest_wide(old: [u64; 4], ops: work::Ops, next: work::State) -> [u64; 4] {
    let mut state = continuation_wide(old, ops, next);
    keccak_p12(&mut state);
    state[..4].try_into().unwrap()
}

fn continuation_wide(old: [u64; 4], ops: work::Ops, next: work::State) -> [u64; 25] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(&old);
    state[4..12].copy_from_slice(&ops);
    state[12..15].copy_from_slice(&next);
    state[15] = 0x1f;
    state[20] = 1 << 63;
    state
}

fn continuation(old: [u64; 4], ops: work::Ops, next: work::State, count: u32) -> [u64; 25] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(&old);
    state[4] = count as u64;
    state[5..13].copy_from_slice(&ops);
    state[13..16].copy_from_slice(&next);
    state[16] = 0x1f;
    state[20] = 1 << 63;
    state
}

pub(super) fn base(
    layout: &Layout,
    main: SegId,
    pins: &[u64],
    anchor: Anchor,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut Vec<u64>,
) -> Result<(), String> {
    let seg = layout.id("work").ok_or("missing payment segment")?;
    let range = layout.word_range(seg);
    if range.len() != 1 << (work::VARS - 6) || anchor.tip_pin + 4 > pins.len() {
        return Err("payment width".into());
    }
    let w = &mut words[range.clone()];
    // Base and Step retain separate equations under their respective keys.
    w[work::NEW_WORD..work::NEW_WORD + 3].copy_from_slice(&anchor.initial);
    w[work::OPS_WORD..DIGEST_WORD + 4].fill(0);
    let mut reg = StructWordRegion::new(seg, 0, work::VARS - 6);
    for i in 0..WORDS {
        let word = if i < 3 {
            work::NEW_WORD + i
        } else if i < 11 {
            work::OPS_WORD + i - 3
        } else {
            DIGEST_WORD + i - 11
        };
        spec.dynamic_positions.push(range.start + word);
        public.push(w[word]);
        reg.push_xor(0, 1, W::same(word as u32).with_const(w[word]));
    }
    spec.word_regions.push(reg);
    let tree = tree(layout, spec)?;
    let row = &mut words[layout.word_range(tree)];
    let [a, b, c] = anchor.initial;
    let input = HashPort::padded([0x4452475041590001, a, b, c, 17, 19, 23, 29]);
    let [r0, r1, r2, r3] = fill(row, ROOT_INSTANCE, input);
    let [h0, h1, h2, h3] = anchor.history;
    let frontier = HashPort::padded([r0, r1, r2, r3, h0, h1, h2, h3]);
    fill(row, TIP_INSTANCE, frontier);
    let mut constants = StructWordRegion::new(tree, 14, 5);
    for i in 0..32 {
        if !(1..4).contains(&i) {
            constants.push_xor(
                ROOT_INSTANCE,
                1,
                W::same(i as u32).with_const(input.get(i).copied().unwrap_or(0)),
            );
        }
        if i >= 4 {
            constants.push_xor(
                TIP_INSTANCE,
                1,
                W::same(i as u32).with_const(frontier.get(i).copied().unwrap_or(0)),
            );
        }
    }
    spec.word_regions.push(constants);
    let mut bind = |src_seg, src_word_base, dst_word_base, word_pairs| {
        spec.link_ranges.push(LinkRangeRule {
            src_seg,
            src_word_base,
            src_stride_log: 0,
            dst_seg: tree,
            dst_word_base,
            dst_stride_log: 0,
            count: 1,
            word_pairs,
        });
    };
    bind(
        seg,
        work::NEW_WORD,
        ROOT_INSTANCE * 32 + 1,
        (0..3).map(|j| (j, j)).collect(),
    );
    bind(
        tree,
        (INSTANCES + ROOT_INSTANCE) * 32,
        TIP_INSTANCE * 32,
        (0..4).map(|j| (j, j)).collect(),
    );
    // These are the child statement's actual current_state words. The
    // receiver supplies them through first_values and the same compact
    // slots also enter the SFQ1 transcript. No new wire fields are needed.
    bind(
        main,
        0,
        (INSTANCES + TIP_INSTANCE) * 32,
        (0..4)
            .map(|j| (uni::compact_pin_word(anchor.tip_pin + j), j))
            .collect(),
    );
    Ok(())
}

pub(super) fn step(
    layout: &Layout,
    main: SegId,
    pins: &[u64],
    ops: work::Ops,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
    wide: bool,
) -> Result<(), String> {
    let at = pins
        .len()
        .checked_sub(super::standard::cycle::extra(wide) + WORDS)
        .ok_or("payment pins")?;
    let old: work::State = pins[at..at + 3].try_into().map_err(|_| "payment state")?;
    let old_digest: [u64; 4] = pins[at + 11..at + 15]
        .try_into()
        .map_err(|_| "payment digest")?;
    let seg = layout.id("work").ok_or("missing payment segment")?;
    let next = work::build(layout, seg, old, ops, words, spec)?;
    spec.link_ranges.push(LinkRangeRule {
        src_seg: main,
        src_word_base: 0,
        src_stride_log: 0,
        dst_seg: seg,
        dst_word_base: 0,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..3)
            .map(|i| (uni::compact_pin_word(at + i), work::OLD_WORD + i))
            .collect(),
    });
    let counter = layout.id("counter").ok_or("missing counter")?;
    let count: u32 = if wide {
        0
    } else {
        words[layout.word_range(counter).start + ck::NEW_WORD]
            .try_into()
            .map_err(|_| "payment count")?
    };
    let tree = tree(layout, spec)?;
    let tree_range = layout.word_range(tree);
    let input = HASH_INSTANCE * 32;
    let output = (INSTANCES + HASH_INSTANCE) * 32;
    let state = if wide {
        continuation_wide(old_digest, ops, next)
    } else {
        continuation(old_digest, ops, next, count)
    };
    let digest = fill(&mut words[tree_range.clone()], HASH_INSTANCE, state);
    let mut constants = StructWordRegion::new(tree, 14, 5);
    let domain = if wide { 15 } else { 16 };
    for i in domain..32 {
        let want = if i == domain {
            0x1f
        } else if i == 20 {
            1 << 63
        } else {
            0
        };
        constants.push_xor(HASH_INSTANCE, 1, W::same(i as u32).with_const(want));
    }
    spec.word_regions.push(constants);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: main,
        src_word_base: 0,
        src_stride_log: 0,
        dst_seg: tree,
        dst_word_base: input,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..4)
            .map(|i| (uni::compact_pin_word(at + 11 + i), i))
            .collect(),
    });
    if !wide {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: counter,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: tree,
            dst_word_base: input,
            dst_stride_log: 0,
            count: 1,
            word_pairs: vec![(ck::NEW_WORD, 4)],
        });
    }
    spec.link_ranges.push(LinkRangeRule {
        src_seg: seg,
        src_word_base: 0,
        src_stride_log: 0,
        dst_seg: tree,
        dst_word_base: input,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..8)
            .map(|i| (work::OPS_WORD + i, if wide { 4 } else { 5 } + i))
            .chain((0..3).map(|i| (work::NEW_WORD + i, if wide { 12 } else { 13 } + i)))
            .collect(),
    });
    let range = layout.word_range(seg);
    for i in 0..WORDS {
        spec.dynamic_positions[at + i] = if i < 3 {
            range.start + work::NEW_WORD + i
        } else if i < 11 {
            range.start + work::OPS_WORD + i - 3
        } else {
            tree_range.start + output + i - 11
        };
        public[at + i] = if i < 3 {
            next[i]
        } else if i < 11 {
            ops[i - 3]
        } else {
            digest[i - 11]
        };
    }
    Ok(())
}

#[test]
fn payment_anchor_links_root_history_and_tip() {
    use dsig_slab::Bits;
    let layout = Layout::new(&[
        ("tree", 25),
        ("main", uni::SEGMENT_VARS),
        ("work", work::VARS),
    ])
    .unwrap();
    let tree = layout.id("tree").unwrap();
    let main = layout.id("main").unwrap();
    let mut words = vec![0; layout.words()];
    let a = Anchor {
        initial: [999633, 351, 16],
        history: [101, 102, 103, 104],
        tip_pin: 13,
    };
    let root =
        crate::transition::join::pair([0x4452475041590001, 999633, 351, 16], [17, 19, 23, 29]);
    let tip = crate::transition::join::pair(root, a.history);
    let mut pins = vec![0; 32];
    pins[a.tip_pin..a.tip_pin + 4].copy_from_slice(&tip);
    for (i, &v) in pins.iter().enumerate() {
        words[layout.word_range(main).start + uni::compact_pin_word(i)] = v;
    }
    let mut public = vec![];
    let mut spec = super::wrap::opening::empty();
    base(&layout, main, &pins, a, &mut words, &mut spec, &mut public).unwrap();
    assert_eq!(&public[..3], &a.initial);
    assert_eq!(&public[3..], &[0; 12]);
    spec.validate(&layout).unwrap();
    let check = |w: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: w,
            },
            &public,
        )
    };
    check(&words).unwrap();
    let row = layout.word_range(tree).start;
    for (instance, expected) in [(ROOT_INSTANCE, root), (TIP_INSTANCE, tip)] {
        let out = row + (INSTANCES + instance) * 32;
        assert_eq!(&words[out..out + 4], &expected);
        for off in (row + instance * 32..row + instance * 32 + 32).chain(out..out + 4) {
            words[off] ^= 1;
            assert!(check(&words).is_err(), "anchor failed to bind word {off}");
            words[off] ^= 1;
        }
    }
    for j in 0..4 {
        let pos = layout.word_range(main).start + uni::compact_pin_word(a.tip_pin + j);
        words[pos] ^= 1;
        assert!(check(&words).is_err());
        words[pos] ^= 1;
    }
}
