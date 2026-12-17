//! ThreeStage addressed leaf sponges. The route circuit bounds each index
//! and the fold circuit supplies the same packed fiber as this hash. The
//! caller runs TurboSHAKE12 over the whole tree segment, including paths.
use super::fold_arith::{STRIDE, payload};
use crate::structured::{LinkRangeRule, LinkTripleRule, StructWordLin as W, StructWordRegion};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::merkle::bin_leaf_addr;
use dsig_field::keccak::{DOMAIN_LEAF, keccak_p12};
use dsig_slab::Layout;

use super::INSTANCES;
pub(super) const RATE: usize = 17;
// The route reserves its next six columns for three addresses,
// the domain delimiter, the top padding bit and the capacity origin.
const ADDR: usize = 22;
const DOMAIN: usize = ADDR + 3;
const TOP: usize = DOMAIN + 1;
const ZERO: usize = TOP + 1;
// A 32-symbol base fiber ends with its domain byte and top bit in the
// same rate word. One checked route column supplies their XOR there.
const DOMAIN_COMBINED: usize = ZERO + 1;
use super::authenticated::PathLayout;

/// Blocks are stored draw-major within each round, so a previous
/// permutation output is always INSTANCES - shape.draws lanes ahead of its
/// successor's input. PathLayout::last gives the leaf output blocks.
pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    shape: PathLayout,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let fibers = layout.id("affine").ok_or("missing affine segment")?;
    let route = layout.id("route").ok_or("missing route segment")?;
    let k = layout.word_range(tree);
    let f = layout.word_range(fibers);
    let r = layout.word_range(route);
    if words.len() != layout.words()
        || k.len() != 2 * INSTANCES * 32
        || f.len() != 128 << STRIDE
        || r.len() != 128 * 32
        || (shape.last[2] + 1) * shape.draws > INSTANCES.saturating_sub(super::tree_base(spec))
    {
        return Err("incompatible ThreeStage leaf layout".into());
    }
    // Constrain padding once per draw in the small route table. The
    // much larger permutation table then needs only static links.
    let mut pad = StructWordRegion::new(route, 7, 5);
    pad.push_xor(
        0,
        shape.draws,
        W::same(DOMAIN as u32).with_const(DOMAIN_LEAF as u64),
    );
    pad.push_xor(0, shape.draws, W::same(TOP as u32).with_const(1 << 63));
    pad.push_xor(0, shape.draws, W::same(ZERO as u32));
    for q in 0..shape.draws {
        let row = r.start + 32 * q;
        words[row + DOMAIN] = DOMAIN_LEAF as u64;
        words[row + TOP] = 1 << 63;
        words[row + ZERO] = 0;
    }
    let mut first = super::tree_base(spec);
    for (stage, width) in shape.widths.into_iter().enumerate() {
        let blocks = width.div_ceil(RATE);
        let last = first + (blocks - 1) * shape.draws;
        let suffix = width % RATE;
        let tag = bin_leaf_addr(stage as u64, 0);
        let shared_top = suffix + 1 == RATE - 1;
        let domain_col = if shared_top { DOMAIN_COMBINED } else { DOMAIN };
        if shared_top {
            let combined = (DOMAIN_LEAF as u64) ^ (1 << 63);
            pad.push_xor(
                0,
                shape.draws,
                W::same(DOMAIN_COMBINED as u32).with_const(combined),
            );
            for q in 0..shape.draws {
                words[r.start + 32 * q + DOMAIN_COMBINED] = combined;
            }
        }

        pad.push_xor(
            0,
            shape.draws,
            W::same((ADDR + stage) as u32)
                .xor_with(&W::same((1 + stage) as u32))
                .with_const(tag),
        );

        // The first rate is a literal copy. The capacity starts at zero.
        spec.link_ranges.push(LinkRangeRule {
            src_seg: fibers,
            src_word_base: 0,
            src_stride_log: STRIDE,
            dst_seg: tree,
            dst_word_base: first * 32,
            dst_stride_log: 5,
            count: shape.draws,
            word_pairs: (0..RATE).map(|w| (payload(stage, w), w)).collect(),
        });
        spec.link_ranges.push(LinkRangeRule {
            src_seg: route,
            src_word_base: 0,
            src_stride_log: 5,
            dst_seg: tree,
            dst_word_base: first * 32,
            dst_stride_log: 5,
            count: shape.draws,
            word_pairs: (RATE..25).map(|w| (ZERO, w)).collect(),
        });

        // All later blocks copy the previous capacity without modification.
        spec.link_ranges.push(LinkRangeRule {
            src_seg: tree,
            src_word_base: (INSTANCES + first) * 32,
            src_stride_log: 5,
            dst_seg: tree,
            dst_word_base: (first + shape.draws) * 32,
            dst_stride_log: 5,
            count: last - first,
            word_pairs: (RATE..25).map(|w| (w, w)).collect(),
        });
        for block in 1..blocks {
            let row = first + block * shape.draws;
            let n = (width - block * RATE).min(RATE);
            spec.link_triples.push(LinkTripleRule {
                a_seg: tree,
                a_word_base: (INSTANCES + row - shape.draws) * 32,
                a_stride_log: 5,
                b_seg: fibers,
                b_word_base: 0,
                b_stride_log: STRIDE,
                c_seg: tree,
                c_word_base: row * 32,
                c_stride_log: 5,
                count: shape.draws,
                word_triples: (0..n)
                    .map(|w| (w, payload(stage, block * RATE + w), w))
                    .collect(),
            });
        }

        // The final rate absorbs the address, the domain word,
        // zero words, and the top bit.
        let padding = (suffix..RATE)
            .map(|w| {
                let col = match w - suffix {
                    0 => ADDR + stage,
                    1 => domain_col,
                    _ if w == RATE - 1 => TOP,
                    _ => ZERO,
                };
                (w, col, w)
            })
            .collect();
        spec.link_triples.push(LinkTripleRule {
            a_seg: tree,
            a_word_base: (INSTANCES + last - shape.draws) * 32,
            a_stride_log: 5,
            b_seg: route,
            b_word_base: 0,
            b_stride_log: 5,
            c_seg: tree,
            c_word_base: last * 32,
            c_stride_log: 5,
            count: shape.draws,
            word_triples: padding,
        });

        for q in 0..shape.draws {
            let src = f.start + (q << STRIDE);
            let index = words[r.start + 32 * q + stage + 1];
            words[r.start + 32 * q + ADDR + stage] = tag ^ index;
            let mut state = [0; 25];
            for block in 0..blocks {
                let offset = block * RATE;
                let n = (width - offset).min(RATE);
                for w in 0..n {
                    state[w] ^= words[src + payload(stage, offset + w)];
                }
                if block + 1 == blocks {
                    state[suffix] ^= tag ^ index;
                    state[suffix + 1] ^= DOMAIN_LEAF as u64;
                    state[RATE - 1] ^= 1 << 63;
                }
                let input = k.start + (first + block * shape.draws + q) * 32;
                let output = input + INSTANCES * 32;
                words[input..input + 25].copy_from_slice(&state);
                keccak_p12(&mut state);
                words[output..output + 25].copy_from_slice(&state);
            }
        }
        first = last + shape.draws;
    }
    spec.word_regions.push(pad);
    Ok(())
}

#[test]
fn three_stage_leaf_blocks_match_native() {
    for compact in [false, true] {
        check_leaf_blocks(PathLayout::new(compact));
    }
}

#[test]
fn forest_outer_32_symbol_leaf_hash_matches_native() {
    let params =
        dsig_binfield::BinPcsParams::for_target(26, dsig_binfield::BinTarget::Classical128)
            .unwrap();
    check_leaf_blocks(PathLayout::for_params(&params).unwrap());
}

#[cfg(test)]
fn check_leaf_blocks(shape: PathLayout) {
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::merkle::{bin_hash_leaf, squeeze_bin_digest};
    use dsig_slab::Bits;

    let layout = Layout::new(&[("tree", 25), ("affine", 24), ("route", 18)]).unwrap();
    let start = |name| layout.word_range(layout.id(name).unwrap()).start;
    let k = start("tree");
    let f = start("affine");
    let r = start("route");
    let mut words = vec![0u64; layout.words()];
    for q in 0..shape.draws {
        let base = if q == 0 {
            0
        } else {
            (1 << shape.heights[0]) - q as u64
        };
        for (stage, width) in shape.widths.into_iter().enumerate() {
            words[r + 32 * q + 1 + stage] = base >> (shape.heights[0] - shape.heights[stage]);
            let src = f + (q << STRIDE);
            for i in 0..width {
                words[src + payload(stage, i)] =
                    (src as u64 ^ ((i as u64) << 32)).wrapping_mul(0x9e3779b97f4a7c15);
            }
        }
    }
    // Leave sentinel words in both adjacent regions used by the
    // transcript and the first path, including their output halves.
    let guards = [
        super::TREE_BASE - 1,
        super::TREE_BASE + (shape.last[2] + 1) * shape.draws,
    ];
    for row in guards {
        words[k + row * 32] = 1;
        words[k + (row + INSTANCES) * 32] = 2;
    }
    let mut spec = empty();
    build(&layout, &mut words, &mut spec, shape).unwrap();
    spec.validate(&layout).unwrap();
    let check = |words: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words,
            },
            &[],
        )
    };
    check(&words).unwrap();
    for row in guards {
        assert_eq!(words[k + row * 32], 1);
        assert_eq!(words[k + (row + INSTANCES) * 32], 2);
    }
    for (stage, width) in shape.widths.into_iter().enumerate() {
        let first = super::TREE_BASE
            + (if stage == 0 {
                0
            } else {
                shape.last[stage - 1] + 1
            }) * shape.draws;
        let last = super::TREE_BASE + shape.last[stage] * shape.draws;
        for q in 0..shape.draws {
            let src = f + (q << STRIDE);
            let bytes: Vec<_> = (0..width)
                .flat_map(|i| words[src + payload(stage, i)].to_le_bytes())
                .collect();
            let addr = words[r + 32 * q + 1 + stage];
            let output = k + (last + q + INSTANCES) * 32;
            let mut actual = [0; 48];
            squeeze_bin_digest(words[output..output + 25].try_into().unwrap(), &mut actual);
            assert_eq!(actual, bin_hash_leaf(stage as u64, addr, &bytes));
        }
        let q = shape.draws - 1;
        let from = f + (q << STRIDE);
        let tail = k + (last + q) * 32;
        for pos in [
            from + payload(stage, 0),
            from + payload(stage, width - 1),
            r + 32 * q + 1 + stage,
            k + (first + q) * 32 + 17,
            k + (first + q + INSTANCES) * 32 + 24,
        ]
        .into_iter()
        .chain(tail..tail + 25)
        {
            words[pos] ^= 1;
            assert!(check(&words).is_err(), "unbound word {pos}");
            words[pos] ^= 1;
        }
    }
}
