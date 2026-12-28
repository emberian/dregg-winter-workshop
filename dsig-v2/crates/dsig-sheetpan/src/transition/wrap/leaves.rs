//! ThreeStage addressed leaf sponges, by the rows of
//! `Dsig.Sheetpan.Leaves.leaves` (`PanZk.Zkvm.CycleLeaves`). The route circuit bounds each index
//! and the fold circuit supplies the same packed fiber as this hash. The
//! caller runs TurboSHAKE12 over the whole tree segment, including paths.
use super::fold_arith::payload;
use super::pieces::{Rows, schedule};
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::{DOMAIN_LEAF, keccak_p12};
use dsig_slab::Layout;

#[cfg(test)]
use super::INSTANCES;
pub(super) const RATE: usize = 17;
// The route's first address word (`Dsig.Sheetpan.Leaves.addressAt`).
const ADDR: usize = 22;
use super::authenticated::PathLayout;

/// Blocks are stored draw-major within each round, so a previous
/// permutation output is always shape.instances - shape.draws lanes ahead
/// of its successor's input. PathLayout::last gives the leaf output blocks.
pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    shape: PathLayout,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let fibers = layout.id(shape.names.affine).ok_or("missing affine segment")?;
    let route = layout.id(shape.names.route).ok_or("missing route segment")?;
    let k = layout.word_range(tree);
    let f = layout.word_range(fibers);
    let r = layout.word_range(route);
    let instances = shape.instances;
    let stride = shape.stride();
    if words.len() != layout.words()
        || k.len() != 2 * instances * 32
        || f.len() != 128 << stride
        || r.len() != 128 * 32
        || (shape.last[shape.trees - 1] + 1) * shape.draws > instances.saturating_sub(shape.base)
    {
        return Err("incompatible ThreeStage leaf layout".into());
    }
    let ps = [shape.draws, instances, shape.base, stride, schedule(&shape)?];
    let rows = match shape.trees {
        1 => Rows::LeavesOne,
        3 => Rows::LeavesAll,
        _ => return Err("no leaves of two trees".into()),
    };
    rows.install(&ps, layout, &[route, fibers, tree], words, spec)?;
    // Every block of every draw (`Dsig.Sheetpan.Leaves.blockAt`).
    let mut first = shape.base;
    for (stage, width) in shape.widths.into_iter().enumerate().take(shape.trees) {
        let (blocks, suffix) = (width.div_ceil(RATE), width % RATE);
        for q in 0..shape.draws {
            let src = f.start + (q << stride);
            let address = words[r.start + 32 * q + ADDR + stage];
            let mut state = [0; 25];
            for block in 0..blocks {
                let offset = block * RATE;
                for w in 0..(width - offset).min(RATE) {
                    state[w] ^= words[src + payload(stage, offset + w)];
                }
                if block + 1 == blocks {
                    state[suffix] ^= address;
                    state[suffix + 1] ^= DOMAIN_LEAF as u64;
                    state[RATE - 1] ^= 1 << 63;
                }
                let input = k.start + (first + block * shape.draws + q) * 32;
                let output = input + instances * 32;
                words[input..input + 25].copy_from_slice(&state);
                keccak_p12(&mut state);
                words[output..output + 25].copy_from_slice(&state);
            }
        }
        first += blocks * shape.draws;
    }
    Ok(())
}

#[test]
fn three_stage_leaf_blocks_match_native() {
    for bit_vars in [27, 28] {
        check_leaf_blocks(PathLayout::registered(bit_vars));
        check_leaf_blocks(PathLayout {
            trees: 1,
            ..PathLayout::registered(bit_vars)
        });
    }
}

#[cfg(test)]
fn check_leaf_blocks(shape: PathLayout) {
    use crate::transition::wrap::opening::empty;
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
        for (stage, width) in shape.widths.into_iter().enumerate().take(shape.trees) {
            words[r + 32 * q + 1 + stage] = base >> (shape.heights[0] - shape.heights[stage]);
            let src = f + (q << shape.stride());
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
        super::TREE_BASE + (shape.last[shape.trees - 1] + 1) * shape.draws,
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
    for (stage, width) in shape.widths.into_iter().enumerate().take(shape.trees) {
        let first = super::TREE_BASE
            + (if stage == 0 {
                0
            } else {
                shape.last[stage - 1] + 1
            }) * shape.draws;
        let last = super::TREE_BASE + shape.last[stage] * shape.draws;
        for q in 0..shape.draws {
            let src = f + (q << shape.stride());
            let bytes: Vec<_> = (0..width)
                .flat_map(|i| words[src + payload(stage, i)].to_le_bytes())
                .collect();
            let addr = words[r + 32 * q + 1 + stage];
            let output = k + (last + q + INSTANCES) * 32;
            let actual = squeeze_bin_digest(words[output..output + 25].try_into().unwrap(), dsig_binfield::merkle::DigestWidth::W48);
            assert_eq!(actual, bin_hash_leaf(dsig_binfield::merkle::DigestWidth::W48, stage as u64, addr, &bytes));
        }
        let q = shape.draws - 1;
        let from = f + (q << shape.stride());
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
