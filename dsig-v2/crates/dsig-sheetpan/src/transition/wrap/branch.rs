//! Directed ThreeStage paths, by the rows of `Dsig.Sheetpan.Paths.paths`
//! (`PanZk.Zkvm.CyclePaths`). Every draw climbs from its own leaf output
//! to the root in its route lane. Witness construction accepts arbitrary
//! siblings. The enclosing verifier binds the route and runs KeccakCo on
//! the tree segment. There is no witness-dependent topology.
#[cfg(test)]
use super::TREE_BASE;
use super::pieces::{Rows, schedule};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinDigest;
use dsig_field::keccak::{DOMAIN_NODE, keccak_p12};
use dsig_slab::Layout;

use super::authenticated::PathLayout;
#[cfg(test)]
use super::{DRAWS, INSTANCES};

// The first 128 lanes of 32 words hold the constants 0..21, the node
// delimiter and the last padding bit. All levels reuse those columns.
// Remaining lanes are pairs (parent index, low child bit moved to bit 63).
const ADDR: usize = 128 * 32 / 2;

pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    paths: &[Vec<Vec<BinDigest>>],
    shape: PathLayout,
) -> Result<(), String> {
    let trees = shape.trees;
    let count = shape.heights[..trees].iter().sum::<usize>() * shape.draws;
    let tree_base = shape.base;
    let instances = shape.instances;
    let first = tree_base + (shape.last[trees - 1] + 1) * shape.draws;
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let route = layout.id(shape.names.route).ok_or("missing route segment")?;
    let branches = layout.id(shape.names.branches).ok_or("missing branches segment")?;
    let k = layout.word_range(tree);
    let r = layout.word_range(route);
    let b = layout.word_range(branches);
    if words.len() != layout.words()
        || k.len() != 2 * instances * 32
        || r.len() != 128 * 32
        || b.len() < 2 * (ADDR + count)
        || first + count > instances
    {
        return Err("incompatible ThreeStage path layout".into());
    }
    if paths.len() != trees
        || paths.iter().zip(shape.heights).any(|(draws, h)| {
            draws.len() != shape.draws || draws.iter().any(|path| path.len() != h)
        })
    {
        return Err("wrong ThreeStage sibling counts".into());
    }

    let ps = [
        shape.draws,
        instances,
        first,
        tree_base + shape.last[0] * shape.draws,
        tree_base + shape.last[1] * shape.draws,
        tree_base + shape.last[2] * shape.draws,
        layout.segment(branches).vars,
        layout.segment(tree).vars,
        schedule(&shape)?,
    ];
    let rows = match trees {
        1 => Rows::PathsOne,
        3 => Rows::PathsAll,
        _ => return Err("no paths of two trees".into()),
    };
    rows.install(&ps, layout, &[route, branches, tree], words, spec)?;
    // The siblings, indices and permutations of every draw, the last tree
    // first (`Dsig.Sheetpan.Paths.rowAt`).
    let mut row = first;
    for stage in (0..trees).rev() {
        let mut below = tree_base + shape.last[stage] * shape.draws;
        for level in 0..shape.heights[stage] {
            for (q, path) in paths[stage].iter().enumerate() {
                let index = words[r.start + 32 * q + 1 + stage] >> level;
                let at = b.start + 2 * (ADDR + row - first + q);
                words[at] = index >> 1;
                words[at + 1] = index << 63;
                let child = k.start + 32 * (instances + below + q);
                let side = 6 * (index as usize & 1);
                let mut state = [0; 25];
                state[side..side + 6].copy_from_slice(&words[child..child + 6]);
                for (w, bytes) in path[level].chunks_exact(8).enumerate() {
                    state[6 - side + w] = u64::from_le_bytes(bytes.try_into().unwrap());
                }
                state[12] = stage as u64;
                state[13] = level as u64 + 1;
                state[14] = index >> 1;
                state[15] = DOMAIN_NODE as u64;
                state[16] = 1 << 63;
                let input = k.start + 32 * (row + q);
                words[input..input + 25].copy_from_slice(&state);
                keccak_p12(&mut state);
                let output = input + 32 * instances;
                words[output..output + 25].copy_from_slice(&state);
            }
            below = row;
            row += shape.draws;
        }
    }
    Ok(())
}

#[test]
fn directed_paths_match_native_and_bind_addresses() {
    for bit_vars in [27, 28] {
        check_paths(PathLayout::registered(bit_vars));
        check_paths(PathLayout {
            trees: 1,
            ..PathLayout::registered(bit_vars)
        });
    }
}

#[cfg(test)]
fn check_paths(shape: PathLayout) {
    let trees = shape.trees;
    let first = TREE_BASE + (shape.last[trees - 1] + 1) * DRAWS;
    use super::opening::empty;
    use dsig_binfield::merkle::bin_climb_path;
    use dsig_slab::Bits;

    let layout = Layout::new(&[("tree", 25), ("route", 18), ("branches", 20)]).unwrap();
    let start = |name| layout.word_range(layout.id(name).unwrap()).start;
    let k = start("tree");
    let r = start("route");
    let b = start("branches");
    let mut words = vec![0u64; layout.words()];
    let mut paths = vec![];
    // Route copies are independent in this unit test. The composed
    // verifier links every copy of a stage to the same commitment.
    for (stage, height) in shape.heights.into_iter().enumerate().take(trees) {
        let mut draws = vec![];
        for q in 0..DRAWS {
            let mask = (1usize << height) - 1;
            let index = if q == 0 {
                0
            } else {
                mask & (mask.wrapping_sub((q - 1) * 1393))
            };
            let leaf = [(q + stage + 1) as u8; 48];
            let siblings: Vec<BinDigest> = (0..height)
                .map(|l| [((q + l + 99) ^ stage) as u8; 48])
                .collect();
            let root = bin_climb_path(dsig_binfield::merkle::DigestWidth::W48, stage as u64, index, leaf, &siblings);
            let route = r + 32 * q;
            words[route + 1 + stage] = index as u64;
            let output = k + 32 * (INSTANCES + TREE_BASE + shape.last[stage] * DRAWS + q);
            for (at, digest) in [(output, leaf), (route + 4 + stage * 6, root)] {
                for (i, bytes) in digest.chunks_exact(8).enumerate() {
                    words[at + i] = u64::from_le_bytes(bytes.try_into().unwrap());
                }
            }
            draws.push(siblings);
        }
        paths.push(draws);
    }
    let mut spec = empty();
    build(&layout, &mut words, &mut spec, &paths, shape).unwrap();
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
    for stage in 0..trees {
        let before: usize = shape.heights[stage + 1..trees].iter().sum();
        let row = first + before * DRAWS;
        let parent = b + 2 * (ADDR + before * DRAWS);
        let leaf = k + 32 * (INSTANCES + TREE_BASE + shape.last[stage] * DRAWS);
        // First draw goes left, second goes right through every level.
        for at in [
            leaf,
            leaf + 32 + 5,
            r + 1 + stage,
            r + 32 * (DRAWS - 1) + 4 + stage * 6 + 5,
            parent,
            parent + 1,
            k + 32 * row,
            k + 32 * (row + 1) + 6,
            k + 32 * (row + DRAWS) + 3,
        ]
        .into_iter()
        .chain((12..25).map(|i| k + 32 * row + i))
        {
            words[at] ^= 1;
            assert!(check(&words).is_err(), "unbound word {at}");
            words[at] ^= 1;
        }
    }
    // Even after recomputing the entire path, the independently supplied
    // root rejects an altered sibling under the identical specification.
    let last = trees - 1;
    paths[last][DRAWS - 1][shape.heights[last] - 1][47] ^= 1;
    let mut changed = empty();
    build(&layout, &mut words, &mut changed, &paths, shape).unwrap();
    assert_eq!(spec.spec_digest(), changed.spec_digest());
    assert!(check(&words).is_err());
    paths[last][0].pop();
    assert!(build(&layout, &mut words, &mut empty(), &paths, shape).is_err());
}
