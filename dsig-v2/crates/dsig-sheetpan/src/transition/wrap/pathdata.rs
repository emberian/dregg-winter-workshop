//! Witness expansion for the ThreeStage merged opening. The sort and
//! deduplication below affect only assignment generation. Every original
//! draw gets a separate payload and a path from the leaf to the root.
use dsig_binfield::merkle::DigestWidth;
use super::authenticated::PathLayout;
use dsig_binfield::{
    BinDigest, BinExt, BinPcsParams, BinPcsProof,
    merkle::{bin_hash_node, hash_leaf_ext, hash_leaf_gf64},
    pcs::{
        OpenedFibers, TreeOpening,
        forest::{ForestProof, combined_fibers},
    },
};
use dsig_slab::Layout;

use super::fold_arith::payload;

pub(super) fn dummy(shape: PathLayout) -> Vec<Vec<Vec<BinDigest>>> {
    shape.heights[..shape.trees]
        .iter()
        .map(|&h| vec![vec![[0; 48]; h]; shape.draws])
        .collect()
}

/// The payloads and paths of every tree of the opening `proof`, at the
/// draws `raw` and the fold challenges `folds`.
pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    p: &BinPcsParams,
    proof: &BinPcsProof,
    raw: &[u64],
    folds: &[(BinExt, BinExt)],
    shape: PathLayout,
) -> Result<Vec<Vec<Vec<BinDigest>>>, String> {
    if !proof.canopies.is_empty() || proof.openings.len() != shape.heights.len() {
        return Err("invalid ThreeStage opening shape".into());
    }
    let rebuilt = OpenedFibers::rebuild(
        p,
        proof,
        distinct(raw, shape.heights[0]),
        folds,
        &p.subspaces(p.word_vars + 1),
    )
    .map_err(|e| format!("ThreeStage fibers: {e:?}"))?;
    fill(
        layout,
        words,
        p,
        &proof.openings[0],
        Some((&rebuilt, &proof.openings[1..])),
        raw,
        shape,
    )
}

/// The fibers of the combined word of one opening `proof` of several
/// tables, at the draws `raw`, the fold coins `folds` and the index
/// weights `e` (`dsig_binfield::pcs::forest::combined_fibers`).
pub(super) fn combined(
    p: &BinPcsParams,
    proof: &ForestProof,
    e: &[BinExt],
    raw: &[u64],
    folds: &[(BinExt, BinExt)],
) -> Result<OpenedFibers, String> {
    let height = *p.stage_leaf_bits().first().ok_or("an opening has a tree")?;
    combined_fibers(
        p,
        proof,
        e,
        distinct(raw, height),
        folds,
        &p.subspaces(p.word_vars + 1),
    )
    .map_err(|e| format!("pooled ThreeStage fibers: {e:?}"))
}

// The stage-0 leaf indices of the draws, sorted and distinct: the order in
// which an opening sends its fibers. `height` is the stage-0 tree's.
fn distinct(raw: &[u64], height: usize) -> Vec<usize> {
    let mask = (1 << height) - 1;
    let mut unique: Vec<usize> = raw.iter().map(|&r| r as usize & mask).collect();
    unique.sort_unstable();
    unique.dedup();
    unique
}

/// The payloads and paths of the trees `shape` authenticates. `base` is
/// the opening of the stage-0 tree at the distinct leaf indices of the
/// draws. `later` gives, for a slot that authenticates the later trees,
/// their fibers with the folded symbols put back and their openings.
pub(super) fn fill(
    layout: &Layout,
    words: &mut [u64],
    p: &BinPcsParams,
    base: &TreeOpening,
    later: Option<(&OpenedFibers, &[TreeOpening])>,
    raw: &[u64],
    shape: PathLayout,
) -> Result<Vec<Vec<Vec<BinDigest>>>, String> {
    let seg = layout.id(shape.names.affine).ok_or("missing affine segment")?;
    let stride = shape.stride();
    if layout.segment(seg).vars != 13 + stride
        || words.len() != layout.words()
        || p.stage_leaf_bits() != shape.heights
        || raw.len() != shape.draws
        || (shape.trees > 1 && later.is_none())
    {
        return Err("invalid ThreeStage opening shape".into());
    }
    let mask = (1 << shape.heights[0]) - 1;
    let mut positions: Vec<usize> = raw.iter().map(|&r| r as usize & mask).collect();
    // Every subsequent stage drops low bits. One permutation therefore
    // groups equal positions at every level of all three trees.
    let mut order: Vec<_> = (0..shape.draws).collect();
    order.sort_unstable_by_key(|&q| positions[q]);
    let unique = distinct(raw, shape.heights[0]);
    if base.base_fibers.len() != unique.len() << p.fold_schedule[0] {
        return Err("ThreeStage base fibers".into());
    }

    let payloads = &mut words[layout.word_range(seg)];
    let mut paths = dummy(shape);
    for tree in 0..shape.trees {
        let width = 1 << p.fold_schedule[tree];
        let (queries, fibers, siblings) = match (tree, later) {
            (0, _) => (&unique[..], &[][..], &base.siblings[..]),
            (_, Some((rebuilt, openings))) => {
                let stage = rebuilt.stages.get(tree).ok_or("missing ThreeStage fibers")?;
                let opening = openings.get(tree - 1).ok_or("missing ThreeStage opening")?;
                (&stage.queries[..], &stage.fibers[..], &opening.siblings[..])
            }
            _ => return Err("missing ThreeStage fibers".into()),
        };
        if tree != 0 {
            for pos in &mut positions {
                *pos >>= p.fold_schedule[tree];
            }
        }
        let mut leaves = Vec::with_capacity(queries.len());
        let mut end = 0;
        for (rank, &index) in queries.iter().enumerate() {
            let start = end;
            while end < shape.draws && positions[order[end]] == index {
                end += 1;
            }
            if end == start {
                return Err("inconsistent ThreeStage query order".into());
            }
            let span = rank * width..(rank + 1) * width;
            let mut row = [0; 80];
            let digest = if tree == 0 {
                let fiber = &base.base_fibers[span];
                for (w, x) in row.iter_mut().zip(fiber) {
                    *w = x.0;
                }
                hash_leaf_gf64(tree as u64, index as u64, fiber)
            } else {
                let fiber = fibers.get(span).ok_or("short ThreeStage fibers")?;
                for (w, x) in row.chunks_exact_mut(5).zip(fiber) {
                    w.copy_from_slice(&x.0.map(|limb| limb.0));
                }
                hash_leaf_ext(tree as u64, index as u64, fiber)
            };
            for &draw in &order[start..end] {
                let width = shape.widths[tree];
                for (j, &word) in row[..width].iter().enumerate() {
                    payloads[(draw << stride) + payload(tree, j)] = word;
                }
            }
            leaves.push(Node { index, digest, end });
        }
        if end != shape.draws {
            return Err("missing ThreeStage payload".into());
        }
        expand(tree, &order, leaves, siblings, &mut paths[tree])?;
    }
    Ok(paths)
}

// Each occupied node owns a contiguous run of draws ending at 'end'
// (exclusive). Adjacent occupied siblings exchange hashes. Every other
// node consumes exactly one digest from the canonical merged frontier.
#[derive(Clone, Copy)]
struct Node {
    index: usize,
    digest: BinDigest,
    end: usize,
}

fn expand(
    tree: usize,
    order: &[usize],
    mut layer: Vec<Node>,
    siblings: &[BinDigest],
    paths: &mut [Vec<BinDigest>],
) -> Result<(), String> {
    let mut sent = siblings.iter();
    let height = paths[0].len();
    for level in 0..height {
        // All remaining levels are one shared tail. There is no peer
        // that could consume the computed hash, so copy it verbatim.
        if layer.len() == 1 {
            if sent.len() != height - level {
                return Err("wrong merged path length".into());
            }
            for path in paths {
                path[level..].copy_from_slice(sent.as_slice());
            }
            return Ok(());
        }
        let mut read = 0;
        let mut write = 0;
        let mut begin = 0;
        while read < layer.len() {
            let node = layer[read];
            read += 1;
            let (other, end) = if read < layer.len() && layer[read].index == (node.index ^ 1) {
                let peer = layer[read];
                read += 1;
                for &q in &order[node.end..peer.end] {
                    paths[q][level] = node.digest;
                }
                (peer.digest, peer.end)
            } else {
                (*sent.next().ok_or("missing merged sibling")?, node.end)
            };
            for &q in &order[begin..node.end] {
                paths[q][level] = other;
            }
            begin = end;
            // Only compute parents that may be needed as siblings.
            if write != 0 || read != layer.len() {
                let (l, r) = if node.index & 1 == 0 {
                    (node.digest, other)
                } else {
                    (other, node.digest)
                };
                let index = node.index >> 1;
                let digest = bin_hash_node(DigestWidth::W48, tree as u64, level as u32 + 1, index as u64, &l, &r);
                layer[write] = Node { index, digest, end };
            }
            write += 1;
        }
        layer.truncate(write);
    }
    if sent.next().is_some() {
        return Err("trailing merged siblings".into());
    }
    Ok(())
}

#[test]
fn directed_expansion_matches_canonical_paths() {
    use dsig_binfield::BinMerkleTree;
    let leaves: Vec<_> = (0..64).map(|i| [i as u8; 48]).collect();
    let tree = BinMerkleTree::new(2, leaves.clone());
    // Duplicate draws, adjacent leaves, peers that merge several levels
    // up and a long unshared tail. Exercise both left/right directions.
    for draws in [
        [17, 2, 3, 2, 0, 19, 1, 17],
        [63; 8],
        [62, 63, 1, 62, 0, 31, 32, 1],
    ] {
        let mut order: Vec<_> = (0..draws.len()).collect();
        order.sort_unstable_by_key(|&q| draws[q]);
        let mut unique: Vec<_> = order.iter().map(|&q| draws[q]).collect();
        unique.dedup();
        let nodes: Vec<_> = unique
            .iter()
            .map(|&index| Node {
                index,
                digest: leaves[index],
                end: order.partition_point(|&q| draws[q] <= index),
            })
            .collect();
        let mut paths = vec![vec![[0; 48]; 6]; draws.len()];
        let mut sent = tree.open(&unique);
        expand(2, &order, nodes.clone(), &sent, &mut paths).unwrap();
        for (path, index) in paths.iter().zip(draws) {
            assert_eq!(path, &tree.path(index, 0));
        }
        sent.push([0; 48]);
        assert!(expand(2, &order, nodes.clone(), &sent, &mut paths).is_err());
        sent.truncate(sent.len() - 2);
        assert!(expand(2, &order, nodes, &sent, &mut paths).is_err());
    }
}

#[test]
fn compact_paths_restore_elided_symbols_and_repeated_draws() {
    use dsig_binfield::{BinMerkleTree, GF2_64, pcs::TreeOpening};
    let p = super::compact_params(27).unwrap();
    let shape = PathLayout::new(true);
    // Take every leaf under one height-six subtree in a scrambled order.
    // All symbols at both later stages are now absent from the wire.
    let raw: Vec<_> = (0..shape.draws)
        .map(|i| ((i as u64) << 19) | ((11 * i % 64) as u64))
        .collect();
    let mut proof = super::successor::dummy(&p).pcs;
    proof.openings = (0..3)
        .map(|stage| TreeOpening {
            base_fibers: if stage == 0 {
                (1..=4096).map(GF2_64).collect()
            } else {
                vec![]
            },
            ext_fibers: vec![],
            siblings: (0..13).map(|i| [stage * 13 + i; 48]).collect(),
        })
        .collect();
    let folds: Vec<_> = (0..12)
        .map(|i| (BinExt::from_gf64(GF2_64(3 + i)), BinExt::Y))
        .collect();
    let layout = Layout::new(&[("affine", 24)]).unwrap();
    let mut words = vec![0; layout.words()];
    let paths = build(&layout, &mut words, &p, &proof, &raw, &folds, shape).unwrap();
    let rebuilt = OpenedFibers::rebuild(
        &p,
        &proof,
        (0..64).collect(),
        &folds,
        &p.subspaces(p.word_vars + 1),
    )
    .unwrap();
    let start = layout.word_range(layout.id("affine").unwrap()).start;
    for stage in 0..3 {
        let rows: Vec<Vec<u64>> = if stage == 0 {
            proof.openings[0]
                .base_fibers
                .chunks_exact(64)
                .map(|xs| xs.iter().map(|x| x.0).collect())
                .collect()
        } else {
            rebuilt.stages[stage]
                .fibers
                .chunks_exact(8)
                .map(|xs| xs.iter().flat_map(|x| x.0.map(|a| a.0)).collect())
                .collect()
        };
        let leaves = rows
            .iter()
            .enumerate()
            .map(|(i, row)| {
                let bytes: Vec<_> = row.iter().flat_map(|w| w.to_le_bytes()).collect();
                dsig_binfield::merkle::bin_hash_leaf(dsig_binfield::merkle::DigestWidth::W48, stage as u64, i as u64, &bytes)
            })
            .collect();
        let tree = BinMerkleTree::new(stage as u64, leaves);
        for (q, &draw) in raw.iter().enumerate() {
            let pos = (draw as usize & 63) >> (3 * stage);
            let mut path = tree.path(pos, 0);
            path.extend_from_slice(&proof.openings[stage].siblings);
            assert_eq!(path, paths[stage][q]);
            for (j, &word) in rows[pos].iter().enumerate() {
                assert_eq!(words[start + (q << shape.stride()) + payload(stage, j)], word);
            }
        }
    }
    proof.openings[2].ext_fibers.push(BinExt::ONE);
    assert!(build(&layout, &mut words, &p, &proof, &raw, &folds, shape).is_err());
}
