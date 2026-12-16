//! Witness expansion for the ThreeStage merged opening. The sort and
//! deduplication below affect only assignment generation. Every original
//! draw gets a separate payload and a path from the leaf to the root.
use super::super::prefix::FoldProfile;
use dsig_binfield::{
    BinDigest, BinExt, BinPcsParams, BinPcsProof,
    merkle::{bin_hash_node, hash_leaf_ext, hash_leaf_gf64},
    pcs::OpenedFibers,
};
use dsig_slab::Layout;

use super::DRAWS;
use super::HEIGHTS;
use super::fold_arith::{STRIDE, payload};

pub(super) fn dummy() -> Vec<Vec<Vec<BinDigest>>> {
    HEIGHTS.map(|h| vec![vec![[0; 48]; h]; DRAWS]).into()
}

pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    p: &BinPcsParams,
    proof: &BinPcsProof,
    raw: &[u64],
    folds: &[(BinExt, BinExt)],
) -> Result<Vec<Vec<Vec<BinDigest>>>, String> {
    let seg = layout.id("affine").ok_or("missing affine segment")?;
    if layout.segment(seg).vars != 24
        || words.len() != layout.words()
        || *p != FoldProfile::ThreeStage.params(29)?
        || raw.len() != DRAWS
        || !proof.canopies.is_empty()
    {
        return Err("invalid ThreeStage opening shape".into());
    }
    let mask = (1 << HEIGHTS[0]) - 1;
    let mut positions: Vec<usize> = raw.iter().map(|&r| r as usize & mask).collect();
    // Every subsequent stage drops low bits. One permutation therefore
    // groups equal positions at every level of all three trees.
    let mut order: Vec<_> = (0..DRAWS).collect();
    order.sort_unstable_by_key(|&q| positions[q]);
    let mut unique: Vec<_> = order.iter().map(|&q| positions[q]).collect();
    unique.dedup();
    let rebuilt = OpenedFibers::rebuild(p, proof, unique, folds, &p.subspaces(p.word_vars + 1))
        .map_err(|e| format!("ThreeStage fibers: {e:?}"))?;

    let payloads = &mut words[layout.word_range(seg)];
    let mut paths = dummy();
    for (tree, stage) in rebuilt.stages.iter().enumerate() {
        let width = 1 << p.fold_schedule[tree];
        let opening = &proof.openings[tree];
        if tree != 0 {
            for pos in &mut positions {
                *pos >>= p.fold_schedule[tree];
            }
        }
        let mut leaves = Vec::with_capacity(stage.queries.len());
        let mut end = 0;
        for (rank, &index) in stage.queries.iter().enumerate() {
            let start = end;
            while end < DRAWS && positions[order[end]] == index {
                end += 1;
            }
            if end == start {
                return Err("inconsistent ThreeStage query order".into());
            }
            let span = rank * width..(rank + 1) * width;
            let mut row = [0; 80];
            let digest = if tree == 0 {
                let fiber = &opening.base_fibers[span];
                for (w, x) in row.iter_mut().zip(fiber) {
                    *w = x.0;
                }
                hash_leaf_gf64(tree as u64, index as u64, fiber)
            } else {
                let fiber = &stage.fibers[span];
                for (w, x) in row.chunks_exact_mut(5).zip(fiber) {
                    w.copy_from_slice(&x.0.map(|limb| limb.0));
                }
                hash_leaf_ext(tree as u64, index as u64, fiber)
            };
            for &draw in &order[start..end] {
                let width = if tree == 0 { 64 } else { 80 };
                for (j, &word) in row[..width].iter().enumerate() {
                    payloads[(draw << STRIDE) + payload(tree, j)] = word;
                }
            }
            leaves.push(Node { index, digest, end });
        }
        if end != DRAWS {
            return Err("missing ThreeStage payload".into());
        }
        expand(tree, &order, leaves, &opening.siblings, &mut paths[tree])?;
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
                let digest = bin_hash_node(tree as u64, level as u32 + 1, index as u64, &l, &r);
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
