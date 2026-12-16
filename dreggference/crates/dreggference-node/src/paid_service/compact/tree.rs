//! Joint D12 opening for a funded note and the right edge of a dense pool.
//! The caller independently authenticates the deployment, root and count,
//! checks the nullifier and verifies the claim and spend statements. This
//! proof reconstructs their tree paths and the resulting commitment root.
//!
//! Encoding: little-endian funded index and count, then the last occupied
//! commitment if different from the funded position. In each level from
//! leaves upward, include occupied sibling subtrees in index order, once,
//! omitting both nodes already known and all deterministic empty subtrees.
//! No input-supplied directions, counts of siblings or allocation lengths.
use dreggference_sdk::dreggfi_router::ChainShieldedPool;
use dreggference_wire::{
    pool5::{POOL5_QUAD_DEPTH as DEPTH, POOL5_QUAD_ZERO_HASHES as EMPTY},
    pool_spend::{quad_node_hash, QuadStep},
};

type Word = [u8; 32];
const CAPACITY: u32 = 1 << (2 * DEPTH);
const MAX_APPENDS: usize = 5;
const HEADER: usize = 8;
// At most two separate paths for the lower levels, two siblings in
// their common top row, and one rightmost leaf.
pub const MAX_WITNESS_BYTES: usize = HEADER + (6 * (DEPTH - 1) + 2 + 1) * 32;

/// Reject non-canonical aliases before the tree hash masks each
/// direction to two bits. This checks the exact D12 index.
pub fn check_path(leaf: Word, index: u32, root: Word, path: &[QuadStep]) -> Result<(), String> {
    if index >= CAPACITY
        || leaf == EMPTY[0]
        || path.len() != DEPTH
        || path
            .iter()
            .enumerate()
            .any(|(level, step)| step.position != ((index >> (level * 2)) & 3) as u8)
        || dreggference_wire::pool_spend::quad_path_root(&leaf, path) != root
    {
        return Err("invalid D12 path or position".into());
    }
    Ok(())
}

/// A positive claim appends one or two notes. The spend always appends
/// three more, even when all three have zero face value.
pub fn check_room(first: u32, refund: bool) -> Result<(), String> {
    if first > CAPACITY - 4 - u32::from(refund) {
        return Err("no room for claim and withdrawal".into());
    }
    Ok(())
}

pub fn witness_for_pool(pool: &ChainShieldedPool, index: u32) -> Result<Vec<u8>, String> {
    let tree = pool.tree();
    let first = tree.len();
    if tree.depth() != DEPTH || index >= first || first > CAPACITY {
        return Err("expected a funded index in a D12 pool".into());
    }
    let last = first - 1;
    let (funded, _) = tree.opening(index).ok_or("missing funded path")?;
    let (edge, _) = tree.opening(last).ok_or("missing edge path")?;
    let mut out = Vec::with_capacity(MAX_WITNESS_BYTES);
    out.extend(index.to_le_bytes());
    out.extend(first.to_le_bytes());
    if index != last {
        out.extend(
            pool.leaf_commitment(last.into())
                .ok_or("missing edge commitment")?,
        );
    }
    for level in 0..DEPTH {
        let left = index >> (2 * level);
        let right = last >> (2 * level);
        let mut emit = |node: u32, step: &QuadStep| {
            // The placeholder is never emitted. Either of the two opened
            // children can be the selected child when the paths meet.
            for (i, hash) in step.children(&[0; 32]).iter().enumerate() {
                let child = (node & !3) + i as u32;
                if child < right && child != left {
                    out.extend_from_slice(hash);
                }
            }
        };
        emit(left, &funded[level]);
        if left >> 2 != right >> 2 {
            emit(right, &edge[level]);
        }
    }
    debug_assert!(out.len() <= MAX_WITNESS_BYTES);
    Ok(out)
}

fn step(row: &[Word; 4], position: u32) -> QuadStep {
    let selected = (position & 3) as usize;
    QuadStep {
        position: selected as u8,
        siblings: std::array::from_fn(|i| row[i + usize::from(i >= selected)]),
    }
}

// Each row contains up to seven known children across all its parents.
// Compact them in place after hashing, retaining both versions of each node.
#[derive(Clone, Copy)]
struct Node {
    index: u32,
    before: Word,
    after: Word,
}

fn take(bytes: &mut &[u8]) -> Result<Word, String> {
    let (word, rest) = bytes.split_at_checked(32).ok_or("short D12 witness")?;
    *bytes = rest;
    Ok(word.try_into().unwrap())
}

/// The first path opens the original note under `root`. Each subsequent
/// path opens the corresponding nonzero commitment under the returned root.
/// Verify once with only the settlement outputs for the spend input, then
/// again with those outputs followed by all three spend commitments.
#[allow(clippy::type_complexity)]
pub fn verify(
    bytes: &[u8],
    leaf: Word,
    index: u32,
    first: u32,
    root: Word,
    appended: &[Word],
) -> Result<(Vec<QuadStep>, Vec<Vec<QuadStep>>, Word), String> {
    if index >= first
        || first > CAPACITY
        || leaf == EMPTY[0]
        || root == [0; 32]
        || appended.len() > MAX_APPENDS
        || appended.len() > (CAPACITY - first) as usize
        || appended.contains(&EMPTY[0])
    {
        return Err("invalid D12 membership or append interval".into());
    }
    if !(HEADER..=MAX_WITNESS_BYTES).contains(&bytes.len())
        || (bytes.len() - HEADER) % 32 != 0
        || bytes[..4] != index.to_le_bytes()
        || bytes[4..HEADER] != first.to_le_bytes()
    {
        return Err("wrong D12 opening coordinates or length".into());
    }
    let mut input = &bytes[HEADER..];
    let mut nodes = [Node {
        index,
        before: leaf,
        after: leaf,
    }; 2 + MAX_APPENDS];
    let mut len = 1;
    let last = first - 1;
    if index != last {
        let edge = take(&mut input)?;
        if edge == EMPTY[0] {
            return Err("missing rightmost commitment".into());
        }
        nodes[len] = Node {
            index: last,
            before: edge,
            after: edge,
        };
        len += 1;
    }
    for (offset, &after) in appended.iter().enumerate() {
        nodes[len] = Node {
            index: first + offset as u32,
            before: EMPTY[0],
            after,
        };
        len += 1;
    }
    let mut original = Vec::with_capacity(DEPTH);
    let mut paths: Vec<_> = appended.iter().map(|_| Vec::with_capacity(DEPTH)).collect();
    for (level, &empty) in EMPTY[..DEPTH].iter().enumerate() {
        let shift = 2 * level;
        let right = last >> shift;
        let mut cursor = 0;
        let mut parents = 0;
        while cursor < len {
            let parent = nodes[cursor].index >> 2;
            let mut before = [empty; 4];
            let mut after = before;
            for i in 0..4 {
                let child = 4 * parent + i as u32;
                if cursor < len && nodes[cursor].index == child {
                    before[i] = nodes[cursor].before;
                    after[i] = nodes[cursor].after;
                    cursor += 1;
                } else if child < right {
                    let hash = take(&mut input)?;
                    if hash == empty {
                        return Err("empty subtree in occupied D12 prefix".into());
                    }
                    before[i] = hash;
                    after[i] = hash;
                }
            }
            if index >> (shift + 2) == parent {
                original.push(step(&before, index >> shift));
            }
            for (offset, path) in paths.iter_mut().enumerate() {
                let pos = (first + offset as u32) >> shift;
                if pos >> 2 == parent {
                    path.push(step(&after, pos));
                }
            }
            let old = quad_node_hash(&before);
            let new = if before == after {
                old
            } else {
                quad_node_hash(&after)
            };
            nodes[parents] = Node {
                index: parent,
                before: old,
                after: new,
            };
            parents += 1;
        }
        len = parents;
    }
    if !input.is_empty() || len != 1 || nodes[0].before != root {
        return Err("D12 witness disagrees with the funded root".into());
    }
    Ok((original, paths, nodes[0].after))
}
#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::dreggfi_router::ChainDomain;
    use dreggference_wire::{
        pool5::{DrgPool5Note, Pool5SpendPublic},
        pool_spend::quad_path_root,
    };

    fn pool_at(depth: usize) -> ChainShieldedPool {
        ChainShieldedPool::new(
            ChainDomain::Solana {
                program_id: [1; 32],
                cluster_genesis: [2; 32],
                pool_id: [3; 32],
            },
            depth,
        )
        .unwrap()
    }

    fn note(i: u32) -> DrgPool5Note {
        DrgPool5Note::standard([9; 32], u64::from(i) + 1, [7; 32], [8; 24])
    }

    #[test]
    fn ordered_claim_then_spend_matches_real_pool_paths_across_carries() {
        let mut pool = pool_at(DEPTH);
        let appended = [610, 611, 612, 613, 614].map(|i| note(i).commitment());
        for first in [
            1, 2, 3, 4, 5, 12, 14, 15, 16, 17, 61, 63, 64, 65, 252, 255, 256, 257,
        ] {
            while pool.tree().len() < first {
                pool.deposit_note(note(pool.tree().len())).unwrap();
            }
            let root = pool.current_root();
            for count in [1, 2] {
                let mut host = pool.clone();
                for i in 0..count {
                    host.deposit_note(note(610 + i as u32)).unwrap();
                }
                let claim_root = host.current_root();
                let spend = Pool5SpendPublic {
                    pool_root: claim_root,
                    pool_scope: host.pool_scope(),
                    nf0: [3; 32],
                    nf1: [4; 32],
                    cm_out: appended[count..count + 3].try_into().unwrap(),
                    pub_asset: [9; 32],
                    pub_out: 1,
                    binding: [2; 32],
                };
                // This is the exact tree update after verification. No
                // payment or proof-verification claim follows from it.
                let (_, final_root) = host.apply_spend_transition(&spend).unwrap();
                for index in [0, first / 2, first - 1] {
                    let leaf = pool.leaf_commitment(index.into()).unwrap();
                    let proof = witness_for_pool(&pool, index).unwrap();
                    let (prior, _, same) = verify(&proof, leaf, index, first, root, &[]).unwrap();
                    assert_eq!(same, root);
                    assert_eq!((prior, root), host.tree().opening_at(index, first).unwrap());
                    for (n, expected) in [(count, claim_root), (count + 3, final_root)] {
                        let (_, paths, derived) =
                            verify(&proof, leaf, index, first, root, &appended[..n]).unwrap();
                        assert_eq!(derived, expected);
                        assert_eq!(paths.len(), n);
                        for (offset, path) in paths.into_iter().enumerate() {
                            assert_eq!(quad_path_root(&appended[offset], &path), expected);
                            assert_eq!(
                                (path, expected),
                                host.tree()
                                    .opening_at(first + offset as u32, first + n as u32)
                                    .unwrap()
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn substitutions_and_stale_coordinates_fail() {
        let mut pool = pool_at(DEPTH);
        assert!(witness_for_pool(&pool, 0).is_err());
        let mut short = pool_at(DEPTH - 1);
        short.deposit_note(note(0)).unwrap();
        assert!(witness_for_pool(&short, 0).is_err());
        for i in 0..31 {
            pool.deposit_note(note(i)).unwrap();
        }
        let first = pool.tree().len();
        let index = 6;
        let root = pool.current_root();
        let leaf = pool.leaf_commitment(index.into()).unwrap();
        assert!(witness_for_pool(&pool, first).is_err());
        let proof = witness_for_pool(&pool, index).unwrap();
        let check = |data: &[u8]| verify(data, leaf, index, first, root, &[]);
        check(&proof).unwrap();
        for pos in [0, 4].into_iter().chain((HEADER..proof.len()).step_by(32)) {
            let mut changed = proof.clone();
            changed[pos] ^= 1;
            assert!(check(&changed).is_err());
        }
        for cut in [0, HEADER - 1, proof.len() - 1, proof.len() - 32] {
            assert!(check(&proof[..cut]).is_err());
        }
        for extra in [1, 32, MAX_WITNESS_BYTES] {
            let mut longer = proof.clone();
            longer.resize(proof.len() + extra, 0);
            assert!(check(&longer).is_err());
        }
        assert!(verify(&proof, [0; 32], index, first, root, &[]).is_err());
        assert!(verify(&proof, note(4).commitment(), index, first, root, &[]).is_err());
        assert!(verify(&proof, leaf, index, first, root, &[[0; 32]]).is_err());
        assert!(verify(&proof, leaf, index, first, root, &[leaf; MAX_APPENDS + 1]).is_err());
        let mut moved = proof.clone();
        moved[..4].copy_from_slice(&(index + 1).to_le_bytes());
        assert!(verify(&moved, leaf, index + 1, first, root, &[]).is_err());
        moved[..4].copy_from_slice(&index.to_le_bytes());
        moved[4..HEADER].copy_from_slice(&(first + 1).to_le_bytes());
        assert!(verify(&moved, leaf, index, first + 1, root, &[]).is_err());
        pool.deposit_note(note(31)).unwrap();
        pool.deposit_note(note(32)).unwrap();
        assert!(verify(&proof, leaf, index, first, pool.current_root(), &[]).is_err());
        assert!(verify(&proof, leaf, index, pool.tree().len(), root, &[]).is_err());
        let mut pair = [note(31).commitment(), note(32).commitment()];
        let ordered = verify(&proof, leaf, index, first, root, &pair).unwrap().2;
        assert_eq!(ordered, pool.current_root());
        pair.reverse();
        assert_ne!(
            verify(&proof, leaf, index, first, root, &pair).unwrap().2,
            ordered
        );
    }

    #[test]
    fn full_d12_tree_hits_exact_bound_and_cannot_wrap() {
        // A perfect tree of identical leaves has one independently known
        // hash per level. Exercise all 24 index bits without 2^24 inserts.
        let leaf = note(0).commitment();
        let mut hash = leaf;
        let mut witness = Vec::from(0u32.to_le_bytes());
        witness.extend(CAPACITY.to_le_bytes());
        witness.extend(leaf);
        for level in 0..DEPTH {
            for _ in 0..if level + 1 == DEPTH { 2 } else { 6 } {
                witness.extend(hash);
            }
            hash = quad_node_hash(&[hash; 4]);
        }
        assert_eq!(witness.len(), MAX_WITNESS_BYTES);
        let (path, _, root) = verify(&witness, leaf, 0, CAPACITY, hash, &[]).unwrap();
        assert_eq!(quad_path_root(&leaf, &path), root);
        assert!(verify(&witness, leaf, 0, CAPACITY, hash, &[leaf]).is_err());
        assert!(verify(&witness, leaf, 0, u32::MAX, hash, &[]).is_err());
        assert!(verify(&witness, leaf, CAPACITY, CAPACITY, hash, &[]).is_err());
    }
}
