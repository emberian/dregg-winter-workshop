// SPDX-License-Identifier: AGPL-3.0-or-later
//! Can the public verifier do the upper part of the shielded membership climb?
//!
//! Run `cargo run --offline --profile test -j2 -p dreggference-wire --example note_frontier`.
//! This is a plain Rust relation test. No circuit or vault consumes this format.
//! The snapshot must authenticate BOTH the root and its exact append count.
//! The tree alone cannot distinguish every length, particularly when a partial
//! subtree is supplied as one opaque root. The height and tree format must be
//! fixed by verifier policy or bound into the proof along with the ordered roots.
//!
//! A future circuit would keep the subtree selector and local path private and
//! derive the nullifier from the absolute index. Revealing the selector instead
//! would restrict sender anonymity to one subtree. Publishing all occupied roots
//! costs at most 2,048 bytes and requires no minimum batch or full last subtree.

use dreggference_wire::{
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf},
    pool5_joinsplit_evm::{evm_path_root, evm_quad_node, evm_tree_paths, EvmNote, Pool5HashMode},
    pool_spend::QuadStep,
};

type Digest = [u8; 32];
const DEPTH: usize = 16;
const MAX_GROUPS: usize = 64;
const HASH: Pool5HashMode = Pool5HashMode::Keccak256Evm;

#[derive(Copy, Clone)]
struct Snapshot {
    root: Digest,
    count: u64,
}

struct Frontier<'a> {
    snapshot: Snapshot,
    h: usize,
    roots: &'a [Digest],
}

impl<'a> Frontier<'a> {
    /// Verify only the public part. Short final groups use zero padding
    /// *inside* their supplied root. The known full root binds that padding.
    fn authenticate(
        depth: usize,
        snapshot: Snapshot,
        claimed_count: u64,
        h: usize,
        roots: &'a [Digest],
    ) -> Option<Self> {
        if depth > DEPTH
            || h > depth
            || claimed_count != snapshot.count
            || claimed_count == 0
            || claimed_count > 1u64 << (2 * depth)
            || roots.len() > MAX_GROUPS
            || claimed_count.div_ceil(1u64 << (2 * h)) != roots.len() as u64
        {
            return None;
        }
        let mut level = roots.to_vec();
        let mut empty = HASH.empty_root(h);
        for _ in h..depth {
            level.resize(level.len().next_multiple_of(4), empty);
            level = level
                .chunks_exact(4)
                .map(|c| evm_quad_node(&[c[0], c[1], c[2], c[3]]))
                .collect();
            empty = evm_quad_node(&[empty; 4]);
        }
        (level == [snapshot.root]).then_some(Self { snapshot, h, roots })
    }

    /// Model the private part. The path digits and the private selector fix
    /// the absolute index, including when two commitments or subtrees coincide.
    fn position(&self, cm: Digest, group: usize, local: u64, path: &[QuadStep]) -> Option<u64> {
        let root = self.roots.get(group)?;
        if path.len() != self.h || local >= 1u64 << (2 * self.h) {
            return None;
        }
        for (i, step) in path.iter().enumerate() {
            if u64::from(step.position) != (local >> (2 * i)) & 3 {
                return None;
            }
        }
        let absolute = ((group as u64) << (2 * self.h)) | local;
        (absolute < self.snapshot.count && evm_path_root(&cm, path) == *root).then_some(absolute)
    }
}

fn run(depth: usize, leaves: &[Digest], h: usize) {
    let count = leaves.len() as u64;
    let (root, paths) = evm_tree_paths(depth, leaves);
    if depth <= 4 {
        // Independent, fully materialized control at small depths.
        let mut full = leaves.to_vec();
        full.resize(1 << (2 * depth), [0; 32]);
        for _ in 0..depth {
            full = full
                .chunks_exact(4)
                .map(|c| evm_quad_node(&[c[0], c[1], c[2], c[3]]))
                .collect();
        }
        assert_eq!(full, [root]);
    }
    let snapshot = Snapshot { root, count };
    let width = 1usize << (2 * h);
    let roots: Vec<_> = leaves
        .chunks(width)
        .map(|block| evm_tree_paths(h, block).0)
        .collect();
    let check = |n, rs: &[Digest]| Frontier::authenticate(depth, snapshot, n, h, rs).is_some();
    if roots.len() > MAX_GROUPS {
        assert!(!check(count, &roots));
        return;
    }
    let frontier = Frontier::authenticate(depth, snapshot, count, h, &roots).unwrap();
    for (i, (&cm, path)) in leaves.iter().zip(&paths).enumerate() {
        let group = i / width;
        let local = (i % width) as u64;
        let short = &path[..h];
        let absolute = frontier.position(cm, group, local, short).unwrap();
        assert_eq!(absolute, i as u64);
        assert_eq!(
            pool5_nullifier(&KEY, &cm, absolute, &SCOPE),
            pool5_nullifier(&KEY, &cm, i as u64, &SCOPE)
        );
        assert!(frontier.position(cm, roots.len(), local, short).is_none());
        assert!(frontier.position(cm, group, width as u64, short).is_none());
        assert!(frontier.position(cm, group, local ^ 1, short).is_none());
        if h > 0 {
            let mut malformed = short.to_vec();
            malformed[0].position += 4;
            assert!(frontier.position(cm, group, local, &malformed).is_none());
            assert!(frontier.position(cm, group, local, &short[1..]).is_none());
        }
    }
    if leaves.len() % width != 0 {
        // Even a valid opening of a padded empty leaf must fail occupancy.
        let mut padded = leaves.to_vec();
        padded.push([0; 32]);
        let (same_root, padded_paths) = evm_tree_paths(depth, &padded);
        assert_eq!(same_root, root);
        assert!(frontier
            .position(
                [0; 32],
                leaves.len() / width,
                count % width as u64,
                &padded_paths[leaves.len()][..h]
            )
            .is_none());
    }
    assert!(!check(count + 1, &roots));
    assert!(!check(count - 1, &roots));
    assert!(!check(count, &roots[1..]));
    let mut bad = roots.clone();
    bad[0][0] ^= 1;
    assert!(!check(count, &bad));
    if roots.len() > 1 && roots[0] != roots[1] {
        bad.clone_from(&roots);
        bad.swap(0, 1);
        assert!(!check(count, &bad));
    }
    if depth == DEPTH {
        println!(
            "leaves={count} h={h} groups={} root_bytes={} private_node_hashes_per_input={h}",
            roots.len(),
            roots.len() * 32
        );
    }
}

// Deterministic fixture data only.
const KEY: Digest = [11; 32];
const SCOPE: Digest = [42; 32];

fn main() {
    let owner = pool5_owner_root(&pool5_pk_prf(&KEY), &[0; 32]);
    let leaves: Vec<_> = (1..=257)
        .map(|i| EvmNote::standard([0; 32], i, owner, [1; 24]).commitment())
        .collect();
    for n in [1, 3, 4, 5, 15, 16, 17, 63, 64, 65, 255, 256] {
        for h in 0..=4 {
            run(4, &leaves[..n], h);
        }
    }
    for (n, h) in [
        (1, 0),
        (64, 0),
        (65, 0),
        (65, 1),
        (256, 1),
        (257, 1),
        (257, 2),
        (257, 3),
        (257, 16),
    ] {
        run(DEPTH, &leaves[..n], h);
    }
    run(4, &[leaves[0]; 16], 1);
    // A perfect repeated-leaf tree reaches the last uint32 address without
    // allocating four billion leaves. The same path works at several cuts.
    let mut root = leaves[0];
    let mut path = Vec::new();
    for _ in 0..DEPTH {
        path.push(QuadStep {
            position: 3,
            siblings: [root; 3],
        });
        root = evm_quad_node(&[root; 4]);
    }
    let full = Snapshot {
        root,
        count: 1u64 << 32,
    };
    for h in 13..=DEPTH {
        let groups = 1usize << (2 * (DEPTH - h));
        let roots = vec![evm_path_root(&leaves[0], &path[..h]); groups];
        let frontier = Frontier::authenticate(DEPTH, full, full.count, h, &roots).unwrap();
        assert_eq!(
            frontier.position(leaves[0], groups - 1, (1u64 << (2 * h)) - 1, &path[..h]),
            Some(u64::from(u32::MAX))
        );
    }
    assert!(Frontier::authenticate(DEPTH, full, full.count, DEPTH + 1, &[root]).is_none());
    let empty = Snapshot {
        root: HASH.empty_root(DEPTH),
        count: 0,
    };
    assert!(Frontier::authenticate(DEPTH, empty, 0, 1, &[]).is_none());
    let overflow = Snapshot {
        count: (1u64 << 32) + 1,
        ..empty
    };
    assert!(
        Frontier::authenticate(DEPTH, overflow, overflow.count, DEPTH, &[empty.root; 2]).is_none()
    );
    println!("All frontier checks passed.");
}
