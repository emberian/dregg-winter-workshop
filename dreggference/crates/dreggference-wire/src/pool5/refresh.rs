// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared, allocation-free membership updates for the depth-12 Pool5 tree.
//!
//! Authenticate both snapshots separately, including the deployment, count,
//! canonical history and freshness. A mirror serves one hash list per interval
//! without learning which old leaf the wallet holds. This does not establish
//! ownership, non-consumption, availability or finality. New leaves need an
//! initial opening. A proof already bound to an old root still names that root.
//! For a delayed spend, [`Pool5State::check_spend_root`] instead authenticates
//! that exact old root as a padded prefix of a retained on-chain snapshot.

use super::{Pool5State, POOL5_QUAD_DEPTH as DEPTH, POOL5_QUAD_ZERO_HASHES};
use crate::pool_spend::{quad_node_hash, quad_path_root, QuadStep};

/// Up to three 32-byte hashes per level. Both counts determine the layout.
pub const MAX_UPDATE_BYTES: usize = 3 * 32 * DEPTH;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub scope: [u8; 32],
    pub count: u32,
    pub root: [u8; 32],
}

impl Snapshot {
    /// Project a nonempty pool at its current tip. The host must authenticate
    /// the program, account and bank before using these fields as a pin.
    pub fn from_pool<D: AsRef<[u8]>>(
        pool: &Pool5State<D>,
        program: &[u8; 32],
    ) -> Result<Self, RefreshError> {
        if usize::from(pool.depth()) != DEPTH || pool.next_leaf_index() == 0 {
            return Err(RefreshError::InvalidSnapshot);
        }
        Ok(Self {
            scope: pool.pool_scope(program),
            count: pool.next_leaf_index(),
            root: pool.current_root(),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefreshError {
    InvalidSnapshot,
    DifferentScope,
    InvalidInterval,
    InvalidOpening,
    WrongLength,
    OldRootMismatch,
    NewRootMismatch,
}

// At each level only the parent of old leaf n-1 can contain both old
// and appended leaves. Send each child intersecting [n,m) that could
// be a sibling of an old leaf. Child zero either is unchanged or holds
// every old leaf under that parent, so at most three hashes are sent.
fn changes(n: u32, m: u32, level: usize) -> impl Iterator<Item = usize> {
    let width = 1u32 << (2 * level);
    let base = ((n - 1) / (4 * width)) * (4 * width);
    (1..4).filter(move |&child| {
        let start = base + child as u32 * width;
        start < m && start + width > n
    })
}

/// Exact length in bytes of the public update. Pin the snapshots out of band.
pub fn update_len(old: Snapshot, new: Snapshot) -> Result<usize, RefreshError> {
    if old.scope != new.scope {
        return Err(RefreshError::DifferentScope);
    }
    if old.scope == [0; 32] || old.root == [0; 32] || new.root == [0; 32] {
        return Err(RefreshError::InvalidSnapshot);
    }
    if old.count == 0 || old.count >= new.count || new.count > 1 << (2 * DEPTH) {
        return Err(RefreshError::InvalidInterval);
    }
    Ok((0..DEPTH)
        .map(|l| 32 * changes(old.count, new.count, l).count())
        .sum())
}

fn checked_path<'p>(
    leaf: &[u8; 32],
    index: u32,
    path: &'p [QuadStep],
) -> Result<&'p [QuadStep; DEPTH], RefreshError> {
    if *leaf == [0; 32]
        || path.len() != DEPTH
        || path
            .iter()
            .enumerate()
            .any(|(l, s)| u32::from(s.position) != (index >> (2 * l)) & 3)
    {
        return Err(RefreshError::InvalidOpening);
    }
    path.try_into().map_err(|_| RefreshError::InvalidOpening)
}

/// Encode the shared update from the **new** opening of leaf `old.count - 1`.
/// The result is a concatenation of hashes, from leaves to root, then in
/// child order at each level. Send only the returned prefix of `out`.
/// The buffer is unchanged on error.
pub fn publish(
    old: Snapshot,
    new: Snapshot,
    last_old_leaf: [u8; 32],
    path_at_new: &[QuadStep],
    out: &mut [u8],
) -> Result<usize, RefreshError> {
    let len = update_len(old, new)?;
    if out.len() < len {
        return Err(RefreshError::WrongLength);
    }
    let path = checked_path(&last_old_leaf, old.count - 1, path_at_new)?;
    let mut encoded = [0u8; MAX_UPDATE_BYTES];
    let mut offset = 0;
    verify_boundary(last_old_leaf, old.root, new.root, |l, current| {
        let step = path[l];
        let row = step.children(current);
        for k in changes(old.count, new.count, l) {
            encoded[offset..offset + 32].copy_from_slice(&row[k]);
            offset += 32;
        }
        step
    })?;
    out[..len].copy_from_slice(&encoded[..len]);
    Ok(len)
}

// Both the mirror and the ledger fold the same boundary path. The ledger
// decodes one row at a time, without a heap allocation or full path copy.
fn verify_boundary(
    last_old_leaf: [u8; 32],
    old_root: [u8; 32],
    new_root: [u8; 32],
    mut step_at: impl FnMut(usize, &[u8; 32]) -> QuadStep,
) -> Result<(), RefreshError> {
    let mut prior = last_old_leaf;
    let mut current = last_old_leaf;
    for (l, zero) in POOL5_QUAD_ZERO_HASHES[..DEPTH].iter().enumerate() {
        let step = step_at(l, &current);
        let mut row = step.children(&current);
        current = quad_node_hash(&row);
        // Left siblings are unchanged. Replace the boundary subtree and
        // clear later siblings to recover the padded prefix at every level.
        let pos = usize::from(step.position);
        row[pos] = prior;
        row[pos + 1..].fill(*zero);
        prior = quad_node_hash(&row);
    }
    if prior != old_root {
        return Err(RefreshError::OldRootMismatch);
    }
    if current != new_root {
        return Err(RefreshError::NewRootMismatch);
    }
    Ok(())
}

/// Optional spend suffix. Two u32 LE counts (old, anchor), the commitment
/// at old − 1, then its 12 rows of three siblings in the anchor tree.
/// Positions are derived from the public count, never from the spent leaf.
pub const PREFIX_PROOF_BYTES: usize = 8 + 32 + MAX_UPDATE_BYTES;

/// Split an ordinary single-root instruction from its optional suffix.
pub fn split_spend_body(body: &[u8], width: usize) -> Option<(&[u8], &[u8])> {
    let suffix = body.get(width..)?;
    (suffix.is_empty() || suffix.len() == PREFIX_PROOF_BYTES).then(|| body.split_at(width))
}

/// RFQ can have distinct roots. An extended body adds a nonzero mask
/// (bit 0 for A, bit 1 for B), then the selected witnesses in leg order.
pub fn split_rfq_body(body: &[u8]) -> Option<(&[u8], [&[u8]; 2])> {
    let width = 8 + 2 * super::ExecutePool5JoinSplitArgs::BODY_LEN;
    let base = body.get(..width)?;
    let Some((&mask, proofs)) = body[width..].split_first() else {
        return Some((base, [&[], &[]]));
    };
    let pair = match mask {
        1 if proofs.len() == PREFIX_PROOF_BYTES => [proofs, &[][..]],
        2 if proofs.len() == PREFIX_PROOF_BYTES => [&[][..], proofs],
        3 if proofs.len() == 2 * PREFIX_PROOF_BYTES => {
            let (a, b) = proofs.split_at(PREFIX_PROOF_BYTES);
            [a, b]
        }
        _ => return None,
    };
    Some((base, pair))
}

impl<D: AsRef<[u8]>> Pool5State<D> {
    // Check both ring ages before modular indexing. Never accept a slot
    // recycled for a different count, even if supplied with its new hash.
    fn prefix_anchor(&self, count: u32) -> Option<[u8; 32]> {
        use crate::anon_pool::{CHECKPOINT_INTERVAL, CHECKPOINT_ROOTS_CAP};
        let tip = self.next_leaf_index();
        if count == 0 || count > tip {
            return None;
        }
        if tip - count < super::POOL5_RECENT_ROOTS_CAP as u32 {
            return Some(*self.recent_root_at(Self::root_slot(count)));
        }
        let checkpoint = count / CHECKPOINT_INTERVAL;
        if count % CHECKPOINT_INTERVAL == 0
            && tip / CHECKPOINT_INTERVAL - checkpoint < CHECKPOINT_ROOTS_CAP as u32
        {
            return Some(*self.checkpoint_root_at(Self::checkpoint_slot(checkpoint)));
        }
        None
    }

    /// Verify a spend's exact statement root against this authenticated
    /// pool, without promoting the root into either ring. An absent suffix
    /// retains the ordinary root check. A supplied suffix must always verify.
    pub fn check_spend_root(&self, root: &[u8; 32], suffix: &[u8]) -> Result<(), RefreshError> {
        if suffix.is_empty() {
            return self
                .is_known_root(root)
                .then_some(())
                .ok_or(RefreshError::OldRootMismatch);
        }
        if suffix.len() != PREFIX_PROOF_BYTES {
            return Err(RefreshError::WrongLength);
        }
        let old = u32::from_le_bytes(suffix[..4].try_into().unwrap());
        let anchor = u32::from_le_bytes(suffix[4..8].try_into().unwrap());
        if self.depth() as usize != DEPTH || old == 0 || old >= anchor || anchor > self.capacity() {
            return Err(RefreshError::InvalidInterval);
        }
        let tip = self
            .prefix_anchor(anchor)
            .ok_or(RefreshError::InvalidSnapshot)?;
        let leaf = suffix[8..40].try_into().unwrap();
        if leaf == [0; 32] || *root == [0; 32] || tip == [0; 32] {
            return Err(RefreshError::InvalidOpening);
        }
        verify_boundary(leaf, *root, tip, |l, _| QuadStep {
            position: (((old - 1) >> (2 * l)) & 3) as u8,
            siblings: core::array::from_fn(|i| {
                let start = 40 + (l * 3 + i) * 32;
                suffix[start..start + 32].try_into().unwrap()
            }),
        })
    }
}

#[cfg(feature = "alloc")]
impl super::SparsePool5Tree {
    /// Build a delayed-spend suffix from public appends only. Prefer a
    /// checkpoint for its longer lifetime. The caller supplies the count
    /// captured with the original proof, never the private input index.
    pub fn prefix_proof(
        &self,
        old: u32,
        old_root: &[u8; 32],
    ) -> Result<[u8; PREFIX_PROOF_BYTES], RefreshError> {
        use crate::anon_pool::CHECKPOINT_INTERVAL;
        if self.depth() != DEPTH || old == 0 || old >= self.len() {
            return Err(RefreshError::InvalidInterval);
        }
        let checkpoint = self.len() / CHECKPOINT_INTERVAL * CHECKPOINT_INTERVAL;
        let anchor = if checkpoint > old {
            checkpoint
        } else {
            self.len()
        };
        let (path, tip) = self
            .opening_at(old - 1, anchor)
            .ok_or(RefreshError::InvalidOpening)?;
        let leaf = self.0.node(0, u64::from(old) - 1);
        verify_boundary(leaf, *old_root, tip, |l, _| path[l])?;
        let mut out = [0; PREFIX_PROOF_BYTES];
        out[..4].copy_from_slice(&old.to_le_bytes());
        out[4..8].copy_from_slice(&anchor.to_le_bytes());
        out[8..40].copy_from_slice(&leaf);
        for (dst, hash) in out[40..]
            .chunks_exact_mut(32)
            .zip(path.iter().flat_map(|s| &s.siblings))
        {
            dst.copy_from_slice(hash);
        }
        Ok(out)
    }
}

/// Verify the saved path, apply an untrusted public update and verify the
/// result. Retain the original until the new snapshot and path commit
/// together. A successful check covers only this leaf, since the update
/// may contain hashes relevant solely to other branches.
pub fn refresh(
    old: Snapshot,
    new: Snapshot,
    index: u32,
    leaf: [u8; 32],
    prior: &[QuadStep],
    update: &[u8],
) -> Result<[QuadStep; DEPTH], RefreshError> {
    if update_len(old, new)? != update.len() {
        return Err(RefreshError::WrongLength);
    }
    if index >= old.count {
        return Err(RefreshError::InvalidOpening);
    }
    let mut path = *checked_path(&leaf, index, prior)?;
    if quad_path_root(&leaf, &path) != old.root {
        return Err(RefreshError::OldRootMismatch);
    }
    let mut hashes = update.chunks_exact(32);
    for (l, step) in path.iter_mut().enumerate() {
        let pos = usize::from(step.position);
        let shift = 2 * (l + 1);
        let same_parent = (index >> shift) == ((old.count - 1) >> shift);
        for k in changes(old.count, new.count, l) {
            let hash = hashes.next().ok_or(RefreshError::WrongLength)?;
            if same_parent && k != pos {
                step.siblings[k - usize::from(k > pos)].copy_from_slice(hash);
            }
        }
    }
    if quad_path_root(&leaf, &path) != new.root {
        return Err(RefreshError::NewRootMismatch);
    }
    Ok(path)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::super::{Pool5Params, SparsePool5Tree};
    use super::*;

    fn leaf(index: u32) -> [u8; 32] {
        let mut cm = [17; 32];
        cm[..4].copy_from_slice(&index.to_le_bytes());
        cm
    }
    fn pin(tree: &SparsePool5Tree, count: u32) -> Snapshot {
        Snapshot {
            scope: [1; 32],
            count,
            root: tree.opening_at(0, count).unwrap().1,
        }
    }

    #[test]
    fn all_old_leaves_share_one_update() {
        let mut tree = SparsePool5Tree::new(DEPTH).unwrap();
        for i in 0..512 {
            tree.insert(leaf(i)).unwrap();
        }
        for n in (1..=16).chain([31, 63, 64, 65, 127, 128, 255, 256, 257]) {
            for m in [n + 1, n + 17, 512] {
                let (old, new) = (pin(&tree, n), pin(&tree, m));
                let mut out = [0; MAX_UPDATE_BYTES];
                let path = tree.opening_at(n - 1, m).unwrap().0;
                let bytes = publish(old, new, leaf(n - 1), &path, &mut out).unwrap();
                assert_eq!(bytes, update_len(old, new).unwrap());
                if n == 64 && m == 65 {
                    assert_eq!(bytes, 32);
                }
                for i in 0..n {
                    let prior = tree.opening_at(i, n).unwrap().0;
                    let want = tree.opening_at(i, m).unwrap().0;
                    let got = refresh(old, new, i, leaf(i), &prior, &out[..bytes]).unwrap();
                    assert_eq!(&got[..], &want[..]);
                }
            }
        }
    }

    #[test]
    fn refuse_malformed_updates_and_diverging_history() {
        let mut tree = SparsePool5Tree::new(DEPTH).unwrap();
        for i in 0..65 {
            tree.insert(leaf(i)).unwrap();
        }
        let old = pin(&tree, 64);
        let new = pin(&tree, 65);
        let edge = tree.opening(63).unwrap().0;
        let mut packet = [0; 32];
        let fork = Snapshot {
            root: [5; 32],
            ..old
        };
        assert_eq!(
            publish(fork, new, leaf(63), &edge, &mut packet),
            Err(RefreshError::OldRootMismatch)
        );
        assert_eq!(
            publish(
                old,
                Snapshot {
                    root: [3; 32],
                    ..new
                },
                leaf(63),
                &edge,
                &mut packet
            ),
            Err(RefreshError::NewRootMismatch)
        );
        assert_eq!(packet, [0; 32]);
        assert_eq!(
            publish(old, new, leaf(63), &edge, &mut packet[..31]),
            Err(RefreshError::WrongLength)
        );
        publish(old, new, leaf(63), &edge, &mut packet).unwrap();
        let prior = tree.opening_at(7, 64).unwrap().0;
        let apply = |p: &[QuadStep], b: &[u8]| refresh(old, new, 7, leaf(7), p, b);
        let mut bad = packet;
        bad[0] ^= 1;
        assert_eq!(apply(&prior, &bad), Err(RefreshError::NewRootMismatch));
        assert_eq!(apply(&prior, &packet[..31]), Err(RefreshError::WrongLength));
        assert_eq!(apply(&prior, &[0; 64]), Err(RefreshError::WrongLength));
        assert_eq!(
            apply(&prior[..11], &packet),
            Err(RefreshError::InvalidOpening)
        );
        let mut malformed = prior.clone();
        malformed[1].position |= 4;
        assert_eq!(
            apply(&malformed, &packet),
            Err(RefreshError::InvalidOpening)
        );
        assert_eq!(
            refresh(old, new, 64, leaf(64), &prior, &packet),
            Err(RefreshError::InvalidOpening)
        );
        assert_eq!(
            refresh(fork, new, 7, leaf(7), &prior, &packet),
            Err(RefreshError::OldRootMismatch)
        );
        assert_eq!(
            update_len(
                old,
                Snapshot {
                    scope: [2; 32],
                    ..new
                }
            ),
            Err(RefreshError::DifferentScope)
        );
        assert_eq!(update_len(new, old), Err(RefreshError::InvalidInterval));
        assert_eq!(update_len(old, old), Err(RefreshError::InvalidInterval));
        assert_eq!(
            update_len(Snapshot { count: 0, ..old }, new),
            Err(RefreshError::InvalidInterval)
        );
        assert_eq!(
            update_len(
                old,
                Snapshot {
                    count: (1 << 24) + 1,
                    ..new
                }
            ),
            Err(RefreshError::InvalidInterval)
        );
        assert!(apply(&prior, &packet).is_ok());
    }

    #[test]
    fn maximum_payload_at_capacity() {
        // Every level has three new siblings when a single leaf grows to capacity.
        let mut tree = SparsePool5Tree::new(DEPTH).unwrap();
        tree.insert(leaf(0)).unwrap();
        let prior = tree.opening(0).unwrap().0;
        let target = [QuadStep {
            position: 0,
            siblings: [[8; 32], [9; 32], [10; 32]],
        }; DEPTH];
        let old = pin(&tree, 1);
        let new = Snapshot {
            root: quad_path_root(&leaf(0), &target),
            count: 1 << 24,
            ..old
        };
        let mut packet = [0; MAX_UPDATE_BYTES];
        assert_eq!(
            publish(old, new, leaf(0), &target, &mut packet),
            Ok(MAX_UPDATE_BYTES)
        );
        assert_eq!(refresh(old, new, 0, leaf(0), &prior, &packet), Ok(target));
    }

    #[test]
    fn refresh_after_old_checkpoint_leaves_the_pool_ring() {
        let mut host = Pool5State::new_boxed(&Pool5Params {
            pool_id: [3; 32],
            cluster_genesis: [2; 32],
            verifier_program: [4; 32],
            spend_vk_digest: [6; 32],
            coreceipt_fill_vk_digest: [7; 32],
            payword_vk_digest: [5; 32],
            joinsplit_vk_digest: [8; 32],
            association_vk_digest: [9; 32],
            depth: 12,
            bump: 1,
            min_security_tier: 1,
        })
        .unwrap();
        let program = [1; 32];
        let mut tree = SparsePool5Tree::new(DEPTH).unwrap();
        assert_eq!(
            Snapshot::from_pool(&host, &program),
            Err(RefreshError::InvalidSnapshot)
        );
        for i in 0..64 {
            assert_eq!(
                host.insert_leaf(leaf(i)).unwrap(),
                tree.insert(leaf(i)).unwrap()
            );
        }
        let first = pin(&tree, 1);
        let stale = tree.prefix_proof(1, &first.root).unwrap();
        host.check_spend_root(&first.root, &stale).unwrap();
        let old = Snapshot::from_pool(&host, &program).unwrap();
        let prior = tree.opening(13).unwrap().0;
        for i in 64..4160 {
            assert_eq!(
                host.insert_leaf(leaf(i)).unwrap(),
                tree.insert(leaf(i)).unwrap()
            );
        }
        let new = Snapshot::from_pool(&host, &program).unwrap();
        assert!(!host.is_known_root(&old.root));
        // Slot 64 now holds 4160. A certificate for the displaced
        // checkpoint is stale, but a fresh one can rescue the same proof.
        assert_eq!(
            host.check_spend_root(&first.root, &stale),
            Err(RefreshError::InvalidSnapshot)
        );
        assert!(host.check_spend_root(&old.root, &[]).is_err());
        let proof = tree.prefix_proof(old.count, &old.root).unwrap();
        host.check_spend_root(&old.root, &proof).unwrap();
        assert!(!host.is_known_root(&old.root));
        assert!(host.check_spend_root(&first.root, &proof).is_err());
        assert!(host.check_spend_root(&old.root, &proof[1..]).is_err());
        for offset in [0, 4, 8, 40, PREFIX_PROOF_BYTES - 1] {
            let mut changed = proof;
            changed[offset] ^= 1;
            assert!(host.check_spend_root(&old.root, &changed).is_err());
        }
        let mut packet = [0; MAX_UPDATE_BYTES];
        let bytes = publish(
            old,
            new,
            leaf(63),
            &tree.opening(63).unwrap().0,
            &mut packet,
        )
        .unwrap();
        let path = refresh(old, new, 13, leaf(13), &prior, &packet[..bytes]).unwrap();
        assert_eq!(&path[..], &tree.opening(13).unwrap().0[..]);
        // The anchor survives leaving the fast ring. Exercise the long
        // checkpoint path and a non-aligned boundary in the live tree.
        for i in 4160..4400 {
            host.insert_leaf(leaf(i)).unwrap();
            tree.insert(leaf(i)).unwrap();
        }
        host.check_spend_root(&old.root, &proof).unwrap();
        for n in [1, 2, 3, 4, 21, 63, 65, 4095, 4097, 4399] {
            let root = pin(&tree, n).root;
            let p = tree.prefix_proof(n, &root).unwrap();
            host.check_spend_root(&root, &p).unwrap();
            assert!(tree.prefix_proof(n, &[3; 32]).is_err());
        }
    }
}
