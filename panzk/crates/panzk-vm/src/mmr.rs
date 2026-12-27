//! Merkle Mountain Range accumulator for `NecessityState.tct_root`, mirroring
//! `PanZk/Layerless/Mmr.lean`.
//!
//! A full node keeps only the peaks ([`MmrPeaks`]): one per set bit of the leaf count. A note
//! owner keeps an [`MmrWitness`] for its commitment and rolls it forward with
//! [`MmrWitness::extend_with_appends`], using only the commitments later blocks publish: no full
//! node is asked for fresh siblings, so nothing about which note is being refreshed, or when,
//! leaves the client (`mmrAppend_extends_witness_locally`).
//!
//! Correspondence with the Lean model:
//! * [`hash_mmr_node`] is `HN`, [`bag_peaks`] is `HB` applied to `(size, peaks newest first)`;
//!   both encodings are fixed-width, so a collision of either hash is a collision of
//!   `TurboSHAKE256` on distinct inputs.
//! * [`MmrPeaks`] stores peaks oldest first (a `Vec` grows at the newest end); Lean's `peaks` is
//!   the same list reversed, and `rank = len - 1 - peak_index`.
//! * [`MmrWitness::path`] is bottom-up; Lean's `path` is the same list reversed (top first). The
//!   flag is `true` when the sibling is the right child.

use dsig_field::keccak::{DIGEST_BYTES, turboshake256};

use crate::sorted_gap_nft::Digest50;

mod snapshot;

const DOMAIN_MMR: u8 = 0x1D;
const TAG_NODE: &[u8; 11] = b"MMR_NODE_V1";
const TAG_BAG: &[u8; 10] = b"MMR_BAG_V1";

/// Internal node `TurboSHAKE256("MMR_NODE_V1" || left || right)`.
pub fn hash_mmr_node(left: &Digest50, right: &Digest50) -> Digest50 {
    let mut pre = [0u8; 11 + 2 * DIGEST_BYTES];
    pre[..11].copy_from_slice(TAG_NODE);
    pre[11..11 + DIGEST_BYTES].copy_from_slice(left);
    pre[11 + DIGEST_BYTES..].copy_from_slice(right);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_MMR, &mut out);
    out
}

/// Bag `(size, peaks)`: `TurboSHAKE256("MMR_BAG_V1" || size || n || (height || digest)*)` with the
/// peaks newest first. `peaks` is given oldest first, as [`MmrPeaks`] stores it.
pub fn bag_peaks(size: u64, peaks: &[(u32, Digest50)]) -> Digest50 {
    let mut pre = Vec::with_capacity(10 + 16 + peaks.len() * (4 + DIGEST_BYTES));
    pre.extend_from_slice(TAG_BAG);
    pre.extend_from_slice(&size.to_le_bytes());
    pre.extend_from_slice(&(peaks.len() as u64).to_le_bytes());
    for (h, d) in peaks.iter().rev() {
        pre.extend_from_slice(&h.to_le_bytes());
        pre.extend_from_slice(d);
    }
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&pre, DOMAIN_MMR, &mut out);
    out
}

/// Climb from `leaf` along a bottom-up path.
pub fn climb(leaf: &Digest50, path: &[(bool, Digest50)]) -> Digest50 {
    path.iter().fold(*leaf, |cur, (sibling_is_right, s)| {
        if *sibling_is_right { hash_mmr_node(&cur, s) } else { hash_mmr_node(s, &cur) }
    })
}

/// Which peak a witness follows through a push, and its path.
struct Follow<'a> {
    /// `None`: the carry being pushed; `Some(i)`: peak `i` of the vector.
    at: Option<usize>,
    path: &'a mut Vec<(bool, Digest50)>,
}

/// The peaks of an MMR: the whole state a full node keeps for `tct_root`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MmrPeaks {
    size: u64,
    /// Oldest first; heights strictly decrease.
    peaks: Vec<(u32, Digest50)>,
}

impl MmrPeaks {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_leaves(leaves: &[Digest50]) -> Self {
        let mut m = Self::new();
        for leaf in leaves {
            m.push(*leaf);
        }
        m
    }

    pub fn len(&self) -> u64 {
        self.size
    }

    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    /// Oldest first.
    pub fn peaks(&self) -> &[(u32, Digest50)] {
        &self.peaks
    }

    pub fn root(&self) -> Digest50 {
        bag_peaks(self.size, &self.peaks)
    }

    /// Append one leaf (`MmrForest.append`).
    pub fn push(&mut self, leaf: Digest50) {
        self.push_following(leaf, None);
    }

    /// Append leaves in order (`MmrForest.appendMany`) and return the new root.
    pub fn append_batch(&mut self, leaves: &[Digest50]) -> Digest50 {
        for leaf in leaves {
            self.push(*leaf);
        }
        self.root()
    }

    /// `pushPeak` and `extAux` in one pass: push `(0, leaf)`, merging equal heights with the
    /// older peak on the left, and grow the followed peak's path by one sibling per merge it
    /// takes part in. Returns the followed peak's index afterwards.
    fn push_following(&mut self, leaf: Digest50, mut follow: Option<Follow<'_>>) -> Option<usize> {
        self.size += 1;
        let mut carry = (0u32, leaf);
        while let Some(&(h, d)) = self.peaks.last() {
            if h != carry.0 {
                break;
            }
            let top = self.peaks.len() - 1;
            self.peaks.pop();
            if let Some(f) = follow.as_mut() {
                match f.at {
                    Some(i) if i == top => {
                        f.path.push((true, carry.1));
                        f.at = None;
                    }
                    None => f.path.push((false, d)),
                    Some(_) => {}
                }
            }
            carry = (h + 1, hash_mmr_node(&d, &carry.1));
        }
        self.peaks.push(carry);
        follow.map(|f| f.at.unwrap_or(self.peaks.len() - 1))
    }
}

/// A membership witness for one leaf, carrying the peaks it was taken against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MmrWitness {
    pub idx: u64,
    /// Index of the leaf's peak in `peaks.peaks()` (oldest first).
    pub peak_index: usize,
    /// Bottom-up siblings from the leaf to its peak; `true` when the sibling is the right child.
    pub path: Vec<(bool, Digest50)>,
    pub peaks: MmrPeaks,
}

impl MmrWitness {
    /// The witness of `leaf` at the moment it is appended to `pre` (`MmrWitness.ofAppend`).
    pub fn for_append(pre: &MmrPeaks, leaf: Digest50) -> Self {
        let mut peaks = pre.clone();
        let mut path = Vec::new();
        let peak_index = peaks
            .push_following(leaf, Some(Follow { at: None, path: &mut path }))
            .expect("followed push returns an index");
        Self { idx: pre.len(), peak_index, path, peaks }
    }

    /// The witness of output `k` of a block whose commitments `block_cms` are appended to `pre`,
    /// from the pre-block peaks and the block's public commitments alone.
    pub fn for_block_output(pre: &MmrPeaks, block_cms: &[Digest50], k: usize) -> Option<Self> {
        let leaf = *block_cms.get(k)?;
        let mut before = pre.clone();
        before.append_batch(&block_cms[..k]);
        let mut w = Self::for_append(&before, leaf);
        w.extend_with_appends(&block_cms[k + 1..]);
        Some(w)
    }

    /// Roll forward over one appended leaf (`MmrWitness.extend`).
    pub fn extend(&mut self, leaf: Digest50) {
        let at = Some(self.peak_index);
        self.peak_index = self
            .peaks
            .push_following(leaf, Some(Follow { at, path: &mut self.path }))
            .expect("followed push returns an index");
    }

    /// Roll forward over leaves appended in order (`MmrWitness.extendMany`).
    pub fn extend_with_appends(&mut self, leaves: &[Digest50]) {
        for leaf in leaves {
            self.extend(*leaf);
        }
    }

    /// `mmrVerify`: the bagged peaks are `root`, and the path climbs from `leaf` to the peak.
    pub fn verify(&self, root: &Digest50, leaf: &Digest50) -> bool {
        self.peaks.root() == *root
            && self.idx < self.peaks.len()
            && self.peaks.peaks().get(self.peak_index)
                == Some(&(self.path.len() as u32, climb(leaf, &self.path)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf(i: u64) -> Digest50 {
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&i.to_le_bytes(), 0x01, &mut out);
        out
    }

    #[test]
    fn peaks_track_set_bits_and_root_is_order_sensitive() {
        let mut m = MmrPeaks::new();
        for i in 0..37u64 {
            m.push(leaf(i));
            let n = i + 1;
            assert_eq!(m.peaks().len() as u32, n.count_ones());
            let heights: Vec<u32> = m.peaks().iter().map(|p| p.0).collect();
            let expect: Vec<u32> = (0..64).rev().filter(|b| n >> b & 1 == 1).collect();
            assert_eq!(heights, expect);
        }
        let a = MmrPeaks::from_leaves(&[leaf(1), leaf(2), leaf(3)]);
        let b = MmrPeaks::from_leaves(&[leaf(2), leaf(1), leaf(3)]);
        assert_ne!(a.root(), b.root());
    }

    #[test]
    fn every_leaf_witness_verifies_after_every_append() {
        let leaves: Vec<Digest50> = (0..70).map(leaf).collect();
        let mut acc = MmrPeaks::new();
        let mut ws: Vec<MmrWitness> = Vec::new();
        for l in &leaves {
            for w in ws.iter_mut() {
                w.extend(*l);
            }
            ws.push(MmrWitness::for_append(&acc, *l));
            acc.push(*l);
            let root = acc.root();
            for (i, w) in ws.iter().enumerate() {
                assert_eq!(w.peaks, acc);
                assert_eq!(w.idx, i as u64);
                assert!(w.verify(&root, &leaves[i]));
            }
        }
    }

    /// A note minted in block 1 rolls its witness forward across 50 later blocks from their
    /// published commitments alone, and verifies against the root at block 51.
    #[test]
    fn offline_note_extends_across_fifty_blocks_and_spends_in_block_51() {
        let mut node = MmrPeaks::new();
        let genesis: Vec<Digest50> = (1000..1005).map(leaf).collect();
        node.append_batch(&genesis);

        // Block 1: three outputs, ours is output 1. The owner keeps the pre-block peaks it saw.
        let block1: Vec<Digest50> = (2000..2003).map(leaf).collect();
        let pre_block1 = node.clone();
        let root1 = node.append_batch(&block1);
        let mut w = MmrWitness::for_block_output(&pre_block1, &block1, 1).unwrap();
        let note = block1[1];
        assert!(w.verify(&root1, &note));
        assert_eq!(w.idx, 6);

        // Blocks 2..=51: the owner sees only each block's commitments.
        let mut roots = vec![root1];
        let mut published: Vec<Vec<Digest50>> = Vec::new();
        for b in 2..=51u64 {
            let n = (b * 7 % 5 + 1) as usize;
            let cms: Vec<Digest50> = (0..n as u64).map(|j| leaf(10_000 * b + j)).collect();
            let root = node.append_batch(&cms);
            published.push(cms.clone());
            w.extend_with_appends(&cms);
            assert!(w.verify(&root, &note), "witness must verify after block {b}");
            assert!(!w.verify(roots.last().unwrap(), &note));
            roots.push(root);
        }

        // Block 51: the spend checks the note against the current root.
        let root51 = node.root();
        assert!(w.verify(&root51, &note));
        assert_eq!(w.idx, 6);
        assert_eq!(w.peaks, node);
        let mut forged = note;
        forged[0] ^= 1;
        assert!(!w.verify(&root51, &forged));
        let mut bad_path = w.clone();
        if let Some(step) = bad_path.path.first_mut() {
            step.1[3] ^= 0x80;
        }
        assert!(!bad_path.verify(&root51, &note));

        // The incremental root is the root of the full leaf sequence.
        let mut all = genesis.clone();
        all.extend_from_slice(&block1);
        for cms in &published {
            all.extend_from_slice(cms);
        }
        assert_eq!(MmrPeaks::from_leaves(&all).root(), root51);
        assert_eq!(node.peaks().len() as u32, (all.len() as u64).count_ones());
    }
}
