//! Zero-alloc `#![no_std]` fixed-size 32-peak Keccak-256 Merkle Mountain Range (MMR) accumulator
//! (`StatementMmrAccumulator`, `1,680 B` constant size forever for up to `2^32` verified statements).
//!
//! * Appending a verified statement leaf costs `O(trailing_ones(leaf_count))` `sol_keccak256` calls
//!   and **0 new lamports** forever (zero resize, zero per-proof PDA bloat!).
//! * Verifying historical inclusion costs `< 1,000 CU` for the 16 most recent verified statements
//!   (via `recent_ring`, 0 siblings) and `< 5,000 CU` for any older historical statement via its
//!   active mountain peak (`h_peak = 63 - (leaf_index ^ leaf_count).leading_zeros()`).

use crate::keccak::{Digest, Keccak256Oracle};
use crate::wire::*;

/// Domain separators for Keccak-256 MMR hashing.
pub const DOMAIN_STMT_LEAF: &[u8; 8] = b"PQSTMT01";
pub const DOMAIN_MMR_NODE: &[u8; 8] = b"PQMMRN01";
pub const DOMAIN_MMR_ROOT: &[u8; 8] = b"PQMMRR01";

#[inline(always)]
fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

#[inline(always)]
fn wr_u64(b: &mut [u8], off: usize, v: u64) {
    b[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

/// Hash a verified statement leaf in ONE contiguous 75-byte `sol_keccak256` call:
/// `keccak256(DOMAIN_STMT_LEAF || vk_digest || statements_root || batch_count_le || security_tier)`.
#[inline]
pub fn hash_stmt_leaf<H: Keccak256Oracle>(
    h: &H,
    vk_digest: &Digest,
    statements_root: &Digest,
    batch_count: u16,
    security_tier: u8,
) -> Digest {
    let mut buf = [0u8; 8 + 32 + 32 + 2 + 1];
    buf[0..8].copy_from_slice(DOMAIN_STMT_LEAF);
    buf[8..40].copy_from_slice(vk_digest);
    buf[40..72].copy_from_slice(statements_root);
    buf[72..74].copy_from_slice(&batch_count.to_le_bytes());
    buf[74] = security_tier;
    h.keccak256(&buf)
}

/// Hash an internal MMR merge node at height `height` (children are at height `height - 1`).
#[inline]
pub fn hash_mmr_node<H: Keccak256Oracle>(
    h: &H,
    height: u8,
    left: &Digest,
    right: &Digest,
) -> Digest {
    let mut buf = [0u8; 8 + 1 + 32 + 32];
    buf[0..8].copy_from_slice(DOMAIN_MMR_NODE);
    buf[8] = height;
    buf[9..41].copy_from_slice(left);
    buf[41..73].copy_from_slice(right);
    h.keccak256(&buf)
}

/// Bag all active peaks (in descending height order `31..=0`) with `leaf_count` into `mmr_root`
/// in ONE contiguous `sol_keccak256` call.
#[inline(never)]
pub fn compute_mmr_root<H: Keccak256Oracle>(h: &H, leaf_count: u64, peaks_bytes: &[u8]) -> Digest {
    let mut buf = [0u8; 16 + MMR_MAX_PEAKS * 32];
    buf[0..8].copy_from_slice(DOMAIN_MMR_ROOT);
    buf[8..16].copy_from_slice(&leaf_count.to_le_bytes());
    let mut len = 16usize;
    for lvl in (0..MMR_MAX_PEAKS).rev() {
        if ((leaf_count >> lvl) & 1) == 1 {
            buf[len..len + 32].copy_from_slice(&peaks_bytes[lvl * 32..(lvl + 1) * 32]);
            len += 32;
        }
    }
    h.keccak256(&buf[..len])
}

/// Initialize a zeroed `1,680 B` `StatementMmrAccumulator` account slice owned by `authority`.
/// Every namespace has a nonzero VK pin; open namespaces are not canonical and cannot accept
/// appends.
pub fn mmr_init<H: Keccak256Oracle>(
    h: &H,
    mmr: &mut [u8],
    authority: &[u8; 32],
    namespace: &[u8; 32],
    pinned_vk_digest: &Digest,
) -> Result<(), u32> {
    if mmr.len() != MMR_BYTES || pinned_vk_digest == &[0u8; 32] {
        return Err(ERR_INVALID_MMR);
    }
    mmr[0..8].copy_from_slice(MMR_MAGIC);
    mmr[MMR_AUTHORITY..MMR_NAMESPACE].copy_from_slice(authority);
    mmr[MMR_NAMESPACE..MMR_PINNED_VK_DIGEST].copy_from_slice(namespace);
    mmr[MMR_PINNED_VK_DIGEST..MMR_LEAF_COUNT].copy_from_slice(pinned_vk_digest);
    wr_u64(mmr, MMR_LEAF_COUNT, 0);
    let empty_root = compute_mmr_root(h, 0, &mmr[MMR_PEAKS..MMR_RECENT_RING]);
    mmr[MMR_ROOT..MMR_PEAKS].copy_from_slice(&empty_root);
    Ok(())
}

/// Append one verified statement into a `1,680 B` `StatementMmrAccumulator` in-place.
/// Returns the assigned 0-based `leaf_index` (`old leaf_count`). A VK-pinned accumulator rejects
/// a foreign VK before hashing or mutating any accumulator state.
#[inline(never)]
pub fn mmr_append<H: Keccak256Oracle>(
    h: &H,
    mmr: &mut [u8],
    vk_digest: &Digest,
    statements_root: &Digest,
    batch_count: u16,
    security_tier: u8,
) -> Result<u64, u32> {
    if mmr.len() != MMR_BYTES || &mmr[0..8] != MMR_MAGIC {
        return Err(ERR_INVALID_MMR);
    }
    let pinned = &mmr[MMR_PINNED_VK_DIGEST..MMR_LEAF_COUNT];
    if pinned == [0u8; 32] {
        return Err(ERR_INVALID_MMR);
    }
    if pinned != vk_digest {
        return Err(ERR_VK_MISMATCH);
    }
    let leaf = hash_stmt_leaf(h, vk_digest, statements_root, batch_count, security_tier);
    let idx = rd_u64(mmr, MMR_LEAF_COUNT);
    if idx >= (1u64 << MMR_MAX_PEAKS) - 1 {
        return Err(ERR_INVALID_MMR);
    }
    // Carry-merge across trailing 1-bits of `idx` (binary counter carry = exact MMR mountain merge!).
    let mut cur = leaf;
    let mut lvl = 0usize;
    while ((idx >> lvl) & 1) == 1 {
        let off = MMR_PEAKS + lvl * 32;
        let left: Digest = mmr[off..off + 32].try_into().unwrap();
        cur = hash_mmr_node(h, (lvl + 1) as u8, &left, &cur);
        // Zero merged-away peak slot so storage stays canonical.
        mmr[off..off + 32].fill(0);
        lvl += 1;
    }
    let dst = MMR_PEAKS + lvl * 32;
    mmr[dst..dst + 32].copy_from_slice(&cur);

    // Record leaf in recent 16-entry ring buffer for `< 1,000 CU` fast-path inclusion checks.
    let ring_slot = (idx as usize) & (MMR_RECENT_RING_LEN - 1);
    let ring_off = MMR_RECENT_RING + ring_slot * 32;
    mmr[ring_off..ring_off + 32].copy_from_slice(&leaf);

    let new_count = idx + 1;
    wr_u64(mmr, MMR_LEAF_COUNT, new_count);
    let new_root = compute_mmr_root(h, new_count, &mmr[MMR_PEAKS..MMR_RECENT_RING]);
    mmr[MMR_ROOT..MMR_PEAKS].copy_from_slice(&new_root);
    Ok(idx)
}

/// Verify inclusion of `leaf` at `leaf_index` against a `1,648 B` `StatementMmrAccumulator`.
///
/// * If `siblings.is_empty()` and `leaf_count - leaf_index <= 16`: checks `recent_ring` directly
///   (`0` extra hashes, `< 1,000 CU`!).
/// * Otherwise: computes the unique active mountain peak height
///   `h_peak = 63 - (leaf_index ^ leaf_count).leading_zeros()`, requires `siblings.len() == 32 * h_peak`,
///   and verifies the Merkle path up to `peaks[h_peak]`.
#[inline(never)]
pub fn mmr_verify_inclusion<H: Keccak256Oracle>(
    h: &H,
    mmr: &[u8],
    leaf_index: u64,
    leaf: &Digest,
    siblings: &[u8],
) -> Result<(), u32> {
    if mmr.len() != MMR_BYTES || &mmr[0..8] != MMR_MAGIC {
        return Err(ERR_INVALID_MMR);
    }
    let leaf_count = rd_u64(mmr, MMR_LEAF_COUNT);
    if leaf_index >= leaf_count || leaf_count > (1u64 << MMR_MAX_PEAKS) - 1 {
        return Err(ERR_MMR_INCLUSION);
    }

    // Fast path: 16 most recent verified statements live verbatim in `recent_ring` (0 siblings!).
    if siblings.is_empty() && (leaf_count - leaf_index) <= (MMR_RECENT_RING_LEN as u64) {
        let slot = (leaf_index as usize) & (MMR_RECENT_RING_LEN - 1);
        let off = MMR_RECENT_RING + slot * 32;
        if &mmr[off..off + 32] == leaf {
            return Ok(());
        }
        return Err(ERR_MMR_INCLUSION);
    }

    // Full historical peak inclusion proof against the active mountain peak covering `leaf_index`.
    let diff = leaf_index ^ leaf_count;
    let h_peak = (63 - diff.leading_zeros()) as usize;
    if h_peak >= MMR_MAX_PEAKS || ((leaf_count >> h_peak) & 1) == 0 {
        return Err(ERR_MMR_INCLUSION);
    }
    if siblings.len() != h_peak * 32 {
        return Err(ERR_MMR_INCLUSION);
    }

    let mut cur = *leaf;
    for lvl in 0..h_peak {
        let sib: &Digest = siblings[lvl * 32..(lvl + 1) * 32].try_into().unwrap();
        cur = if ((leaf_index >> lvl) & 1) == 0 {
            hash_mmr_node(h, (lvl + 1) as u8, &cur, sib)
        } else {
            hash_mmr_node(h, (lvl + 1) as u8, sib, &cur)
        };
    }
    let peak_off = MMR_PEAKS + h_peak * 32;
    if &mmr[peak_off..peak_off + 32] == &cur {
        Ok(())
    } else {
        Err(ERR_MMR_INCLUSION)
    }
}

/// Host-side MMR witness tracker (`std` feature) that stores every appended leaf and computes
/// exact historical mountain-peak sibling paths for `OP_VERIFY_MMR_INCLUSION`.
#[cfg(feature = "std")]
pub mod host {
    extern crate std;
    use std::vec::Vec;

    use super::*;
    use crate::keccak::HostKeccak256;

    #[derive(Clone, Debug, Default)]
    pub struct HostMmr {
        pub leaves: Vec<Digest>,
    }

    impl HostMmr {
        pub fn new() -> Self {
            Self { leaves: Vec::new() }
        }

        pub fn push(&mut self, leaf: Digest) -> u64 {
            let idx = self.leaves.len() as u64;
            self.leaves.push(leaf);
            idx
        }

        /// Compute exact sibling digests `[sib_0, ..., sib_{h_peak - 1}]` for `leaf_index` against
        /// the current `leaf_count = self.leaves.len()`.
        pub fn inclusion_siblings(&self, leaf_index: u64) -> Vec<Digest> {
            let leaf_count = self.leaves.len() as u64;
            assert!(leaf_index < leaf_count);
            let h_peak = (63 - (leaf_index ^ leaf_count).leading_zeros()) as usize;
            let peak_size = 1usize << h_peak;
            let peak_start = ((leaf_index as usize) >> h_peak) << h_peak;
            let mut layer: Vec<Digest> = self.leaves[peak_start..peak_start + peak_size].to_vec();
            let mut pos = (leaf_index as usize) - peak_start;
            let mut sibs = Vec::with_capacity(h_peak);
            for lvl in 0..h_peak {
                sibs.push(layer[pos ^ 1]);
                let mut next = Vec::with_capacity(layer.len() / 2);
                for pair in layer.chunks_exact(2) {
                    next.push(hash_mmr_node(&HostKeccak256, (lvl + 1) as u8, &pair[0], &pair[1]));
                }
                layer = next;
                pos >>= 1;
            }
            sibs
        }

        /// Flatten `inclusion_siblings(leaf_index)` into raw bytes for `OP_VERIFY_MMR_INCLUSION`.
        pub fn inclusion_siblings_bytes(&self, leaf_index: u64) -> Vec<u8> {
            let sibs = self.inclusion_siblings(leaf_index);
            let mut out = Vec::with_capacity(sibs.len() * 32);
            for s in sibs {
                out.extend_from_slice(&s);
            }
            out
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256;

    #[test]
    fn mmr_append_and_verify_all_historical_and_recent_leaves() {
        let h = HostKeccak256;
        let mut mmr = [0u8; MMR_BYTES];
        let vk = [0x42u8; 32];
        mmr_init(&h, &mut mmr, &[0xCD; 32], &[0xAB; 32], &vk).unwrap();

        #[cfg(feature = "std")]
        let mut tracker = host::HostMmr::new();

        for n in 0..40u64 {
            let mut sr = [0u8; 32];
            sr[0..8].copy_from_slice(&(n ^ 0xDEAD_BEEF).to_le_bytes());
            let idx = mmr_append(&h, &mut mmr, &vk, &sr, 4, 1).unwrap();
            assert_eq!(idx, n);
            assert_eq!(rd_u64(&mmr, MMR_LEAF_COUNT), n + 1);

            #[cfg(feature = "std")]
            {
                let leaf = hash_stmt_leaf(&h, &vk, &sr, 4, 1);
                assert_eq!(tracker.push(leaf), n);
                // Verify EVERY leaf `0..=n` via full historical peak proof!
                for k in 0..=n {
                    let sib_bytes = tracker.inclusion_siblings_bytes(k);
                    mmr_verify_inclusion(&h, &mmr, k, &tracker.leaves[k as usize], &sib_bytes)
                        .unwrap_or_else(|e| panic!("failed peak proof for k={k}, n={n}: {e}"));
                    // Also check recent_ring fast path (0 siblings) for recent 16 leaves!
                    if (n + 1 - k) <= 16 {
                        mmr_verify_inclusion(&h, &mmr, k, &tracker.leaves[k as usize], &[])
                            .unwrap_or_else(|e| panic!("failed recent_ring for k={k}, n={n}: {e}"));
                    } else {
                        assert_eq!(
                            mmr_verify_inclusion(&h, &mmr, k, &tracker.leaves[k as usize], &[]),
                            Err(ERR_MMR_INCLUSION)
                        );
                    }
                }
            }
        }

        // Negative tamper tests on 40-leaf MMR (active peaks at heights 5 [0..32) and 3 [32..40)).
        #[cfg(feature = "std")]
        {
            let k = 7u64; // deep historical leaf (evicted from recent_ring, height-5 peak)
            let good_leaf = tracker.leaves[k as usize];
            let good_sibs = tracker.inclusion_siblings_bytes(k);
            assert_eq!(good_sibs.len(), 5 * 32);
            mmr_verify_inclusion(&h, &mmr, k, &good_leaf, &good_sibs).unwrap();

            // 1. Tampered sibling byte.
            let mut bad_sibs = good_sibs.clone();
            bad_sibs[64] ^= 1;
            assert_eq!(mmr_verify_inclusion(&h, &mmr, k, &good_leaf, &bad_sibs), Err(ERR_MMR_INCLUSION));

            // 2. Wrong leaf index.
            assert_eq!(mmr_verify_inclusion(&h, &mmr, k + 1, &good_leaf, &good_sibs), Err(ERR_MMR_INCLUSION));

            // 3. Out-of-bounds leaf index.
            assert_eq!(mmr_verify_inclusion(&h, &mmr, 40, &good_leaf, &[]), Err(ERR_MMR_INCLUSION));

            // 4. Forged leaf preimage on recent_ring fast path.
            let mut bad_recent = tracker.leaves[39];
            bad_recent[0] ^= 1;
            assert_eq!(mmr_verify_inclusion(&h, &mmr, 39, &bad_recent, &[]), Err(ERR_MMR_INCLUSION));
        }
    }

    #[test]
    fn vk_pinned_mmr_rejects_foreign_vk_without_mutation() {
        let h = HostKeccak256;
        let pinned_vk = [0x42; 32];
        let foreign_vk = [0x24; 32];
        let statements_root = [0xA5; 32];
        let mut mmr = [0u8; MMR_BYTES];
        assert_eq!(
            mmr_init(&h, &mut mmr, &[0xCD; 32], &[0xAB; 32], &[0u8; 32]),
            Err(ERR_INVALID_MMR)
        );
        assert_eq!(mmr, [0u8; MMR_BYTES]);
        mmr_init(&h, &mut mmr, &[0xCD; 32], &[0xAB; 32], &pinned_vk).unwrap();
        let before = mmr;

        assert_eq!(
            mmr_append(&h, &mut mmr, &foreign_vk, &statements_root, 1, 1),
            Err(ERR_VK_MISMATCH)
        );
        assert_eq!(mmr, before, "a rejected append must be atomic");
        assert_eq!(mmr_append(&h, &mut mmr, &pinned_vk, &statements_root, 1, 1), Ok(0));
        let leaf = hash_stmt_leaf(&h, &pinned_vk, &statements_root, 1, 1);
        mmr_verify_inclusion(&h, &mmr, 0, &leaf, &[]).unwrap();
    }
}
