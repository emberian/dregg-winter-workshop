//! High-arity committee aggregation over Goldilocks with quintic `[DKT26]` WHIR (`QSAGIVC2`).
//!
//! [`prove_high_arity_tree`] proves ordered contiguous Jorts committees under a sparse
//! [`IvcPolicyRegistry`], deduplicating overlapping signer groups within each shard and committing
//! all distinct `(shard, signer)` leaf assignments into one stacked (or interleaved) table.
//! [`verify_high_arity_tree`] checks the public roster, interval contiguity, quorum thresholds,
//! row/instance/column sumchecks, and the single 400-bit Johnson-radius quintic WHIR opening
//! (`QSAGIVC2`, wire profile tags `16` and `17`) natively without in-circuit WHIR verification.
//!
//! Leaves authenticate each Jorts multisignature, member position, policy threshold, and
//! 64-level sparse Poseidon2-GL-w24 policy directory path (`79,432` rows, `80,406` variables).
//! Public sumchecks and the per-shard signer roster are disclosed; zero knowledge requires a
//! separate hiding wrapper.
pub mod high_arity_ivc;
pub use high_arity_ivc::{
    HighArityError, HighArityProof, prove_high_arity_tree, verify_high_arity_tree,
};
mod arithmetic;
mod gadgets;
mod leaf;
pub use leaf::{IvcPolicyRegistry, IvcShard, ivc_signing_message};
#[cfg(test)]
mod tests;

use super::v2::{
    field5::Fp5 as E,
    params::{self, Schedule},
    pcs,
};
use crate::field::Goldilocks as F;
use alloc::{vec, vec::Vec};
use arithmetic::{Duplex, Wide, compress};
use gadgets::{Backend, Base, Native, bits, bits_canonical_u64, f, select};

type Digest = [F; 7];

/// Fixed-width signer bitmap for a shard with up to 256 validators.
pub const IVC_BITMAP_BYTES: usize = 32;
const STATEMENT_WORDS: usize = 31;

/// The half-open shard interval and its authenticated public context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IvcSubtreeStatement {
    pub policy_registry_root: [u8; 32],
    pub shard_lo: u64,
    pub shard_hi: u64,
    /// Unique signers counted per shard, summed across the interval.
    pub total_signers: u64,
    /// Authenticated policy threshold on a single shard, zero across shards.
    pub shard_threshold: u32,
    /// Member i occupies bit i % 8 of byte i / 8. Multi-shard intervals use all zeroes.
    pub signer_bitmap: [u8; IVC_BITMAP_BYTES],
    pub message_digest: [u8; 32],
}

impl IvcSubtreeStatement {
    pub(super) fn blank() -> Self {
        Self {
            policy_registry_root: [0; 32],
            shard_lo: 0,
            shard_hi: 1,
            total_signers: 0,
            shard_threshold: 0,
            signer_bitmap: [0; IVC_BITMAP_BYTES],
            message_digest: [0; 32],
        }
    }

    /// Width of the authenticated half-open interval.
    pub fn completed_shards(&self) -> u64 {
        self.shard_hi.saturating_sub(self.shard_lo)
    }

    /// Eight u32 limbs per digest and two per u64, all in little-endian order.
    pub fn public_inputs(&self) -> [F; STATEMENT_WORDS] {
        let mut bytes = [0u8; STATEMENT_WORDS * 4];
        bytes[..32].copy_from_slice(&self.policy_registry_root);
        bytes[32..40].copy_from_slice(&self.shard_lo.to_le_bytes());
        bytes[40..48].copy_from_slice(&self.shard_hi.to_le_bytes());
        bytes[48..56].copy_from_slice(&self.total_signers.to_le_bytes());
        bytes[56..60].copy_from_slice(&self.shard_threshold.to_le_bytes());
        bytes[60..92].copy_from_slice(&self.signer_bitmap);
        bytes[92..].copy_from_slice(&self.message_digest);
        core::array::from_fn(|i| f(u32::from_le_bytes(bytes.as_chunks::<4>().0[i]) as u64))
    }

    fn consistent(&self, depth: usize) -> bool {
        match self.shard_hi.checked_sub(self.shard_lo) {
            Some(1) => {
                let members = 1usize << depth;
                (1..=members).contains(&(self.shard_threshold as usize))
                    && self.total_signers > 0
                    && self.total_signers
                        == self
                            .signer_bitmap
                            .iter()
                            .map(|b| u64::from(b.count_ones()))
                            .sum()
                    && (members..8 * IVC_BITMAP_BYTES)
                        .all(|i| self.signer_bitmap[i / 8] & (1 << (i % 8)) == 0)
            }
            Some(2..) => self.shard_threshold == 0 && self.signer_bitmap == [0; IVC_BITMAP_BYTES],
            _ => false,
        }
    }

    fn complete(&self) -> bool {
        self.total_signers >= u64::from(self.shard_threshold)
    }

    /// Union signer sets on one shard, or join adjacent quorum-complete intervals.
    pub fn merge(l: &Self, r: &Self) -> Option<Self> {
        if l.policy_registry_root != r.policy_registry_root
            || l.message_digest != r.message_digest
            || !l.consistent(8)
            || !r.consistent(8)
        {
            return None;
        }
        let (signer_bitmap, shard_threshold, total_signers) = if l.shard_lo == r.shard_lo
            && l.shard_threshold > 0
            && l.shard_threshold == r.shard_threshold
        {
            let union: [u8; IVC_BITMAP_BYTES] =
                core::array::from_fn(|i| l.signer_bitmap[i] | r.signer_bitmap[i]);
            let total = union.iter().map(|b| u64::from(b.count_ones())).sum();
            (union, l.shard_threshold, total)
        } else if l.shard_hi == r.shard_lo && l.complete() && r.complete() {
            (
                [0; IVC_BITMAP_BYTES],
                0,
                l.total_signers.checked_add(r.total_signers)?,
            )
        } else {
            return None;
        };
        Some(Self {
            policy_registry_root: l.policy_registry_root,
            message_digest: l.message_digest,
            shard_lo: l.shard_lo,
            shard_hi: r.shard_hi,
            total_signers,
            shard_threshold,
            signer_bitmap,
        })
    }
}
