//! Canonical snapshots of the bonded-worker set for the spine daemon.
//!
//! These encodings contain public consensus state only. Decoding checks key and parameter
//! invariants and never calls a panicking constructor on unchecked values.

use std::collections::HashMap;

use super::{BondedWorkerEntry, BondedWorkerSet};
use crate::xof::Digest;
use dregg_id::ed448::PUBLIC_KEY_LEN;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n)?;
        self.0 = tail;
        Some(head)
    }

    fn arr<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.arr()?))
    }

    fn end(self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}

fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

impl BondedWorkerSet {
    /// Canonically ordered worker entries and the era/bond parameters.
    #[doc(hidden)]
    pub fn snapshot_bytes(&self) -> Vec<u8> {
        let mut entries: Vec<&BondedWorkerEntry> = self.workers.values().collect();
        entries.sort_unstable_by_key(|entry| entry.miner_id);
        let mut out = Vec::new();
        put_u64(&mut out, self.era_length_blocks);
        put_u64(&mut out, self.genesis_era);
        put_u64(&mut out, self.min_bond);
        put_u64(&mut out, entries.len() as u64);
        for entry in entries {
            out.extend_from_slice(&entry.miner_pk);
            out.extend_from_slice(&entry.miner_id);
            out.extend_from_slice(&entry.mldsa44_pk_hash);
            put_u64(&mut out, entry.active_since_era);
            put_u64(&mut out, entry.bond);
        }
        out
    }

    /// Validate and restore [`Self::snapshot_bytes`].
    #[doc(hidden)]
    pub fn from_snapshot_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let era_length_blocks = r.u64()?;
        let genesis_era = r.u64()?;
        let min_bond = r.u64()?;
        if era_length_blocks == 0 || genesis_era != 1 {
            return None;
        }
        let count = usize::try_from(r.u64()?).ok()?;
        if count > r.0.len() / (PUBLIC_KEY_LEN + 32 + 32 + 8 + 8) {
            return None;
        }
        let mut workers = HashMap::with_capacity(count);
        for _ in 0..count {
            let miner_pk: [u8; PUBLIC_KEY_LEN] = r.arr()?;
            let miner_id: Digest = r.arr()?;
            let mldsa44_pk_hash: Digest = r.arr()?;
            let active_since_era = r.u64()?;
            let bond = r.u64()?;
            if super::validate_miner_pk(&miner_pk).is_err()
                || miner_id != super::miner_pk_digest(&miner_pk)
                || mldsa44_pk_hash == [0; 32]
            {
                return None;
            }
            let entry = BondedWorkerEntry {
                miner_pk,
                miner_id,
                mldsa44_pk_hash,
                active_since_era,
                bond,
            };
            if workers.insert(miner_id, entry).is_some() {
                return None;
            }
        }
        r.end()?;
        Some(Self {
            era_length_blocks,
            genesis_era,
            min_bond,
            workers,
        })
    }
}
