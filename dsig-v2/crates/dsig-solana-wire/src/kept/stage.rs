// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan the records section of a proposed Clean settlement. The input is
//! exactly the slice authenticated by the final field of the joint opening.
//! The output adds one cell hint per record. Neither the staging prefix
//! nor exit bodies are part of this section.

use alloc::{vec, vec::Vec};

use super::{BLOCKS, Blocks, CELLS, HEAD, Kept, RECORD, cell_at, reader::digits_of, record};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::bytes;
use crate::places::place;

/// The first eight of Clean's 32 account slots are not table accounts.
pub const MAX_SHARDS: usize = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shard {
    pub number: u32,
    /// The account must be at least this long before settlement.
    pub required: usize,
}

impl Shard {
    /// Creation and each subsequent growth can add up to 10 KiB.
    pub fn growth_calls(&self, current: usize) -> usize {
        self.required.saturating_sub(current).div_ceil(10_240)
    }
}

/// The exact byte section, account order and resulting cache. Adopt the
/// cache only after the corresponding settlement becomes final.
pub struct Plan {
    pub section: Vec<u8>,
    pub shards: Vec<Shard>,
    pub after: Kept,
}

fn hint(shards: &mut Vec<Shard>, cell: u32) -> Option<[u8; 4]> {
    let (number, start) = cell_at(cell);
    let slot = match shards.iter().position(|s| s.number == number) {
        Some(i) => i,
        None if shards.len() < MAX_SHARDS => {
            shards.push(Shard { number, required: HEAD });
            shards.len() - 1
        }
        None => return None,
    };
    shards[slot].required = shards[slot].required.max(start + RECORD);
    let [lo, hi] = u16::try_from(cell % CELLS).ok()?.to_le_bytes();
    Some([lo, hi, slot as u8, 0])
}

impl Kept {
    /// Check the starting cache, the expected digest and the final root.
    /// Derive every cell from the table, never from an untrusted hint.
    pub fn plan(mut self, h: &impl Keccak256Oracle, pre: &Digest, post: &Digest, digest: &Digest, mut section: Vec<u8>) -> Option<Plan> {
        let payload = section.len().checked_sub(BLOCKS)?;
        if !payload.is_multiple_of(RECORD + 1) || h.keccak256(&section) != *digest || bytes(&self.root()) != *pre {
            return None;
        }
        let n = payload / (RECORD + 1);
        let (head, tail) = section.split_first_chunk::<BLOCKS>()?;
        let (records, flags) = tail.split_at(n * RECORD);
        self.blocks = Blocks::read(head);
        let mut shards = vec![Shard { number: 0, required: HEAD }];
        let mut hints = Vec::with_capacity(n);
        let mut previous = None;
        for (raw, flag) in records.chunks_exact(RECORD).zip(flags) {
            let r = record(raw.try_into().ok()?);
            let key = digits_of(&place(&r[0]));
            if previous.is_some_and(|p| p >= key) || self.accounts.get(&r[0]) == Some(&r) {
                return None;
            }
            previous = Some(key);
            let old = self.accounts.get(&r[0]);
            if old.is_some_and(|v| v[0] != r[0]) || (old.is_none() && self.accounts.records().len() >= u32::MAX as usize) {
                return None;
            }
            let (cell, new) = self.accounts.write(&r);
            if u8::from(new) != *flag {
                return None;
            }
            hints.push(hint(&mut shards, cell)?);
        }
        if bytes(&self.root()) != *post {
            return None;
        }
        section.extend(hints.into_iter().flatten());
        Some(Plan { section, shards, after: self })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Accounts, Head, Record, record_bytes, table_len};
    use crate::keccak::HostKeccak256 as H;

    fn sample(k: u64, value: u64) -> Record {
        [[k; 4], [value; 4], [0; 4], [0; 4], [0; 4], [0; 4]]
    }

    fn input(blocks: Blocks, updates: &[(Record, u8)]) -> Vec<u8> {
        let mut data = blocks.to_bytes().to_vec();
        data.extend(updates.iter().flat_map(|(r, _)| record_bytes(r)));
        data.extend(updates.iter().map(|(_, f)| *f));
        data
    }

    #[test]
    fn staged_cells_reopen_the_post_root() {
        let start = Kept { accounts: Accounts::new(vec![sample(1, 2), sample(2, 3)]).unwrap(), blocks: Blocks::default() };
        let mut changes = [(sample(2, 4), 0), (sample(3, 5), 1)];
        changes.sort_by_key(|(r, _)| digits_of(&place(&r[0])));
        let mut end = start.clone();
        end.blocks.counts[0] = 1;
        for (r, _) in &changes { end.accounts.write(r); }
        let pre = bytes(&start.root());
        let post = bytes(&end.root());
        let data = input(end.blocks, &changes);
        let plan = start.clone().plan(&H, &pre, &post, &H.keccak256(&data), data.clone()).unwrap();
        assert_eq!(plan.after, end);
        assert_eq!(plan.shards, [Shard { number: 0, required: table_len(3) }]);
        assert_eq!(plan.section.len(), BLOCKS + 2 * 197);
        let (payload, hints) = plan.section.split_at(data.len());
        assert_eq!(payload, data);
        // Reconstruct solely from the starting bytes and the staged section.
        let mut shard = vec![0; plan.shards[0].required];
        let mut head = Head { used: 2, loaded: 1, ..Head::new(0) };
        for (c, r) in shard[HEAD..].chunks_exact_mut(RECORD).zip(start.accounts.records()) { c.copy_from_slice(&record_bytes(r)); }
        head.blocks = Blocks::read(payload.first_chunk().unwrap());
        for (i, hint) in hints.chunks_exact(4).enumerate() {
            assert_eq!(&hint[2..], &[0, 0]);
            let pos = u16::from_le_bytes([hint[0], hint[1]]) as u32;
            let at = cell_at(pos).1;
            let r = &payload[BLOCKS + i * RECORD..][..RECORD];
            if payload[BLOCKS + 2 * RECORD + i] == 1 {
                assert_eq!(pos as u64, head.used);
                head.used += 1;
            } else {
                assert_eq!(&shard[at..at + 32], &r[..32]);
            }
            shard[at..at + RECORD].copy_from_slice(r);
        }
        head.write(&mut shard);
        assert_eq!(Kept::read(&[&shard], &post), Some(end.clone()));
        let rejected = |b: Vec<u8>| start.clone().plan(&H, &pre, &post, &H.keccak256(&b), b).is_none();
        let [a, b] = changes;
        assert!(rejected(input(end.blocks, &[b, a])));
        assert!(rejected(input(end.blocks, &[a, a, b])));
        assert!(rejected(input(end.blocks, &[(a.0, a.1 ^ 1), b])));
        assert!(rejected(input(end.blocks, &[(a.0, 2), b])));
        assert!(rejected(input(end.blocks, &[a])));
        assert!(rejected(data[..data.len()-1].to_vec()));
        assert!(start.clone().plan(&H, &pre, &post, &[0; 32], data.clone()).is_none());
        assert!(start.clone().plan(&H, &post, &post, &H.keccak256(&data), data).is_none());
        let redundant = input(start.blocks, &[(sample(1, 2), 0)]);
        assert!(start.clone().plan(&H, &pre, &pre, &H.keccak256(&redundant), redundant).is_none());
        let idle = input(start.blocks, &[]);
        assert!(start.plan(&H, &pre, &pre, &H.keccak256(&idle), idle).is_some());
    }

    #[test]
    fn shard_slots_include_zero_and_stop_at_the_account_limit() {
        let mut shards = vec![Shard { number: 0, required: HEAD }];
        let [a, b] = (CELLS as u16 - 1).to_le_bytes();
        assert_eq!(hint(&mut shards, CELLS - 1), Some([a, b, 0, 0]));
        assert_eq!(shards[0].required, table_len(CELLS));
        for i in 1..MAX_SHARDS {
            assert_eq!(hint(&mut shards, i as u32 * CELLS), Some([0, 0, i as u8, 0]));
        }
        assert_eq!(hint(&mut shards, CELLS + 1), Some([1, 0, 1, 0]));
        assert_eq!(hint(&mut shards, MAX_SHARDS as u32 * CELLS), None);
        assert_eq!(shards[1].required, table_len(2));
        assert_eq!(shards[1].growth_calls(0), 1);
        assert_eq!(shards[1].growth_calls(10_240), 0);
        assert_eq!(shards[0].growth_calls(0), 1024);
    }
}
