//! Private local-market journal. A delta contains its predecessor pin, the
//! successor's portable header, and only the changes to each wire section.
//! The pinned object is always the full, canonical DRGPLD01/02 checkpoint.
//! Apply the same decoder during preparation and replay. Discard this cache
//! on any error. A partial mutation must never leak into a subsequent commit.
use super::*;
use std::collections::BTreeSet;

pub(crate) const DELTA: &[u8; 8] = b"DRGPLJ01";
const HEADER: usize = 8 + 5 * 32;

fn refund(position: Option<(u32, usize)>) -> [u8; 8] {
    let (leaf, memo) = position.map_or((u32::MAX, u32::MAX), |(l, m)| (l, m as u32));
    let mut bytes = [0; 8];
    bytes[..4].copy_from_slice(&leaf.to_le_bytes());
    bytes[4..].copy_from_slice(&memo.to_le_bytes());
    bytes
}

fn rows<const N: usize>(out: &mut Vec<u8>, entries: impl Iterator<Item = (Word, [u8; N])>) {
    let start = out.len();
    out.extend([0; 4]);
    let mut count = 0u32;
    for (key, value) in entries {
        out.extend(key);
        out.extend(value);
        count += 1;
    }
    out[start..start + 4].copy_from_slice(&count.to_le_bytes());
}

// The caller checks that all append-only sections extend the old pool.
// Keyed changes are in canonical order. A zero ticket is a deletion (the
// portable ledger forbids zero tickets).
pub(crate) fn delta(
    parent: Word,
    old: &ChainShieldedPool,
    new: &ChainShieldedPool,
) -> Result<Vec<u8>, String> {
    let mut out = DELTA.to_vec();
    out.extend(parent);
    out.extend(new.ledger_header()?);
    let leaves = &new.leaf_commitments[old.leaf_commitments.len()..];
    out.extend((leaves.len() as u32).to_le_bytes());
    out.extend_from_slice(leaves.as_flattened());
    for (before, after) in [
        (&old.spent_nullifiers, &new.spent_nullifiers),
        (&old.consumed_auction_locks, &new.consumed_auction_locks),
    ] {
        let mut added: Vec<_> = after.difference(before).copied().collect();
        added.sort_unstable();
        out.extend((added.len() as u32).to_le_bytes());
        out.extend_from_slice(added.as_flattened());
    }
    rows(
        &mut out,
        new.vault_balances.iter().filter_map(|(key, n)| {
            (old.vault_balances.get(key) != Some(n)).then(|| (*key, n.to_le_bytes()))
        }),
    );
    rows(
        &mut out,
        new.payword_refunds.iter().filter_map(|(key, pos)| {
            (!old.payword_refunds.contains_key(key)).then(|| (*key, refund(*pos)))
        }),
    );
    let memos = &new.published_memos[old.published_memos.len()..];
    out.extend((memos.len() as u32).to_le_bytes());
    for memo in memos {
        out.extend((memo.len() as u32).to_le_bytes());
        out.extend_from_slice(memo);
    }
    let mut tickets = BTreeMap::new();
    for (&key, &tag) in &new.retained_exits {
        if old.retained_exits.get(&key) != Some(&tag) {
            tickets.insert(key, tag);
        }
    }
    for &key in old.retained_exits.keys() {
        if !new.retained_exits.contains_key(&key) {
            tickets.insert(key, [0; 32]);
        }
    }
    rows(&mut out, tickets.into_iter());
    if out.len() > MAX_LEDGER_BYTES {
        return Err("market delta too large".into());
    }
    Ok(out)
}

/// Keep the append-only payload contiguous and keyed records in wire order.
/// Hashing remains linear in ledger size since the root precedes the payload
/// in the frozen SHA-256 input. No full ledger buffer or marker sort per pin.
pub(crate) struct Image {
    header: Vec<u8>,
    leaves: Vec<Word>,
    spent: BTreeSet<Word>,
    locks: BTreeSet<Word>,
    balances: BTreeMap<Word, [u8; 8]>,
    refunds: BTreeMap<Word, [u8; 8]>,
    frames: usize,
    memos: Vec<u8>,
    tickets: BTreeMap<Word, Word>,
}

impl Image {
    pub(crate) fn checkpoint(bytes: &[u8], expected: Word) -> Result<Self, String> {
        let p = PinnedLedger::parse(bytes, expected)?;
        let mut memos = Vec::new();
        for memo in &p.memos {
            memos.extend((memo.len() as u32).to_le_bytes());
            memos.extend_from_slice(memo);
        }
        Ok(Self {
            header: bytes[..HEADER].to_vec(),
            leaves: p.commitments.to_vec(),
            spent: p.spent.iter().copied().collect(),
            locks: p.locks.iter().copied().collect(),
            balances: p
                .balances
                .into_iter()
                .map(|(k, v)| (k, v.to_le_bytes()))
                .collect(),
            refunds: p.refunds.into_iter().map(|(k, v)| (k, refund(v))).collect(),
            frames: p.memos.len(),
            memos,
            tickets: p.retained_exits,
        })
    }

    // Bind every changed section and its count to the same bytes export_ledger
    // would emit. Only a requested snapshot needs to flatten these slices.
    fn wire<T>(&self, f: impl FnOnce(&[&[u8]]) -> T) -> T {
        let counts = [
            self.leaves.len(),
            self.spent.len(),
            self.locks.len(),
            self.balances.len(),
            self.refunds.len(),
            self.frames,
            self.tickets.len(),
        ]
        .map(|n| (n as u32).to_le_bytes());
        let mut parts: Vec<&[u8]> =
            vec![DOMAIN, &self.header, &counts[0], self.leaves.as_flattened()];
        for (count, set) in [(&counts[1], &self.spent), (&counts[2], &self.locks)] {
            parts.push(count);
            parts.extend(set.iter().map(|key| key.as_slice()));
        }
        for (count, map) in [(&counts[3], &self.balances), (&counts[4], &self.refunds)] {
            parts.push(count);
            for (key, value) in map {
                parts.push(key);
                parts.push(value);
            }
        }
        parts.push(&counts[5]);
        parts.push(&self.memos);
        if !self.tickets.is_empty() {
            parts.push(&counts[6]);
            for (key, value) in &self.tickets {
                parts.push(key);
                parts.push(value);
            }
        }
        f(&parts)
    }

    pub(crate) fn bytes(&self) -> Vec<u8> {
        self.wire(|parts| parts[1..].concat())
    }

    pub(crate) fn apply(&mut self, bytes: &[u8], parent: Word) -> Result<Word, String> {
        let mut r = Reader(bytes);
        if r.take(8)? != DELTA || r.fixed::<32>()? != parent {
            return Err("wrong market journal predecessor".into());
        }
        let header = r.take(HEADER)?;
        if header[8..104] != self.header[8..104] {
            return Err("market journal changed deployment".into());
        }
        let added = r.words(LEAVES - self.leaves.len())?;
        if added.is_empty() {
            return Err("empty market journal append".into());
        }
        self.leaves.extend_from_slice(added);
        let leaves = self.leaves.len();
        for (limit, set) in [(MARKERS, &mut self.spent), (leaves / 2, &mut self.locks)] {
            for &key in r.markers(limit - set.len())? {
                if !set.insert(key) {
                    return Err("repeated market marker".into());
                }
            }
        }
        r.ordered(ASSETS, |r, k| {
            let next = r.fixed()?;
            if self.balances.insert(k, next) == Some(next) || self.balances.len() > ASSETS {
                return Err("invalid market balance change".into());
            }
            Ok(())
        })?;
        r.ordered(MEMOS.min(leaves) - self.refunds.len(), |r, k| {
            if self.refunds.insert(k, r.fixed()?).is_some() {
                return Err("repeated market refund".into());
            }
            Ok(())
        })?;
        let added = r.count(MEMOS.min(leaves) - self.frames)?;
        self.frames += added;
        for _ in 0..added {
            let len = r.count(V3_FRAME_LEN)?;
            self.memos.extend((len as u32).to_le_bytes());
            self.memos.extend_from_slice(r.take(len)?);
        }
        r.ordered(self.refunds.len(), |r, k| {
            let tag = r.fixed()?;
            if tag == [0; 32] {
                self.tickets.remove(&k).ok_or("unknown market ticket")?;
            } else if !self.refunds.contains_key(&k) || self.tickets.insert(k, tag) == Some(tag) {
                return Err("invalid market ticket change".into());
            }
            Ok(())
        })?;
        let magic = if self.tickets.is_empty() {
            MAGIC
        } else {
            RESERVED_MAGIC
        };
        if !r.0.is_empty() || &header[..8] != magic {
            return Err("invalid market delta framing".into());
        }
        self.header.copy_from_slice(header);
        Ok(self.wire(sha256))
    }
}
