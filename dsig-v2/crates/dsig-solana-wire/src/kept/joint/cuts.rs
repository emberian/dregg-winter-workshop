// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recover the boundaries of the proposed joint settlements after the
//! receipt, staging account and outbox have closed.
//!
//! Use an authenticated starting cut and an independently finalized vault.
//! For each settlement the caller supplies the exact accepted 608 bytes,
//! either from an immutable program-owned row at the expected address or
//! by opening a separately authenticated digest. Nothing here authenticates
//! an arbitrary RPC answer, installs a policy, checks a proof, or supplies
//! a missing header body. The current vault has no such archive.

use super::{INPUT, Opening};
use crate::bridge_vault::VaultV3;
use crate::keccak::{Digest, Keccak256Oracle};

/// The part of a finalized vault that locates the end of a replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    pub vault: Digest,
    pub batch: u64,
    pub root: Digest,
    pub consumed: u64,
    pub reference_slot: u64,
}

impl Position {
    pub fn read(vault: Digest, v: &VaultV3) -> Self {
        Self {
            vault,
            batch: v.batch_seq,
            root: v.state_root,
            consumed: v.consumed_seq,
            reference_slot: v.last_l1_ref_slot,
        }
    }
}

/// Logical history at one raw settlement boundary. Use the real genesis
/// values or an authenticated checkpoint, including both header links.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cut {
    pub position: Position,
    pub next: u64,
    pub trail: Digest,
    pub deposit_chain: Digest,
}

impl Cut {
    /// Compare both sides of the boundary before advancing. The row's
    /// pre-rotation parameters are authenticated by its original acceptance.
    pub fn advance(self, row: &Opening<'_>) -> Option<Self> {
        let p = self.position;
        let s = row.statement();
        let b = row.context();
        let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("context word"));
        if p.batch > self.next || p.vault != s.instance_id || p.root != s.pre_root
            || p.root == s.post_root || p.batch != word(0) || self.next != word(8)
            || p.consumed != word(24) || self.trail != b[32..64] || self.deposit_chain != b[96..128]
            || p.reference_slot > s.l1_ref_slot
        {
            return None;
        }
        // Opening::read checked next < end, consumed <= consumed_to
        // and batch != u64::MAX in this same preimage.
        Some(Self {
            position: Position {
                vault: p.vault,
                batch: p.batch.checked_add(1)?,
                root: s.post_root,
                consumed: s.consumed_to,
                reference_slot: s.l1_ref_slot,
            },
            next: word(16),
            trail: b[64..96].try_into().ok()?,
            deposit_chain: b[128..160].try_into().ok()?,
        })
    }
}

/// With only a durable digest the corresponding bytes must still be
/// available elsewhere. Hash the whole opening, including its placement.
pub fn open_digest(h: &impl Keccak256Oracle, accepted: &Digest, bytes: &[u8]) -> Option<[u8; INPUT]> {
    let row: &[u8; INPUT] = bytes.try_into().ok()?;
    (h.keccak256(row) == *accepted).then_some(*row)
}

/// Fetch exactly one accepted row per raw settlement. A missing row stops
/// recovery even if the final state can also be reached by another history.
/// No lookup at or beyond the finalized batch is needed.
pub fn recover(
    mut cut: Cut, end: Position, mut accepted: impl FnMut(&Digest, u64) -> Option<[u8; INPUT]>,
) -> Option<Cut> {
    if cut.position.vault != end.vault || cut.position.batch > cut.next || cut.position.batch > end.batch {
        return None;
    }
    for batch in cut.position.batch..end.batch {
        cut = cut.advance(&Opening::read(&accepted(&end.vault, batch)?)?)?;
    }
    (cut.position == end).then_some(cut)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    fn example() -> (Cut, Cut, Cut, [[u8; INPUT]; 2]) {
        let cut = |i: u8, next| Cut {
            position: Position {
                vault: [41; 32],
                batch: u64::from(i),
                root: [i + 1; 32],
                consumed: u64::from(i),
                reference_slot: 100 + u64::from(i),
            },
            next,
            trail: [31 + i; 32],
            deposit_chain: [61 + i; 32],
        };
        let row = |a: Cut, b: Cut| {
            let mut input = [0; INPUT];
            input[..8].copy_from_slice(b"SSQJNT01");
            input[8..40].copy_from_slice(&a.position.vault);
            input[40..72].copy_from_slice(&a.position.root);
            input[72..104].copy_from_slice(&b.position.root);
            input[184..216].fill(7);
            input[216..248].copy_from_slice(&b.deposit_chain);
            input[248..256].copy_from_slice(&b.position.consumed.to_le_bytes());
            input[256..264].copy_from_slice(&b.position.reference_slot.to_le_bytes());
            input[264..272].copy_from_slice(&a.position.batch.to_le_bytes());
            input[272..280].copy_from_slice(&a.next.to_le_bytes());
            input[280..288].copy_from_slice(&b.next.to_le_bytes());
            input[288..296].copy_from_slice(&a.position.consumed.to_le_bytes());
            input[296..328].copy_from_slice(&a.trail);
            input[328..360].copy_from_slice(&b.trail);
            input[360..392].copy_from_slice(&a.deposit_chain);
            input[392..424].copy_from_slice(&b.deposit_chain);
            input[424..456].fill(3);
            input[464..496].fill(7);
            input[576..].fill(9);
            input
        };
        let (a, b, c) = (cut(0, 0), cut(1, 1), cut(2, 9));
        (a, b, c, [row(a, b), row(b, c)])
    }

    #[test]
    fn only_the_retained_rows_survive() {
        let (a, b, c, rows) = example();
        let mut reads = 0;
        let got = recover(a, c.position, |vault, i| {
            assert_eq!(vault, &a.position.vault);
            assert_eq!(i, reads);
            reads += 1;
            Some(rows[i as usize])
        });
        assert_eq!(got, Some(c));
        assert_eq!(reads, 2);
        assert_eq!(recover(a, b.position, |i, n| { assert_eq!((*i, n), (a.position.vault, 0)); Some(rows[0]) }), Some(b));
        assert_eq!(recover(b, c.position, |_, n| { assert_eq!(n, 1); Some(rows[1]) }), Some(c));
        assert_eq!(recover(c, c.position, |_, _| panic!("read past finality")), Some(c));
        assert_eq!(recover(a, c.position, |_, _| None), None);
        assert_eq!(recover(a, c.position, |_, _| Some(rows[1])), None);
        let wrong = Position { consumed: 3, ..c.position };
        assert_eq!(recover(a, wrong, |_, i| Some(rows[i as usize])), None);
    }

    #[test]
    fn every_predecessor_field_must_link() {
        let (a, _, c, rows) = example();
        for at in [8, 40, 264, 272, 288, 296, 360] {
            let mut altered = rows;
            altered[1][at] ^= 1;
            assert!(Opening::read(&altered[1]).is_some());
            assert_eq!(recover(a, c.position, |_, i| Some(altered[i as usize])), None, "byte {at}");
        }
        let mut altered = rows;
        altered[1][256..264].copy_from_slice(&100u64.to_le_bytes());
        let earlier = Position { reference_slot: 100, ..c.position };
        assert_eq!(recover(a, earlier, |_, i| Some(altered[i as usize])), None);
    }

    #[test]
    fn the_digest_needs_its_own_available_preimage() {
        let (a, _, c, rows) = example();
        let tags = rows.map(|row| H.keccak256(&row));
        let from = |r: &[[u8; INPUT]]| recover(a, c.position, |_, i| {
            open_digest(&H, &tags[i as usize], r.get(i as usize)?)
        });
        assert_eq!(from(&rows), Some(c));
        assert_eq!(from(&rows[..1]), None);
        assert_eq!(open_digest(&H, &tags[0], &tags[0]), None);
        let mut changed = rows;
        changed[1][328] ^= 1; // same state, raw index, header count and kept
        assert_eq!(from(&changed), None);
        // Only an accepted row can authorize the final trail. The live
        // vault's state alone does not pick it out.
        assert_ne!(recover(a, c.position, |_, i| Some(changed[i as usize])).unwrap().trail, c.trail);
    }
}
