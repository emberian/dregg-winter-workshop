// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host checks for the proposed `SettleV3JointOpening` book. This reader
//! neither accepts proofs nor extends an installed V3 receipt. Its caller
//! must authenticate the book, predecessor, logical history and Flow deal.
//! The private preimage is never an authority for any of those inputs.

use super::{Kept, stage::Plan};
use crate::{
    bridge_vault::{MAX_SEAL_WINDOW_LOG2_V3, SettleStatementV3},
    keccak::{Digest, Keccak256Oracle},
};
use alloc::vec::Vec;

pub mod cuts;

/// Tag, 32 unchanged V3 words, 39 context words, four records digest words.
pub const INPUT: usize = 608;
pub const CONTEXT: usize = 312;
pub const PUBLIC_WORDS: usize = 36;
const TAG: &[u8; 8] = b"SSQJNT01";

/// A canonical opening of the digest at public words 32..36. Borrow the
/// bytes so that a re-encoding cannot lose a high bit or an extra word.
pub struct Opening<'a> {
    raw: &'a [u8; INPUT],
    statement: SettleStatementV3,
}

impl<'a> Opening<'a> {
    /// Enforce the full widths and the shape of the Lean reference. A
    /// coupled opening also needs a nonempty installed window. Authorization
    /// of its descriptor and the range of each actual header are separate.
    pub fn read(input: &'a [u8]) -> Option<Self> {
        let raw: &[u8; INPUT] = input.try_into().ok()?;
        if raw.first_chunk::<8>()? != TAG {
            return None;
        }
        let statement = SettleStatementV3::from_bytes(raw[8..264].try_into().ok()?)?;
        let word = |i: usize| u64::from_le_bytes(raw[i * 8..][..8].try_into().expect("fixed input word"));
        let (batch, first, past, consumed) = (word(33), word(34), word(35), word(36));
        let (log, mode) = (word(66), word(67));
        if batch == u64::MAX || first >= past || consumed > statement.consumed_to
            || log > u64::from(MAX_SEAL_WINDOW_LOG2_V3) || mode > 2
            || (mode == 0) != (raw[544..576] == [0; 32])
            || (mode == 1 && (log == 0 || raw[496..528] == [0; 32]))
        {
            return None;
        }
        Some(Self { raw, statement })
    }

    pub fn statement(&self) -> &SettleStatementV3 {
        &self.statement
    }

    /// Includes placement, both history and deposit links, and the
    /// installed context before rotation. Excludes the records digest.
    pub fn context(&self) -> &'a [u8; CONTEXT] {
        self.raw[264..576].try_into().expect("fixed context")
    }

    pub fn records_digest(&self) -> &'a Digest {
        self.raw.last_chunk().expect("fixed records digest")
    }

    pub fn public_words(&self, h: &impl Keccak256Oracle) -> [u64; PUBLIC_WORDS] {
        let mut out = [0; PUBLIC_WORDS];
        out[..32].copy_from_slice(&self.statement.to_words());
        out[32..].copy_from_slice(&crate::claim_run::dg(&h.keccak256(self.raw)));
        out
    }

    /// Strict state ABI comparison. Use a separately checked execution's
    /// public values. The old twenty-output span is a different book.
    pub fn matches_run(
        &self, h: &impl Keccak256Oracle, args: &[u64], pre: &[u64], post: &[u64], outs: &[u64],
    ) -> bool {
        let w = self.public_words(h);
        args == &w[..4] && pre == &w[4..8] && post == &w[8..12] && outs == &w[12..]
    }

    /// Plan writes only for the exact public statement and an independently
    /// reconstructed context. Hints are derived after checking the section.
    pub fn plan_records(
        &self, h: &impl Keccak256Oracle, public: &[u64], expected: &[u8; CONTEXT],
        table: Kept, section: Vec<u8>,
    ) -> Option<Plan> {
        if self.context() != expected || public != self.public_words(h).as_slice() {
            return None;
        }
        table.plan(h, &self.statement.pre_root, &self.statement.post_root, self.records_digest(), section)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;
    use crate::kept::{Accounts, Blocks};
    use crate::ledger_run::bytes;

    fn fixture() -> ([u8; INPUT], Kept, Vec<u8>) {
        let table = Kept { accounts: Accounts::new(Vec::new()).unwrap(), blocks: Blocks::default() };
        let mut after = table.clone();
        after.blocks.sums[1] = 1;
        let section = after.blocks.to_bytes().to_vec();
        let mut b = [0; INPUT];
        b[..8].copy_from_slice(TAG);
        b[8..40].fill(1);
        b[40..72].copy_from_slice(&bytes(&table.root()));
        b[72..104].copy_from_slice(&bytes(&after.root()));
        b[264..272].copy_from_slice(&1u64.to_le_bytes());
        b[272..280].copy_from_slice(&1u64.to_le_bytes());
        b[280..288].copy_from_slice(&9u64.to_le_bytes());
        b[424..456].fill(3);
        b[464..496].fill(7);
        b[496..528].fill(8);
        b[528] = 4;
        b[536] = 2;
        b[544..576].fill(15);
        b[576..].copy_from_slice(&H.keccak256(&section));
        (b, table, section)
    }

    #[test]
    fn all_words_and_the_abi_are_bound() {
        let (b, _, _) = fixture();
        let o = Opening::read(&b).unwrap();
        let w = o.public_words(&H);
        assert_eq!(w[..32], o.statement().to_words());
        assert_eq!(bytes(w[32..].try_into().unwrap()), H.keccak256(&b));
        let agrees = |v: &Opening<'_>| v.matches_run(&H, &w[..4], &w[4..8], &w[8..12], &w[12..]);
        assert!(agrees(&o));
        for i in 0..76 {
            let mut changed = b;
            changed[8 * i] ^= 1;
            assert!(!Opening::read(&changed).is_some_and(|v| agrees(&v)), "word {i}");
        }
        for i in 0..PUBLIC_WORDS {
            let mut changed = w;
            changed[i] ^= 1 << 63;
            assert!(!o.matches_run(&H, &changed[..4], &changed[4..8], &changed[8..12], &changed[12..]));
        }
        for n in [20, 23] {
            assert!(!o.matches_run(&H, &w[..4], &w[4..8], &w[8..12], &w[12..12+n]));
        }
        assert!(!o.matches_run(&H, &w[..4], &w[4..8], &w[8..12], &[&w[12..], &[0]].concat()));
        assert!(!o.matches_run(&H, &w[..3], &w[3..8], &w[8..12], &w[12..]));
    }

    #[test]
    fn refuse_noncanonical_modes_widths_and_empty_ranges() {
        let (mut b, _, _) = fixture();
        assert!(Opening::read(&b[1..]).is_none());
        assert!(Opening::read(&b[..607]).is_none());
        assert!(Opening::read(&[b.as_slice(), &[0]].concat()).is_none());
        for (i, value) in [(0, 0), (21, 1 << 32), (33, u64::MAX), (35, 1), (36, 1),
            (66, 9), (66, 256), (67, 3), (67, 258), (67, 0)] {
            let mut change = b;
            change[i*8..i*8+8].copy_from_slice(&value.to_le_bytes());
            assert!(Opening::read(&change).is_none(), "word {i}");
        }
        b[536] = 1;
        assert!(Opening::read(&b).is_some());
        b[528] = 0;
        assert!(Opening::read(&b).is_none());
        b[528] = 4;
        b[496..528].fill(0);
        assert!(Opening::read(&b).is_none());
        b[536] = 2;
        assert!(Opening::read(&b).is_some());
        b[544..576].fill(0);
        assert!(Opening::read(&b).is_none());
        b[536] = 0;
        assert!(Opening::read(&b).is_some());
    }

    #[test]
    fn records_and_placement_must_match_the_same_public_input() {
        let (b, table, section) = fixture();
        let o = Opening::read(&b).unwrap();
        let w = o.public_words(&H);
        let plan = |v: &Opening<'_>, words: &[u64], data| {
            v.plan_records(&H, words, o.context(), table.clone(), data)
        };
        let p = plan(&o, &w, section.clone()).unwrap();
        assert_eq!(bytes(&p.after.root()), o.statement().post_root);
        assert!(plan(&o, &w[..32], section.clone()).is_none());
        let mut moved = b;
        moved[328] ^= 1;
        let v = Opening::read(&moved).unwrap();
        // Even a fresh digest of another history is not our context.
        assert!(plan(&v, &v.public_words(&H), section.clone()).is_none());
        let mut wrong = section;
        wrong[0] ^= 1;
        assert!(plan(&o, &w, wrong.clone()).is_none());
        moved = b;
        moved[576..].copy_from_slice(&H.keccak256(&wrong));
        let v = Opening::read(&moved).unwrap();
        assert!(plan(&v, &w, wrong.clone()).is_none());
        // Digest and bytes now agree, but the final ledger root still differs.
        assert!(plan(&v, &v.public_words(&H), wrong).is_none());
    }
}
