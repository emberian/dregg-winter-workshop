// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committee's word for several batches that settle at once on a custody vault, gathered by whoever settles them ([`crate::quorum_seat::joined`]).
use std::collections::BTreeMap;

use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::{Root, Signature, sig_ok};

use crate::quorum_seat::{Part, Quorum, Settlement, joined, span_slot};
use crate::terms::Shares;
use crate::wire::WireMsg;

/// The batches `first..=last` and what the members said of them so far.
pub(super) struct Joint {
    pub first: u64,
    pub last: u64,
    pub settles: Settlement,
    slot: u64,
    words: BTreeMap<u32, Signature>,
    since_ms: u64,
    asked_ms: Option<u64>,
}

impl Joint {
    pub fn new(shares: &Shares, inst: &Root, parts: &[Part], now_ms: u64) -> Result<Self, String> {
        let (Some(first), Some(last)) = (parts.first(), parts.last()) else { return Err("no batch".into()) };
        let slot = span_slot(shares, first.seq, last.seq).ok_or("no joint slot for this prefix")?;
        let settles = joined(shares, inst, parts)?;
        Ok(Joint { first: first.seq, last: last.seq, settles, slot, words: BTreeMap::new(), since_ms: now_ms, asked_ms: None })
    }

    /// A timed-out request might already have used its slot. Skip every
    /// length in that slot, even when it covers all lengths from 3 to 64.
    pub fn shorter(&self) -> usize {
        1 << (self.slot - 1)
    }

    /// Whom to ask now, and what: the members that said nothing yet, again after `every_ms`.
    pub fn asks(&mut self, members: u32, now_ms: u64, every_ms: u64) -> Vec<(u32, WireMsg)> {
        if self.asked_ms.is_some_and(|t| now_ms.saturating_sub(t) < every_ms) {
            return vec![];
        }
        self.asked_ms = Some(now_ms);
        (0..members).filter(|i| !self.words.contains_key(i)).map(|i| (i, WireMsg::AskSpan { first: self.first, last: self.last })).collect()
    }

    /// A member's signature. One of other batches is none of this span's, and is passed over.
    pub fn hears(&mut self, quorum: &Quorum, member: u32, first: u64, last: u64, signature: &[u8]) -> Result<(), String> {
        if (first, last) != (self.first, self.last) || self.words.contains_key(&member) {
            return Ok(());
        }
        let by = Signature::from_bytes(signature).ok_or("not a one-time signature")?;
        let (key, _) = quorum.members.get(member as usize).ok_or("no such member")?;
        if !sig_ok(key, self.settles.nonce, &self.settles.word, &by) {
            return Err(format!("not member {member}'s signature of what the batches {} to {} settle as here", self.first, self.last));
        }
        self.words.insert(member, by);
        Ok(())
    }

    pub fn approval(&self, quorum: &Quorum) -> Option<Approval> {
        quorum.approval(&self.words, self.settles.nonce)
    }

    /// Too few members can sign it: some were started again since and do not have its batches any more. Fewer batches settle then.
    pub fn is_late(&self, quorum: &Quorum, now_ms: u64, patience_ms: u64) -> bool {
        self.approval(quorum).is_none() && now_ms.saturating_sub(self.since_ms) >= patience_ms
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::quorum_seat::nonce_of;
    use dsig_solana_wire::bridge_vault::SettleStatementV3;
    use panzk_zkvm::solana_squared::step::Keys;

    /// Two of three members are enough, whoever they are; another span's signature, a stranger's and a batch's alone are not taken; and only those are asked again that said nothing.
    #[test]
    fn the_word_for_two_batches_is_gathered() {
        let (shares, inst) = (Shares { first: 64, each: 64 }, [7; 4]);
        let members = [1u8, 2, 3].map(|i| Keys::of_generation([i; 32], 0, 0));
        let quorum = Quorum::each(members.iter().map(|k| k.vk()).collect(), 2).unwrap();
        let part = |seq: u64| {
            let statement = SettleStatementV3 {
                instance_id: [1; 32], pre_root: [seq as u8 + 1; 32], post_root: [seq as u8 + 2; 32], next_committee_or_enc_update: [0; 32],
                exits_merkle_root: [0; 32], exits_count: 0, exits_sol_total: 0, proved_committee_root: quorum.root(), consumed_inbox_chain: [0; 32], consumed_to: 0, l1_ref_slot: seq,
            };
            Part { seq, settlement: Settlement { statement, data: [seq as u8; 32], nonce: nonce_of(&shares, seq, 0).unwrap(), word: [seq; 4] }, exits: vec![] }
        };
        let mut j = Joint::new(&shares, &inst, &[part(4), part(5)], 0).unwrap();
        assert_eq!((j.first, j.last), (4, 5));
        assert_eq!(j.shorter(), 1);
        let ordinary = Shares { first: 256, each: 256 };
        let parts = (0..64).map(part).collect::<Vec<_>>();
        for n in 3..=64 {
            let long = Joint::new(&ordinary, &inst, &parts[..n], 0).unwrap();
            assert_eq!(long.shorter(), 2);
            let retry = Joint::new(&ordinary, &inst, &parts[..long.shorter()], 0).unwrap();
            assert_ne!(long.settles.nonce, retry.settles.nonce);
        }
        assert_eq!(j.asks(3, 0, 100).len(), 3);
        assert!(j.asks(3, 99, 100).is_empty());
        let signs = |i: usize, nonce, word: &Root| members[i].sign(nonce, word).unwrap().to_bytes();
        let (nonce, word) = (j.settles.nonce, j.settles.word);
        assert!(j.hears(&quorum, 0, 4, 5, &signs(1, nonce, &word)).is_err(), "another member's");
        assert!(j.hears(&quorum, 0, 4, 5, &signs(0, nonce_of(&shares, 5, 0).unwrap(), &word)).is_err(), "by the number of the batch alone");
        j.hears(&quorum, 0, 3, 5, &signs(0, nonce, &word)).unwrap();
        assert_eq!(j.asks(3, 100, 100).len(), 3, "what is of other batches says nothing of these");
        j.hears(&quorum, 0, 4, 5, &signs(0, nonce, &word)).unwrap();
        assert!(j.approval(&quorum).is_none() && !j.is_late(&quorum, 399, 400) && j.is_late(&quorum, 400, 400));
        assert_eq!(j.asks(3, 200, 100).iter().map(|a| a.0).collect::<Vec<_>>(), [1, 2]);
        j.hears(&quorum, 2, 4, 5, &signs(2, nonce, &word)).unwrap();
        j.approval(&quorum).unwrap().check(&quorum.root(), &word).unwrap();
        assert!(!j.is_late(&quorum, 1_000, 400));
        // Batches that do not follow are no span.
        assert!(Joint::new(&shares, &inst, &[part(5), part(6)], 0).is_ok() && Joint::new(&shares, &inst, &[part(4), part(6)], 0).is_err());
    }
}
