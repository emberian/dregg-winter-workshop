// SPDX-License-Identifier: AGPL-3.0-or-later
//! A committee's word for a settlement of the seven-instruction vault (Lean `SolanaSquaredBook/SettleV3`: `settleOf`, `Approved`).
//!
//! The committee of such a vault is a key of several of the ledger's own one-time keys ([`key_of_several`]), and the vault holds its 32 bytes. Its members sign one digest: the
//! statement's roots, the successor's commitment, the exits, the counts and the inbox, the root of the data that the batch publishes, with the number of the one-time key they sign with, sealed with the instance. The committee's own
//! root is not in it: a signature is of a key that the root is made of. All that sign have the same number, and a member that is listed as often as it weighs signs once for all its places.

use dsig_solana_wire::bridge_vault::SettleStatementV3;
use dsig_solana_wire::claim_run::{bytes, dg};

use super::closed::{key_of_several, seal};
use super::{Root, Signature, chain, sig_ok};

/// What the members sign of the settlement `s` of a batch that publishes what has the root `data` ([`data_root`](crate::solana_squared::batch::data_root)), with their one-time keys number `nonce`, in the
/// instance `inst`. The vault does not see `data`: the program reads it beside the signatures, so whoever has those knows which data the quorum answers for.
pub fn settlement_word(s: &SettleStatementV3, data: &[u8; 32], nonce: u64, inst: &Root) -> Root {
    let said = chain(&[
        dg(&s.pre_root),
        dg(&s.post_root),
        dg(&s.next_committee_or_enc_update),
        dg(&s.exits_merkle_root),
        [u64::from(s.exits_count), s.exits_sol_total, s.consumed_to, s.l1_ref_slot],
        dg(&s.consumed_inbox_chain),
        dg(data),
        [18, nonce, 0, 0],
    ]);
    seal(&said, inst)
}

/// The key of several it is, how many of its places sign, each place's key and its signature if it signs, and the number of the one-time keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Approval {
    pub threshold: u64,
    pub members: Vec<(Root, Option<Signature>)>,
    pub nonce: u64,
}

impl Approval {
    /// The committee's root, as the vault holds it. `None`: no such key says anything.
    pub fn root(&self) -> Option<[u8; 32]> {
        key_of_several(self.threshold, &self.members.iter().map(|m| m.0).collect::<Vec<_>>()).map(|k| *bytes(&k))
    }

    /// Whether the program takes this for the word of the committee `committee` on `word` (Lean `Says` of a key of several): every signature there is good, and there are enough.
    pub fn check(&self, committee: &[u8; 32], word: &Root) -> Result<(), String> {
        if self.root().as_ref() != Some(committee) {
            return Err("the word of another committee".into());
        }
        let signed: Vec<_> = self.members.iter().filter_map(|(k, s)| Some((k, s.as_ref()?))).collect();
        if signed.iter().any(|(k, s)| !sig_ok(k, self.nonce, word, s)) {
            return Err("a signature that is not a member's of this settlement".into());
        }
        if (signed.len() as u64) < self.threshold {
            return Err(format!("{} of the committee's places signed, and {} have to", signed.len(), self.threshold));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::step::Keys;

    const DATA: [u8; 32] = [13; 32];

    fn statement() -> SettleStatementV3 {
        SettleStatementV3 {
            instance_id: [1; 32],
            pre_root: [2; 32],
            post_root: [3; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: [4; 32],
            exits_count: 5,
            exits_sol_total: 6,
            proved_committee_root: [7; 32],
            consumed_inbox_chain: [8; 32],
            consumed_to: 9,
            l1_ref_slot: 10,
        }
    }

    /// Everything of the statement that the instance does not say is signed, but the root of who signs.
    #[test]
    fn the_word_is_of_every_word_of_the_statement() {
        let (s, inst) = (statement(), [11; 4]);
        let word = settlement_word(&s, &DATA, 4, &inst);
        let others = [
            SettleStatementV3 { pre_root: [9; 32], ..s },
            SettleStatementV3 { post_root: [9; 32], ..s },
            SettleStatementV3 { next_committee_or_enc_update: [9; 32], ..s },
            SettleStatementV3 { exits_merkle_root: [9; 32], ..s },
            SettleStatementV3 { exits_count: 50, ..s },
            SettleStatementV3 { exits_sol_total: 50, ..s },
            SettleStatementV3 { consumed_inbox_chain: [9; 32], ..s },
            SettleStatementV3 { consumed_to: 50, ..s },
            SettleStatementV3 { l1_ref_slot: 50, ..s },
        ];
        assert!(others.iter().all(|o| settlement_word(o, &DATA, 4, &inst) != word));
        assert_ne!(settlement_word(&s, &DATA, 5, &inst), word);
        assert_ne!(settlement_word(&s, &DATA, 4, &[12; 4]), word);
        assert_ne!(settlement_word(&s, &[14; 32], 4, &inst), word);
        assert_eq!(settlement_word(&SettleStatementV3 { proved_committee_root: [0; 32], ..s }, &DATA, 4, &inst), word);
    }

    /// A member that is listed twice counts twice by one signature; too few places, another word and another committee are refused.
    #[test]
    fn places_are_counted() {
        let keys = [21, 22, 23].map(|n| Keys::new([n; 32]));
        let word = settlement_word(&statement(), &DATA, 4, &[11; 4]);
        let by = |who: [bool; 3]| {
            let signed = keys.each_ref().map(|k| k.sign(4, &word).unwrap());
            Approval { threshold: 3, members: [0, 0, 1, 2].iter().map(|&i| (keys[i].vk(), who[i].then(|| signed[i].clone()))).collect(), nonce: 4 }
        };
        let root = by([true; 3]).root().unwrap();
        by([true, false, true]).check(&root, &word).unwrap();
        assert!(by([false, true, true]).check(&root, &word).unwrap_err().contains("2 of the committee's places"));
        assert!(by([true; 3]).check(&[0; 32], &word).is_err());
        assert!(by([true; 3]).check(&root, &[1; 4]).is_err());
        assert!(Approval { nonce: 5, ..by([true; 3]) }.check(&root, &word).is_err());
    }
}
