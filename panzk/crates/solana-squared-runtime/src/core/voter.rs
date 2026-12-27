// SPDX-License-Identifier: AGPL-3.0-or-later
//! A staker's key, as it signs statements that blocks are certified ([`Named`]): one a number, over any restart, on any disk.
//!
//! Two statements of one number with one staker's signature take its whole bond. So before a signature is made, the statement it is of is durable
//! ([`Records`]), and after that the key signs that statement again and nothing else of its number or of one before. The same bytes make the same signature, so what
//! was lost on the way is made again.
//!
//! The record is beside the key's file and not in the node's directory: it goes where the key goes, a node whose directory was lost or made
//! anew does not forget what the key said, and of two nodes that were given one key the second does not start.

use std::path::Path;

use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::certified::{NAMED_BYTES, Named, Signed};

use crate::durable::Records;

type Key = [u8; 32];

pub struct Voter {
    key: SigningKey,
    records: Records,
    /// The record's name: there is one an instance.
    name: String,
    last: Option<Named>,
}

impl Voter {
    /// `key` as it signs for `instance`, with what it signed before in `dir`.
    pub fn open(key: SigningKey, instance: &Key, dir: &Path) -> Result<Self, String> {
        let why = |e: std::io::Error| format!("what this key signed: {e}");
        let records = Records::open(dir).map_err(why)?;
        let name = hex::encode(instance);
        let read = |b: Vec<u8>| {
            let b: &[u8; NAMED_BYTES] = b[..].try_into().ok()?;
            Named::from_bytes(b).filter(|n| n.statement.instance == *instance)
        };
        let last = records.get(&name).map_err(why)?.map(|b| read(b).ok_or("what this key signed is not a statement of this instance")).transpose()?;
        Ok(Voter { key, records, name, last })
    }

    pub fn staker(&self) -> Key {
        self.key.verifying_key().to_bytes()
    }

    fn signed(&self, named: Named) -> Signed {
        Signed { named, staker: self.staker(), signature: self.key.sign(&named.statement.to_bytes()).to_bytes() }
    }

    /// The last statement it signed, or was about to when the node went down.
    pub fn last(&self) -> Option<Signed> {
        self.last.map(|n| self.signed(n))
    }

    /// Sign `named`. `None` where the key signed another of its number, or one of a later number. On an error it has signed nothing and may be asked again.
    pub fn sign(&mut self, named: Named) -> Result<Option<Signed>, String> {
        let cand_bytes = named.to_bytes();
        let cand_dg = crate::honest_cores::digest_words4("solana-squared.voter-named/v1", &cand_bytes);
        let last_dg = self
            .last
            .as_ref()
            .map(|l| (l.statement.number, crate::honest_cores::digest_words4("solana-squared.voter-named/v1", &l.to_bytes())));
        match crate::honest_cores::voter_decide(last_dg.as_ref().map(|(n, d)| (*n, d)), named.statement.number, &cand_dg) {
            crate::honest_cores::HonestDecision::Refuse => return Ok(None),
            crate::honest_cores::HonestDecision::Replay => {
                if self.last.as_ref() != Some(&named) {
                    return Ok(None);
                }
            }
            crate::honest_cores::HonestDecision::WriteThenSign => {
                self.records.put(&self.name, &cand_bytes).map_err(|e| format!("a statement is not signed before the disk has it: {e}"))?;
                self.last = Some(named);
            }
        }
        Ok(Some(self.signed(named)))
    }

    #[cfg(test)]
    pub fn stop_after(&mut self, step: crate::durable::Step) {
        self.records.stop_after(step);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::Step;
    use dsig_solana_wire::finality::Final;

    fn named(before: &Final, slot: u64, block: u8) -> Named {
        Named::after(before, slot, [block; 32], [9; 32]).unwrap()
    }

    /// Wherever the machine stops while a statement is made durable, and whether the node goes on or starts again: of all the signatures that ever left, no two are of
    /// one number and different statements, and the number can still be signed.
    #[test]
    fn no_two_statements_of_a_number_wherever_the_machine_stops() {
        let g = Final::genesis([7; 32], [3; 32]);
        for step in Step::ALL {
            for restart in [false, true] {
                let dir = tempfile::tempdir().unwrap();
                let open = || Voter::open(SigningKey::from_bytes(&[1; 32]), &[7; 32], dir.path()).unwrap();
                let mut v = open();
                let first = named(&g, 3, 1);
                let mut out = vec![v.sign(first).unwrap().unwrap()];
                let (a, b) = (named(&first.statement, 13, 2), named(&first.statement, 14, 3));
                v.stop_after(step);
                assert!(v.sign(a).is_err());
                if restart {
                    drop(v);
                    v = open();
                }
                // It is offered another block for the number, and then the first one again.
                let other = v.sign(b).unwrap();
                let same = v.sign(a).unwrap();
                assert!(other.is_some() != same.is_some(), "{step:?}");
                // After a restart the disk says which. Without one nothing was signed, and the number is free.
                assert_eq!(same.is_some(), restart && ![Step::Written, Step::Linked].contains(&step), "{step:?}");
                out.extend(other.into_iter().chain(same));
                assert!(v.sign(first).unwrap().is_none(), "a number behind it");
                for x in &out {
                    assert!(x.holds() && out.iter().all(|y| !x.named.statement.conflicts(&y.named.statement)));
                }
            }
        }
    }

    #[test]
    fn the_record_goes_with_the_key() {
        let g = Final::genesis([7; 32], [3; 32]);
        let dir = tempfile::tempdir().unwrap();
        let key = || SigningKey::from_bytes(&[1; 32]);
        let mut v = Voter::open(key(), &[7; 32], dir.path()).unwrap();
        let said = v.sign(named(&g, 3, 1)).unwrap();
        assert!(Voter::open(key(), &[7; 32], dir.path()).is_err(), "a second node with the key");
        drop(v);
        // For another instance it has said nothing.
        let mut other = Voter::open(key(), &[8; 32], dir.path()).unwrap();
        assert!(other.last().is_none() && other.sign(named(&Final::genesis([8; 32], [3; 32]), 3, 2)).unwrap().is_some());
        drop(other);
        assert_eq!(Voter::open(key(), &[7; 32], dir.path()).unwrap().last(), said);
        // What does not read stops the node: it is not as if nothing had been said.
        std::fs::write(dir.path().join(hex::encode([7; 32])), b"SSQREC01").unwrap();
        assert!(Voter::open(key(), &[7; 32], dir.path()).is_err());
    }
}
