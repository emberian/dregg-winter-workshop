// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the operator settles for nothing (Lean `PanZk.Zkvm.SettlingPurse`).
//!
//! A batch costs its settler the same whatever is in it: some 930,000 lamports of fees on a vault that checks proofs, and where it pays anybody the rent of its record, 782,800 on Devnet, which L1 has until
//! the last of its exits is claimed: for good, where one is to an address that cannot be paid. A batch that draws the ledger's fees ([`crate::book::Env::draws`]) pays its settler with them. One that nobody
//! pays for is a gift, and a deposit of one lamport asks for one. The sequencer gives [`PurseToml::burst`] at once, and one more every [`PurseToml::every_ms`]: whoever sends whatever,
//! by time `t` it has given no more than `burst + t / every` (Lean `spent_is_bounded`). What comes in when nothing is left shares the next batch, which is there after `every` at most
//! (`nobody_waits_longer`), as far as that has room: in the room `open` for eight deposits to accounts of keys and four to others. The rest waits for the batches after it (`waits_for_those_ahead`).
//!
//! Who does not want to wait pays for the batch, by a transfer that leaves the ledger for [`SETTLER`]: a batch with [`PurseToml::settle_lamports`] of those is made at once and takes nothing out of the
//! purse, and L1 pays them to the key that settled it (Lean `settler_is_who_carried`).
//!
//! A batch that the vault's window asks for takes nothing out either: the entries of L1's queue may not wait for longer than that, or nothing settles any more. The sequencer makes it when the oldest has
//! waited for half of the window. So a stranger who keeps a queue waiting for so long is given one more batch in every four entries' time, which is one in 80 slots of Devnet (Lean
//! `Boundary.pressed_are_bounded`).
//!
//! Where there are many producers each has a purse of its own, and a scheduled batch that nobody pays for comes out of its maker's. A producer with an empty one makes none until somebody pays, but it draws for
//! the lottery's next slot at once. So what nobody pays for goes on with every purse empty, at the lottery's rate.
//!
//! After a restart the purse is full.

use dsig_solana_wire::bridge_vault::SETTLER;
use serde::{Deserialize, Serialize};

use crate::book::PublicItem;
use crate::wire::MempoolAction;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PurseToml {
    pub burst: u64,
    /// Less than whoever sent an action waits for its answer.
    pub every_ms: u64,
    /// What a batch costs its settler, with the rent of its record.
    pub settle_lamports: u64,
}

impl Default for PurseToml {
    /// For a public network, where a batch costs 930,000 lamports of fees: 0.06 SOL in the first hour at most, and 0.014 in each after it. With the rent of records that somebody keeps open on purpose it is
    /// 0.11 and 0.026.
    fn default() -> Self {
        PurseToml { burst: 50, every_ms: 240_000, settle_lamports: 1_750_000 }
    }
}

/// Lean `Purse`: batches that may be given as reckoned at `at_ms`. Time past that, less than `every_ms`, has not counted yet.
#[derive(Clone, Copy, Debug)]
pub struct Purse {
    terms: PurseToml,
    ready: u64,
    at_ms: u64,
}

impl Purse {
    pub fn full(terms: PurseToml) -> Result<Self, String> {
        if terms.burst == 0 || terms.every_ms == 0 {
            return Err("a purse that never has a batch to give".into());
        }
        Ok(Purse { terms, ready: terms.burst, at_ms: 0 })
    }

    fn now(&self, now_ms: u64) -> Self {
        let more = now_ms.saturating_sub(self.at_ms) / self.terms.every_ms;
        if self.ready.saturating_add(more) >= self.terms.burst {
            Purse { ready: self.terms.burst, at_ms: now_ms.max(self.at_ms), ..*self }
        } else {
            Purse { ready: self.ready + more, at_ms: self.at_ms + more * self.terms.every_ms, ..*self }
        }
    }

    /// Take out a batch at `now_ms`, or nothing for one that is `paid` or that L1's window asks for. Whether there was one.
    pub fn batch(&mut self, now_ms: u64, paid: bool) -> bool {
        let q = self.now(now_ms);
        if !paid && q.ready == 0 {
            return false;
        }
        *self = if paid { q } else { Purse { ready: q.ready - 1, ..q } };
        true
    }

    /// Whether `items`, and `drawn` lamports of fees, leave enough for whoever settles their batch.
    pub fn pays(&self, items: &[PublicItem], drawn: u64) -> bool {
        let settler = hex::encode(SETTLER);
        let of = |i: &PublicItem| match i.action.does() {
            MempoolAction::TransferOrExit { exit_recipient_hex: Some(to), lamports, asset: 0, .. } if to.eq_ignore_ascii_case(&settler) => *lamports,
            _ => 0,
        };
        items.iter().map(of).fold(drawn, u64::saturating_add) >= self.terms.settle_lamports
    }

    /// How many batches there are to give, and in how many milliseconds there is another.
    pub fn left(&self, now_ms: u64) -> (u64, u64) {
        let q = self.now(now_ms);
        let next = if q.ready == q.terms.burst { 0 } else { (q.at_ms + q.terms.every_ms).saturating_sub(now_ms) };
        (q.ready, next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The numbers of Lean `tooth_a_batch_for_every_lamport`, and that who pays waits for nothing and takes nothing.
    #[test]
    fn a_thousand_lamports_are_eleven_batches() {
        let terms = |burst, every_ms| PurseToml { burst, every_ms, settle_lamports: 1 };
        let given = |t| {
            let mut p = Purse::full(t).unwrap();
            (0..1_000).filter(|i| p.batch(1_000 * i, false)).count()
        };
        assert_eq!((given(terms(1, 1)), given(terms(10, 600_000))), (1_000, 11));
        let mut p = Purse::full(terms(2, 100)).unwrap();
        assert!(p.batch(0, false) && p.batch(0, false) && !p.batch(99, false));
        assert_eq!(p.left(60), (0, 40));
        assert!(p.batch(60, true) && !p.batch(99, false) && p.batch(100, false) && !p.batch(199, false));
        assert_eq!(p.left(5_000), (2, 0), "it is never more than full");
        assert!(Purse::full(terms(0, 100)).is_err());
    }

    /// Kills N29 (`Purse::pays` folding from 0 instead of `drawn`).
    #[test]
    fn purse_pays_credits_drawn_fees_to_settler_threshold() {
        let p = Purse::full(PurseToml { burst: 1, every_ms: 1_000, settle_lamports: 500 }).unwrap();
        assert!(!p.pays(&[], 499), "drawn below settle_lamports must not qualify");
        assert!(p.pays(&[], 500), "drawn >= settle_lamports MUST qualify even with zero user exits (N29)");
        assert!(p.pays(&[], 1_000), "larger drawn fee must qualify");
    }

}
